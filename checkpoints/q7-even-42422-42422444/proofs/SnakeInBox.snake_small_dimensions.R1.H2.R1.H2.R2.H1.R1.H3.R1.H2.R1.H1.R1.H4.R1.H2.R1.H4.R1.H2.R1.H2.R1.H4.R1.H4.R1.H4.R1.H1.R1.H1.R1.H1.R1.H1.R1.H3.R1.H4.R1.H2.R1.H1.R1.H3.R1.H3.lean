import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s41442 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 828750302701420570) (lf 57349)) (node (lf 12819095707) (lf 15033491556) (lf 12819095707) (lf 12819095707)) (node (lf 1581121) (lf 123159530078260) (lf 1581121) (lf 1581121)) (node (lf 57731273252903) (lf 1103490771766001706) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9740205152082650513412) (lf 3482023) (lf 8560181053094384680996) (lf 9740205152082650513412)) (node (lf 56628003282983) (lf 7822284264148849655836) (lf 56628003282983) (lf 56628003282983)) (node (lf 1035937878814244998) (lf 954868679890862144) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315742765) (lf 828744803935240200) (lf 7315742765) (lf 7315742765))) (node (node (lf 5436088337) (lf 9328558120) (lf 5436088337) (lf 5436088337)) (node (lf 97318390243469) (lf 100062269456424) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 9150621005030519259220) (lf 14966972615) (lf 14966972615)) (node (lf 16577781943) (lf 7453367386077380771848) (lf 16577781943) (lf 16577781943))) (node (node (lf 1515669) (lf 900819990092513334) (lf 1515669) (lf 1515669)) (node (lf 34638307680279) (lf 864785692227010604) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610245066907) (lf 1103464382010146836) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162395) (lf 6051225691885624573972) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335429) (lf 3342667) (lf 7453250302382673575962) (lf 1335429)) (node (lf 10805813393) (lf 136348770959460) (lf 10805813393) (lf 10805813393)) (node (lf 869299194036617376) (lf 128657893703732) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 131407143526599) (lf 134705074077790) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9887580933094851559428) (lf 3219847) (lf 1044936279760633894) (lf 9887580933094851559428)) (node (lf 8486322024707295297670) (lf 954848889621086236) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512069) (lf 123158188032064) (lf 13490512069) (lf 13490512069)) (node (lf 131407411994799) (lf 8191047997842755108872) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10134659219) (lf 126452897726504) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 1035937872303685672) (lf 4228243495) (lf 4228243495)) (node (lf 5839151123) (lf 1053965472737607770) (lf 5839151123) (lf 5839151123)) (node (lf 7986864223) (lf 6051198665889813790732) (lf 7986864223) (lf 7986864223))) (node (node (lf 10671579283) (lf 123158188318784) (lf 10671579283) (lf 10671579283)) (node (lf 135802505322663) (lf 1008922876306948140) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305045) (lf 1103472078725873686) (lf 15101305045) (lf 15101305045)) (node (lf 3326241) (lf 828753600833699860) (lf 3326241) (lf 3326241)))) (node (node (node (lf 2483101701) (lf 3359067) (lf 7305703374689027883040) (lf 2483101701)) (node (lf 6644097059) (lf 1035913683047612444) (lf 6644097059) (lf 6644097059)) (node (lf 14161633475) (lf 900819987743703094) (lf 14161633475) (lf 14161633475)) (node (lf 57731273498665) (lf 134706147213392) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 647185) (lf 100064618266635) (lf 101166881570864) (lf 647185)) (node (lf 10994466657705893576714) (lf 1035913683048103964) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 99740291233317385788735498) (lf 109957874368584) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13651122103079349665842) (lf 6272640657369000624136) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10537312403) (lf 123156845395979) (lf 10537312403) (lf 10537312403)) (node (lf 35737416605737) (lf 119853479051304) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295802005) (lf 1103466580228128776) (lf 14295802005) (lf 14295802005)) (node (lf 3350935) (lf 6272586616372495335436) (lf 3350935) (lf 3350935))) (node (node (lf 10478164982626875768844) (lf 123158725222472) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12685041819) (lf 1117015864433901612) (lf 12685041819) (lf 12685041819)) (node (lf 123160269373598) (lf 1103475377931894816) (lf 123160269373598) (lf 123160269373598)) (node (lf 3326251) (lf 7453376399873705295892) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221666949) (lf 3424615) (lf 7453250307880231714852) (lf 13221666949)) (node (lf 29140078370853) (lf 954848888547082268) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 123157516943414) (lf 1630279) (lf 1630279)) (node (lf 61030211084363) (lf 6124985639985762959368) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1302663) (lf 954848891969896476) (lf 999907981276201030) (lf 1302663)) (node (lf 26941055082509) (lf 100059182432296) (lf 26941055082509) (lf 26941055082509)) (node (lf 120959836651660) (lf 123159530094676) (lf 120959836651660) (lf 120959836651660)) (node (lf 958517) (lf 7305703361494888349704) (lf 958517) (lf 958517))) (node (node (lf 12282224791) (lf 15032811527) (lf 12282224791) (lf 12282224791)) (node (lf 1466419) (lf 981879282806980652) (lf 1466419) (lf 1466419)) (node (lf 16711950537) (lf 1103463281961631756) (lf 16711950537) (lf 16711950537)) (node (lf 3326221) (lf 738667310071709708) (lf 3326221) (lf 3326221))) (node (node (lf 1302559) (lf 1117009264881107028) (lf 1302559) (lf 1302559)) (node (lf 12684992669) (lf 105558888153140) (lf 12684992669) (lf 12684992669)) (node (lf 15772442819) (lf 134701180911652) (lf 15772442819) (lf 15772442819)) (node (lf 3506485) (lf 738672807629848598) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548869) (lf 3211591) (lf 828752501724708890) (lf 548869)) (node (lf 14966841503) (lf 128657893941354) (lf 14966841503) (lf 14966841503)) (node (lf 1441187619047604256) (lf 1117009263874179124) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 108203214782563847118798918) (lf 1103512761998884906) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1138699) (lf 3473779) (lf 8560289139485441769508) (lf 1138699)) (node (lf 56628540203047) (lf 864776897073512476) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453701) (lf 8486457142587358347328) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449960551) (lf 7453160220494521352200) (lf 7449960551) (lf 7449960551))) (node (node (lf 11879456909) (lf 105562444922920) (lf 11879456909) (lf 11879456909)) (node (lf 792728653582860428) (lf 900825483422728232) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 184723389923400) (lf 15033204822) (lf 184723389923400) (lf 184723389923400)) (node (lf 206716307161204) (lf 8781532959386884407304) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1515657) (lf 123157516566539) (lf 1515657) (lf 1515657)) (node (lf 11437512784544503578646) (lf 8486367059599694495788) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999920078253867162) (lf 1103475377126588436) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293467) (lf 693635711844433940) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1335431) (lf 3260753) (lf 8191210137324945391642) (lf 1335431)) (node (lf 123705863938193) (lf 1117019160754192486) (lf 123705863938193) (lf 123705863938193)) (node (lf 5033730115) (lf 136347495727156) (lf 5033730115) (lf 5033730115)) (node (lf 135805726941351) (lf 134702925742142) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 9731940485) (lf 3441021) (lf 882796791798988838) (lf 9731940485)) (node (lf 26940786663433) (lf 123155771998236) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490512009) (lf 1053947873035321408) (lf 13490512009) (lf 13490512009)) (node (lf 15973810352) (lf 828750301493461000) (lf 15973810352) (lf 15973810352))) (node (node (lf 10403111059) (lf 136347495235595) (lf 10403111059) (lf 10403111059)) (node (lf 11879702695) (lf 123159530078248) (lf 11879702695) (lf 11879702695)) (node (lf 14698569923) (lf 9150639022727563657306) (lf 14698569923) (lf 14698569923)) (node (lf 210014640521278) (lf 828743704692031500) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 8043492070650799079562) (lf 1035933474257109003) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9076653869361651925142) (lf 9150539918246993887276) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832803997) (lf 1103486372377247766) (lf 14832803997) (lf 14832803997)) (node (lf 3227943) (lf 7453250299084138692628) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630618117) (lf 3490139) (lf 7305766425083811184672) (lf 4630618117)) (node (lf 12013838499) (lf 6715389547731715719196) (lf 12013838499) (lf 12013838499)) (node (lf 55530236715075) (lf 8043735279319965663286) (lf 55530236715075) (lf 55530236715075)) (node (lf 66527500738633) (lf 5903588682303826657288) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 385055) (lf 15033491467) (lf 882802289357127728) (lf 385055)) (node (lf 129204361732267) (lf 9150638988642703196188) (lf 129204361732267) (lf 129204361732267)) (node (lf 14698504387) (lf 1008926176720928840) (lf 14698504387) (lf 14698504387)) (node (lf 2007219) (lf 7305658325498614562824) (lf 2007219) (lf 2007219))) (node (node (lf 14295474325) (lf 1035922481624170540) (lf 14295474325) (lf 14295474325)) (node (lf 91880723694654925561987088) (lf 128657893703720) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232641372183) (lf 1103475376321282056) (lf 52232641372183) (lf 52232641372183)) (node (lf 3383707) (lf 7453178237092054122508) (lf 3383707) (lf 3383707))) (node (node (lf 86322065875085) (lf 1035937872303685643) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819194011) (lf 9150620983040286703660) (lf 12819194011) (lf 12819194011)) (node (lf 15101321437) (lf 1103490771094913056) (lf 15101321437) (lf 15101321437)) (node (lf 3457325) (lf 909808493958610964) (lf 3457325) (lf 3457325)))) (node (node (node (lf 188423) (lf 3359083) (lf 8560081973902582349860) (lf 188423)) (node (lf 55528894341157) (lf 1035913683047710748) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630151028807) (lf 1053942375477182518) (lf 56630151028807) (lf 56630151028807)) (node (lf 13355938164705535475754) (lf 7305577260705321746440) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1695903) (lf 123155772399644) (lf 1071967774337515594) (lf 1695903)) (node (lf 11068532859376786292772) (lf 5771788328) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5436465223) (lf 1008926177526235220) (lf 5436465223) (lf 5436465223)) (node (lf 991351) (lf 882806691161735176) (lf 991351) (lf 991351))) (node (node (lf 10134659209) (lf 9060515892) (lf 10134659209) (lf 10134659209)) (node (lf 3691405347) (lf 1116987273641361452) (lf 3691405347) (lf 3691405347)) (node (lf 136354475966664) (lf 1103472078054785036) (lf 136354475966664) (lf 136354475966664)) (node (lf 3260687) (lf 7305658327697637818380) (lf 3260687) (lf 3260687))) (node (node (lf 6375612447) (lf 15033524310) (lf 6375612447) (lf 6375612447)) (node (lf 4362592303) (lf 1035933474257109044) (lf 4362592303) (lf 4362592303)) (node (lf 59930430971941) (lf 1103475378334548006) (lf 59930430971941) (lf 59930430971941)) (node (lf 3424567) (lf 747680006884605974) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548875) (lf 3342663) (lf 8560027925209495666714) (lf 548875)) (node (lf 35736342732817) (lf 136354475212811) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115691421857) (lf 128649974693940) (lf 106115691421857) (lf 106115691421857)) (node (lf 128108608643271) (lf 1103492971191943216) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 614411) (lf 3375481) (lf 792724799251415078) (lf 614411)) (node (lf 88859811120685952419553286) (lf 7822320292945868685340) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535120453641) (lf 105559827857472) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927727) (lf 5903651732698609958920) (lf 7449927727) (lf 7449927727))) (node (node (lf 792721505079361672) (lf 116553870016523) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1433647) (lf 123158187737128) (lf 1433647) (lf 1433647)) (node (lf 1513254010252492816) (lf 126450683117654) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1121531563521933496) (lf 909801896888844296) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 85232590831888008332066826) (lf 900825487650652224) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015777091751) (lf 900814489246040108) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810525) (lf 1103489670777962516) (lf 1810525) (lf 1810525)) (node (lf 3440925) (lf 720657309608706068) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597579) (lf 3424597) (lf 828752502127362080) (lf 1597579)) (node (lf 123708011454609) (lf 819740897712603164) (lf 123708011454609) (lf 123708011454609)) (node (lf 5570617411) (lf 7379562420672666271798) (lf 5570617411) (lf 5570617411)) (node (lf 9076870068535266394278) (lf 1103492972668338246) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 95118293049477) (lf 3359103) (lf 1044926379995037734) (lf 95118293049477)) (node (lf 57727649128485) (lf 1008926173768138780) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595131529) (lf 954873077937373256) (lf 128106595131529) (lf 128106595131529)) (node (lf 958563) (lf 8191075019440519381000) (lf 958563) (lf 958563))) (node (node (lf 14161240211) (lf 864785690750451723) (lf 14161240211) (lf 14161240211)) (node (lf 12819226795) (lf 1117009263874179112) (lf 12819226795) (lf 12819226795)) (node (lf 51132995625029) (lf 1053968771675144294) (lf 51132995625029) (lf 51132995625029)) (node (lf 3187075) (lf 7453151215494289850380) (lf 3187075) (lf 3187075))) (node (node (lf 15944730714125) (lf 1116998270033264704) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526455) (lf 1116987273641639980) (lf 12953526455) (lf 12953526455)) (node (lf 6376087631) (lf 1103509462121775126) (lf 6376087631) (lf 6376087631)) (node (lf 3408169) (lf 855785094202769428) (lf 3408169) (lf 3408169)))) (node (node (node (lf 9463472261) (lf 3375461) (lf 891800692518862880) (lf 9463472261)) (node (lf 15235080355) (lf 8043555121041219354652) (lf 15235080355) (lf 15235080355)) (node (lf 11953868501719538221060) (lf 9150539923744552026166) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13282128667113555558440) (lf 828739306377019400) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1187979) (lf 85771235426332) (lf 891817192172601406) (lf 1187979)) (node (lf 11745452195) (lf 954857684640038952) (lf 11745452195) (lf 11745452195)) (node (lf 8634058124478159274122) (lf 1035951073020133448) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1859795) (lf 8781397851398063046664) (lf 1859795) (lf 1859795))) (node (node (lf 47830836371475) (lf 1116987274916986924) (lf 47830836371475) (lf 47830836371475)) (node (lf 106114751783085) (lf 136347495727144) (lf 106114751783085) (lf 106114751783085)) (node (lf 12618104422856248672278) (lf 1103489669972656136) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260681) (lf 7305631306099873546252) (lf 3260681) (lf 3260681))) (node (node (lf 103914654638221) (lf 123159530496084) (lf 103914654638221) (lf 103914654638221)) (node (lf 104466222497946) (lf 981884780365135924) (lf 104466222497946) (lf 104466222497946)) (node (lf 1859683) (lf 1103473179177041956) (lf 1859683) (lf 1859683)) (node (lf 3211569) (lf 6272586621870053474326) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1237127) (lf 3506539) (lf 909828290805055524) (lf 1237127)) (node (lf 11544076450) (lf 7379517370382741323804) (lf 11544076450) (lf 11544076450)) (node (lf 98531217785703672605851654) (lf 7822320312737077985344) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407411765419) (lf 8559955857719852957704) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1140957193) (lf 85768618082315) (lf 891817185193279550) (lf 1140957193)) (node (lf 11068532859376786243596) (lf 126450682724392) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6375989323) (lf 9150566961834990714964) (lf 6375989323) (lf 6375989323)) (node (lf 974951) (lf 999900281473581064) (lf 974951) (lf 974951))) (node (node (lf 12416458903) (lf 126453166161972) (lf 12416458903) (lf 12416458903)) (node (lf 1466531) (lf 8043600165833586163756) (lf 1466531) (lf 1466531)) (node (lf 52232909840411) (lf 1103486371706159116) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195157) (lf 891813890684928012) (lf 3195157) (lf 3195157))) (node (node (lf 4228112407) (lf 123159932780555) (lf 4228112407) (lf 4228112407)) (node (lf 12953575607) (lf 109956934729780) (lf 12953575607) (lf 12953575607)) (node (lf 107598678076773038304280612) (lf 1103489671985922086) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309887) (lf 891813891356016662) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195211) (lf 747682205907861530) (lf 77978150488493595035746308)) (node (lf 10805829789) (lf 128649974808587) (lf 10805829789) (lf 10805829789)) (node (lf 106115288670369) (lf 1053962166686400564) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407277777063) (lf 134703329247300) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1663115) (lf 3473785) (lf 891813892429758502) (lf 1663115)) (node (lf 819750800901554310) (lf 900805694092541980) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259970569) (lf 1008926176184057920) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943791) (lf 7010456377123196321800) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570207763) (lf 15032713227) (lf 5570207763) (lf 5570207763)) (node (lf 7449485359) (lf 954873077803057192) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 1117019159478976598) (lf 6107603027) (lf 6107603027)) (node (lf 2007261) (lf 1071931485487497224) (lf 2007261) (lf 2007261))) (node (node (lf 10671595675) (lf 954868683447631936) (lf 10671595675) (lf 10671595675)) (node (lf 105015642841255) (lf 8633977040986658373676) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305051) (lf 1103503964429336596) (lf 15101305051) (lf 15101305051)) (node (lf 3178785) (lf 7010501419716539875348) (lf 3178785) (lf 3178785)))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 828753601639006240) (lf 7158066364012550996100)) (node (lf 2885984291) (lf 85767678656540) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 864791190724673590) (lf 15235326147) (lf 15235326147)) (node (lf 9076870067985174806694) (lf 1103512763877933126) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 6346382602072256233604) (lf 3473791) (lf 8560181056392919564330) (lf 6346382602072256233604)) (node (lf 10920940888539839889416) (lf 123155772112924) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 58829979639883) (lf 8486457146985404858440) (lf 58829979639883) (lf 58829979639883)) (node (lf 974899) (lf 828752500516749320) (lf 974899) (lf 974899))) (node (node (lf 46732801187861) (lf 954857684640038923) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040583343) (lf 126450683002920) (lf 16040583343) (lf 16040583343)) (node (lf 12544308434414017740820) (lf 1117021358502264932) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3260675) (lf 8781316788803793485836) (lf 3260675) (lf 3260675))) (node (node (lf 10477894764999764770828) (lf 109960491614280) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 136352328261814) (lf 9150566939844758159404) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025195727) (lf 134702523695130) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195179) (lf 999900282278887444) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000375941) (lf 3506533) (lf 7305658340891777351716) (lf 10000375941)) (node (lf 1351717) (lf 9150359765465805717532) (lf 1351717) (lf 1351717)) (node (lf 14295834821) (lf 1008926175512969270) (lf 14295834821) (lf 14295834821)) (node (lf 16712016073) (lf 8190984947447971807240) (lf 16712016073) (lf 16712016073))) (node (node (lf 1695889) (lf 85765396856843) (lf 891820490707484740) (lf 1695889)) (node (lf 1417261) (lf 94564711235624) (lf 1417261) (lf 1417261)) (node (lf 14832672909) (lf 1053952271081832520) (lf 14832672909) (lf 14832672909)) (node (lf 2007157) (lf 765686708812726280) (lf 2007157) (lf 2007157))) (node (node (lf 10256777044239291965446) (lf 109960223064116) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953460909) (lf 864785690750517292) (lf 12953460909) (lf 12953460909)) (node (lf 1843413) (lf 134699301863432) (lf 1843413) (lf 1843413)) (node (lf 3195149) (lf 828752500785184780) (lf 3195149) (lf 3195149))) (node (node (lf 8117414157133615939732) (lf 116554944118795) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1548461) (lf 1053942375476805684) (lf 1548461) (lf 1548461)) (node (lf 6913024035) (lf 1103486373316771876) (lf 6913024035) (lf 6913024035)) (node (lf 3375413) (lf 8191048005539336503318) (lf 3375413) (lf 3375413)))) (node (node (node (lf 40134926016521) (lf 3244399) (lf 1071957877390688292) (lf 40134926016521)) (node (lf 11544076420) (lf 8486322014807327686684) (lf 11544076420) (lf 11544076420)) (node (lf 127007486189767) (lf 900825485301841984) (lf 127007486189767) (lf 127007486189767)) (node (lf 130857655943338) (lf 6051207670890045292552) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 2214731785) (lf 1116978477548142603) (lf 8560289158177139441734) (lf 2214731785)) (node (lf 103915460059301) (lf 900819985864507432) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449862223) (lf 1117015867118256212) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 855758701360300040) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416458901) (lf 128652189450292) (lf 12416458901) (lf 12416458901)) (node (lf 1387172460461703188) (lf 8633895976193365557292) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12765570287405265141786) (lf 134699570298892) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227927) (lf 999876089399083020) (lf 3227927) (lf 3227927))) (node (node (lf 10805829783) (lf 1035947770391609434) (lf 10805829783) (lf 10805829783)) (node (lf 106115691372703) (lf 1035937872303685684) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892455) (lf 1103512761730449446) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 882787995705966614) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 90117) (lf 3195205) (lf 7010483408616565243930) (lf 90117)) (node (lf 14966579355) (lf 15033204747) (lf 14966579355) (lf 14966579355)) (node (lf 35738356162593) (lf 116554944118836) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029808365639) (lf 1103492970789290026) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 9740205152083120300038) (lf 3359091) (lf 8781541981979301953572) (lf 9740205152083120300038)) (node (lf 56628540153895) (lf 864776896133988380) (lf 56628540153895) (lf 56628540153895)) (node (lf 1035941177416278150) (lf 8043735284817523802176) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7315693613) (lf 7010438362724686807048) (lf 7315693613) (lf 7315693613))) (node (node (lf 5436219409) (lf 100064618266664) (lf 5436219409) (lf 5436219409)) (node (lf 103915728511117) (lf 1035927976698888232) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714439) (lf 9150639019429028773972) (lf 16040714439) (lf 16040714439)) (node (lf 2039929) (lf 882780299124572168) (lf 2039929) (lf 2039929))) (node (node (lf 12416458889) (lf 954863182198259723) (lf 12416458889) (lf 12416458889)) (node (lf 34638307581975) (lf 8043645201829859950636) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 1103469879568367636) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195163) (lf 828747003763834900) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597573) (lf 3178833) (lf 7305703371390492999706) (lf 1597573)) (node (lf 12953329821) (lf 1053968763756265483) (lf 12953329821) (lf 12953329821)) (node (lf 869298094524989600) (lf 136354475212852) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 131407143526567) (lf 134705745166440) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 9887652990688889487364) (lf 3375485) (lf 1071957877524906022) (lf 9887652990688889487364)) (node (lf 26940786663461) (lf 8486457122796149047324) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595147973) (lf 1035951072483262528) (lf 128106595147973) (lf 128106595147973)) (node (lf 1076488969238724782) (lf 6051252706886319079432) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10403094675) (lf 126450682626059) (lf 10403094675) (lf 10403094675)) (node (lf 7449468967) (lf 1117002666804314152) (lf 7449468967) (lf 7449468967)) (node (lf 14698586323) (lf 1117015867520909402) (lf 14698586323) (lf 14698586323)) (node (lf 7449862207) (lf 6124985642184786214924) (lf 7449862207) (lf 7449862207))) (node (node (lf 120407194820755) (lf 123158187737099) (lf 120407194820755) (lf 120407194820755)) (node (lf 135801968320663) (lf 954857685714108460) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843421) (lf 1103473178237517846) (lf 1843421) (lf 1843421)) (node (lf 3195173) (lf 7305658332095684329492) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630585349) (lf 3391835) (lf 792721500716531744) (lf 4630585349)) (node (lf 3422904355) (lf 1053928081825529884) (lf 3422904355) (lf 3422904355)) (node (lf 15235375299) (lf 8633977046484216512566) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755017) (lf 5460866824533992112136) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 385035) (lf 105562176487435) (lf 1044936280431722544) (lf 385035)) (node (lf 90068884478223274941366282) (lf 1053928081826021404) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198019) (lf 1035937872303800392) (lf 13893198019) (lf 13893198019)) (node (lf 2023669) (lf 6494001586253917896712) (lf 2023669) (lf 2023669))) (node (node (lf 14295408787) (lf 94564711235595) (lf 14295408787) (lf 14295408787)) (node (lf 26941055115281) (lf 1117012562409111592) (lf 26941055115281) (lf 26941055115281)) (node (lf 9003002017000365523092) (lf 1103469878763061256) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3449251) (lf 828747003226963980) (lf 3449251) (lf 3449251))) (node (node (lf 88521223397525) (lf 109960223293512) (lf 88521223397525) (lf 88521223397525)) (node (lf 12684976283) (lf 1035922479141126188) (lf 12684976283) (lf 12684976283)) (node (lf 1008928926708908190) (lf 134702523744288) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375405) (lf 891794095449096212) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221798021) (lf 3457383) (lf 828759099465662500) (lf 13221798021)) (node (lf 55528357437477) (lf 981870486713958428) (lf 55528357437477) (lf 55528357437477)) (node (lf 47833655337027) (lf 1053965470321688630) (lf 47833655337027) (lf 47833655337027)) (node (lf 59930564976683) (lf 6493920521460625080328) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1433735) (lf 85770967367708) (lf 1044943977549987910) (lf 1433735)) (node (lf 59926672416805) (lf 105557411659816) (lf 59926672416805) (lf 59926672416805)) (node (lf 14765555852) (lf 116554944135252) (lf 14765555852) (lf 14765555852)) (node (lf 2040053) (lf 792708306576998408) (lf 2040053) (lf 2040053))) (node (node (lf 100615985488019) (lf 15033491508) (lf 100615985488019) (lf 100615985488019)) (node (lf 3691421747) (lf 123156845461548) (lf 3691421747) (lf 3691421747)) (node (lf 1843401) (lf 1103464381473275916) (lf 1843401) (lf 1843401)) (node (lf 3162383) (lf 8560027917512914272268) (lf 3162383) (lf 3162383))) (node (node (lf 2214846491) (lf 1117009263874179083) (lf 2214846491) (lf 2214846491)) (node (lf 1564735) (lf 981890277923356724) (lf 1564735) (lf 1564735)) (node (lf 15772442787) (lf 1103503965503078436) (lf 15772442787) (lf 15772442787)) (node (lf 3522869) (lf 8560027923010472411158) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548871) (lf 3227975) (lf 7305649328194964455450) (lf 548871)) (node (lf 8191210140627843104918) (lf 128657893703691) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1441187619047604256) (lf 15033090100) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 108203214782563847118798886) (lf 134702523875376) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 106507) (lf 3506547) (lf 828755801064947750) (lf 106507)) (node (lf 88858040197222780681601030) (lf 8486367050803601473564) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259987013) (lf 8634031095177303195712) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960527) (lf 675614716265152520) (lf 7449960527) (lf 7449960527))) (node (node (lf 10805715081) (lf 109960223064104) (lf 10805715081) (lf 10805715081)) (node (lf 846773498580123788) (lf 954868679756480552) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1513254010252492816) (lf 126458870415446) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 16712130793) (lf 891787498379329544) (lf 16712130793) (lf 16712130793))) (node (node (lf 828750302433935496) (lf 100062269456395) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11437512780695877238806) (lf 8633941012189639344172) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999920078253801626) (lf 1103478675661520916) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326235) (lf 6051252713483388846100) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597575) (lf 3342673) (lf 7305793443383040573466) (lf 1597575)) (node (lf 123708011454621) (lf 1117021358502264843) (lf 123708011454621) (lf 123708011454621)) (node (lf 5570601027) (lf 1053968763756265524) (lf 5570601027) (lf 5570601027)) (node (lf 131407143297191) (lf 1103490773510832196) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 95118293082253) (lf 3473789) (lf 891803991053746214) (lf 95118293082253)) (node (lf 57727649128487) (lf 85768618557468) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595147913) (lf 1116998268758032448) (lf 128106595147913) (lf 128106595147913)) (node (lf 1949872) (lf 7231844327605877866504) (lf 1949872) (lf 1949872))) (node (node (lf 12013723795) (lf 136348770959400) (lf 12013723795) (lf 12013723795)) (node (lf 12819243183) (lf 116554944118824) (lf 12819243183) (lf 12819243183)) (node (lf 14698569875) (lf 126458870415460) (lf 14698569875) (lf 14698569875)) (node (lf 210014103650366) (lf 7010429357724455305228) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1286173) (lf 1035933476740448320) (lf 1286173) (lf 1286173)) (node (lf 9076626847213796245654) (lf 123156845740076) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810589) (lf 1103489670912180246) (lf 1810589) (lf 1810589)) (node (lf 3260711) (lf 828759098391920660) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483200005) (lf 3539291) (lf 855771895499833376) (lf 2483200005)) (node (lf 15235063971) (lf 7084324429206577840156) (lf 15235063971) (lf 15235063971)) (node (lf 55531042021443) (lf 1008922876978036790) (lf 55531042021443) (lf 55531042021443)) (node (lf 66527500738601) (lf 6051162634893771505672) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 647199) (lf 126452897726475) (lf 891809488611885104) (lf 647199)) (node (lf 11611234467) (lf 819749693805658152) (lf 11611234467) (lf 11611234467)) (node (lf 15772246211) (lf 981894676641169480) (lf 15772246211) (lf 15772246211)) (node (lf 2023651) (lf 7453232278088559411208) (lf 2023651) (lf 2023651))) (node (node (lf 14295408773) (lf 1053936877918584843) (lf 14295408773) (lf 14295408773)) (node (lf 11215841098488869093392) (lf 136354475212840) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 65427317907479) (lf 1103478674856214536) (lf 65427317907479) (lf 65427317907479)) (node (lf 3178761) (lf 6051252709085342334988) (lf 3178761) (lf 3178761))) (node (node (lf 121506572230805) (lf 1053952273028038728) (lf 121506572230805) (lf 121506572230805)) (node (lf 12013887643) (lf 9150638997438796218412) (lf 12013887643) (lf 12013887643)) (node (lf 15101321377) (lf 134700912476192) (lf 15101321377) (lf 15101321377)) (node (lf 3506477) (lf 1044916484390387732) (lf 3506477) (lf 3506477)))) (node (node (node (lf 319495) (lf 3391851) (lf 855785095276511268) (lf 319495)) (node (lf 55528894275589) (lf 1053928081825628188) (lf 55528894275589) (lf 55528894275589)) (node (lf 56630687899719) (lf 1116992771199893558) (lf 56630687899719) (lf 56630687899719)) (node (lf 13355938164705535279146) (lf 7453151213295266594824) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1695919) (lf 123155771523083) (lf 122058139484240) (lf 1695919)) (node (lf 90673421184014633310388236) (lf 119852807651368) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6376005711) (lf 981901273710936148) (lf 6376005711) (lf 6376005711)) (node (lf 8121147495) (lf 891813890416492552) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416376981) (lf 6711312395) (lf 12416376981) (lf 12416376981)) (node (lf 1499315) (lf 7379517379178834346028) (lf 1499315) (lf 1499315)) (node (lf 1794139) (lf 1103473177566429196) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 747674509326467084) (lf 3293455) (lf 3293455))) (node (node (lf 2080595991) (lf 6711590923) (lf 2080595991) (lf 2080595991)) (node (lf 4228309039) (lf 1053947873035026484) (lf 4228309039) (lf 4228309039)) (node (lf 57731139018789) (lf 1103478676869480486) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522871) (lf 7305703369191469744150) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 286739) (lf 3457353) (lf 6272640667264605274138) (lf 286739)) (node (lf 10625612834976808796176) (lf 136354475368568) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691389105) (lf 136347495612468) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108608643239) (lf 134701986218032) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1155211) (lf 3408249) (lf 8560081975002093977638) (lf 1155211)) (node (lf 88859811120685952352403462) (lf 900805693153017884) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259986953) (lf 1035933474257289280) (lf 57729259986953) (lf 57729259986953)) (node (lf 13503516619794991923246) (lf 6051225685288554807304) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1204243) (lf 9060401192) (lf 1204243) (lf 1204243)) (node (lf 3288719403) (lf 105559827677224) (lf 3288719403) (lf 3288719403)) (node (lf 184723389874192) (lf 128649974808662) (lf 184723389874192) (lf 184723389874192)) (node (lf 958557) (lf 8191264170624869285896) (lf 958557) (lf 958557))) (node (node (lf 10404368998033204142090) (lf 900825483422728203) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 105015777091735) (lf 8043681230626878980140) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241869909) (lf 1103490770289606676) (lf 6241869909) (lf 6241869909)) (node (lf 3473693) (lf 6125057704176870785044) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335443) (lf 3473749) (lf 7305649331493499338784) (lf 1335443)) (node (lf 8265006124671624773776) (lf 864776894657396764) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13356277955) (lf 7822284278442500816950) (lf 13356277955) (lf 13356277955)) (node (lf 8781695141208057757862) (lf 134703462613062) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10537246853) (lf 3383707) (lf 7305703380186586021930) (lf 10537246853)) (node (lf 57727112224777) (lf 981870487385358364) (lf 57727112224777) (lf 57727112224777)) (node (lf 15638012041) (lf 8043735289215570313288) (lf 15638012041) (lf 15638012041)) (node (lf 958547) (lf 8560009900915381501960) (lf 958547) (lf 958547))) (node (node (lf 7748434236364146507923) (lf 900814492534374444) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452267) (lf 119852807929896) (lf 16040452267) (lf 16040452267)) (node (lf 51132995510293) (lf 1117019166458445926) (lf 51132995510293) (lf 51132995510293)) (node (lf 3195139) (lf 666609716033650700) (lf 3195139) (lf 3195139))) (node (node (lf 18143888187405) (lf 954873081225707592) (lf 18143888187405) (lf 18143888187405)) (node (lf 136902151184567) (lf 1008926174841880620) (lf 136902151184567) (lf 136902151184567)) (node (lf 6376087583) (lf 1103512760656707606) (lf 6376087583) (lf 6376087583)) (node (lf 3457321) (lf 882806691967041556) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10000343173) (lf 3391845) (lf 909815091028377632) (lf 10000343173)) (node (lf 12013887651) (lf 1008900885000323100) (lf 12013887651) (lf 12013887651)) (node (lf 11953940559313576148996) (lf 123157516828726) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282196222757367775272) (lf 7231754255613330292744) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1187975) (lf 774704906874748956) (lf 104465953325118) (lf 1187975)) (node (lf 15772016811) (lf 94563771711528) (lf 15772016811) (lf 15772016811)) (node (lf 14832722117) (lf 1053965471529648200) (lf 14832722117) (lf 14832722117)) (node (lf 1859763) (lf 828755799051681800) (lf 1859763) (lf 1859763))) (node (node (lf 47832447049751) (lf 100059182432267) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879702701) (lf 1117019159478976552) (lf 11879702701) (lf 11879702701)) (node (lf 12618104419007622332438) (lf 891787500862357512) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3293449) (lf 720652911562194956) (lf 3293449) (lf 3293449))) (node (node (lf 103914386137229) (lf 123159530078219) (lf 103914386137229) (lf 103914386137229)) (node (lf 103366039781530) (lf 123157516566580) (lf 103366039781530) (lf 103366039781530)) (node (lf 6913040483) (lf 1103475378200330276) (lf 6913040483) (lf 6913040483)) (node (lf 3244337) (lf 7010456384819777716246) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1368199) (lf 3539307) (lf 101166076264484) (lf 1368199)) (node (lf 94569074278532) (lf 8043600157037493141532) (lf 94569074278532) (lf 94569074278532)) (node (lf 98531217821732469624815622) (lf 900825484362317888) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 129207851638955) (lf 8781316786604770230280) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 2214731789) (lf 1035913683047514123) (lf 8191246185913173721150) (lf 2214731789)) (node (lf 97318390292645) (lf 128649974415400) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 123159530209364) (lf 7449731147) (lf 7449731147)) (node (lf 974935) (lf 1044936277747367944) (lf 974935) (lf 974935))) (node (node (lf 1319063) (lf 128649974415367) (lf 1319063) (lf 1319063)) (node (lf 1466515) (lf 1008906383632285740) (lf 1466515) (lf 1466515)) (node (lf 12765570287955625001034) (lf 1103489670241091596) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3227925) (lf 101164465651724) (lf 3227925) (lf 3227925))) (node (node (lf 6375596055) (lf 119853479051275) (lf 6375596055) (lf 6375596055)) (node (lf 12953575599) (lf 981894675969933364) (lf 12953575599) (lf 12953575599)) (node (lf 107598678058756990325784612) (lf 1103490771497566246) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3350935) (lf 101165136740374) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 6494019610548032061466) (lf 1106053)) (node (lf 123705863954589) (lf 128652189450340) (lf 123705863954589) (lf 123705863954589)) (node (lf 869299194305118384) (lf 1117012562409111604) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 135805324288199) (lf 134703463465030) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1155085) (lf 3506553) (lf 909828290939273254) (lf 1155085)) (node (lf 1035923583015338118) (lf 8633977032190565351452) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729796874249) (lf 981890278594658368) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911055) (lf 7231817306008113594376) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812127763) (lf 9060515880) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 109956934729768) (lf 3154468903) (lf 3154468903)) (node (lf 5704933395) (lf 1117021358502264918) (lf 5704933395) (lf 5704933395)) (node (lf 2007229) (lf 5534689831825006821388) (lf 2007229) (lf 2007229))) (node (node (lf 120407194837147) (lf 105558888153095) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015642841239) (lf 9150485875051465343020) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832853205) (lf 1103509461987557396) (lf 14832853205) (lf 14832853205)) (node (lf 3211553) (lf 7305649324896429572116) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1089541) (lf 3408215) (lf 7305658338692754096160) (lf 1089541)) (node (lf 3422855203) (lf 981870486713860124) (lf 3422855203) (lf 3422855203)) (node (lf 13624729795) (lf 9150449851752004452406) (lf 13624729795) (lf 13624729795)) (node (lf 1908841) (lf 134703731048522) (lf 1908841) (lf 1908841))) (node (node (lf 139275) (lf 3539327) (lf 8781541985277836836906) (lf 139275)) (node (lf 10920940892388331929608) (lf 1035951070067343388) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 12175256455500754599946) (lf 8634031099575349706824) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 811091) (lf 7305649318299359805448) (lf 811091) (lf 811091))) (node (node (lf 46732801122309) (lf 981879282806915083) (lf 46732801122309) (lf 46732801122309)) (node (lf 1450033) (lf 128649974693928) (lf 1450033) (lf 1450033)) (node (lf 102762974726246480931749908) (lf 1103458883646619656) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3285391) (lf 7305586270103599759372) (lf 3285391) (lf 3285391))) (node (node (lf 10478164982626875818004) (lf 981894678989979720) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12819341483) (lf 123156845854764) (lf 12819341483) (lf 12819341483)) (node (lf 123710025195679) (lf 1103490770692259866) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244331) (lf 1044936278552674324) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074117765) (lf 3539301) (lf 747687703466000420) (lf 11074117765)) (node (lf 55528088969251) (lf 819740897712701468) (lf 55528088969251) (lf 55528088969251)) (node (lf 13490495621) (lf 981884781036519478) (lf 13490495621) (lf 13490495621)) (node (lf 136355080093896) (lf 5534689829625983565832) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1302667) (lf 819740897712504839) (lf 107764488208452) (lf 1302667)) (node (lf 26941055131685) (lf 1035922479140667432) (lf 26941055131685) (lf 26941055131685)) (node (lf 14765605060) (lf 1117002666804543560) (lf 14765605060) (lf 14765605060)) (node (lf 991349) (lf 8191120055436793167880) (lf 991349) (lf 991349))) (node (node (lf 84023517546408279781031942) (lf 116557292929076) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11879686289) (lf 900814488306352172) (lf 11879686289) (lf 11879686289)) (node (lf 16711852233) (lf 1103503963624030216) (lf 16711852233) (lf 16711852233)) (node (lf 3244301) (lf 7010501415318493364236) (lf 3244301) (lf 3244301))) (node (node (lf 8117414157133615939724) (lf 1035944469373550603) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1548445) (lf 1116992771199516724) (lf 1548445) (lf 1548445)) (node (lf 15772475619) (lf 1103489671851704356) (lf 15772475619) (lf 15772475619)) (node (lf 3391797) (lf 7305631311597431685142) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740061023700435124228) (lf 3285391) (lf 855774094523088932) (lf 9740061023700435124228)) (node (lf 1368103) (lf 8633895967397272535068) (lf 1368103) (lf 1368103)) (node (lf 127007486173379) (lf 8486403099391829803072) (lf 127007486173379) (lf 127007486173379)) (node (lf 129207784521898) (lf 6124994647185017716744) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 3288473609) (lf 94560953106443) (lf 3288473609) (lf 3288473609)) (node (lf 95119232770189) (lf 954863182198259752) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 1035944469373681748) (lf 13893198023) (lf 13893198023)) (node (lf 7986667575) (lf 8191210127429340741640) (lf 7986667575) (lf 7986667575))) (node (node (lf 1319061) (lf 136348502523956) (lf 1319061) (lf 1319061)) (node (lf 11363716796102272647188) (lf 9150404810258172526636) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610379350171) (lf 1103503963892465676) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277079) (lf 6051207677487115059220) (lf 3277079) (lf 3277079))) (node (node (lf 12819112095) (lf 1053962166686400523) (lf 12819112095) (lf 12819112095)) (node (lf 12819292335) (lf 1053952271081603124) (lf 12819292335) (lf 12819292335)) (node (lf 57731273482311) (lf 1103478677137915946) (lf 57731273482311) (lf 57731273482311)) (node (lf 3473729) (lf 891795194960723990) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 7305631313796454940698) (lf 155653)) (node (lf 12819095703) (lf 126458870685798) (lf 12819095703) (lf 12819095703)) (node (lf 175926223028272) (lf 1035944469373550644) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029808365607) (lf 134701583564842) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 13490069641) (lf 3391859) (lf 1044925280483409956) (lf 13490069641)) (node (lf 30239724199971) (lf 8043645193033766928412) (lf 30239724199971) (lf 30239724199971)) (node (lf 1035941177349128326) (lf 1008922877649125440) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1639370194860933164) (lf 7231799291609604079624) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 9731940489) (lf 100059182333963) (lf 9731940489) (lf 9731940489)) (node (lf 103915460010125) (lf 1053942375476805672) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040845519) (lf 123159932780630) (lf 16040845519) (lf 16040845519)) (node (lf 1693419988264583272) (lf 8191237149027105013768) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1319049) (lf 100064618528822) (lf 1319049) (lf 1319049)) (node (lf 11437260579116744491030) (lf 1008911881190506540) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 120410684874907) (lf 1103472078591655956) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244315) (lf 7010456383720266088468) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1138823) (lf 3211601) (lf 891813891624452122) (lf 1138823)) (node (lf 15100813469) (lf 1053968765970890854) (lf 15100813469) (lf 15100813469)) (node (lf 1597507) (lf 126450683117620) (lf 1597507) (lf 1597507)) (node (lf 127008828350631) (lf 134706147819630) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 9887652997286160605194) (lf 3391869) (lf 8191210143922015158310) (lf 9887652997286160605194)) (node (lf 22542605918217) (lf 8634031075386093895708) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 1053965470992777280) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927409) (lf 6125039683181291503624) (lf 16040927409) (lf 16040927409))) (node (node (lf 12013707411) (lf 126453166161960) (lf 12013707411) (lf 12013707411)) (node (lf 7449600047) (lf 116554004594728) (lf 7449600047) (lf 7449600047)) (node (lf 14295916739) (lf 1117012562409193562) (lf 14295916739) (lf 14295916739)) (node (lf 210014640652382) (lf 6272559594774731063308) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14698143899) (lf 105559827677195) (lf 14698143899) (lf 14698143899)) (node (lf 7010591510958326464662) (lf 8486457131592242069548) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101304989) (lf 1103475377260806166) (lf 15101304989) (lf 15101304989)) (node (lf 3162407) (lf 747678907372978196) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3440987) (lf 891813892027105312) (lf 1409392645)) (node (lf 11208532131) (lf 1116978477548240924) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 9150485880549023481910) (lf 1613893) (lf 1613893)) (node (lf 66527500754985) (lf 5534653800828964536328) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 647179) (lf 109960223064075) (lf 7305766433879904206896) (lf 647179)) (node (lf 10994736874783047434250) (lf 1116978477548732444) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14698537163) (lf 1053952271081717832) (lf 14698537163) (lf 14698537163)) (node (lf 2007267) (lf 828753600028393480) (lf 2007267) (lf 2007267))) (node (node (lf 117108525670547) (lf 94567328940076) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416605713) (lf 15033204776) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232641470487) (lf 1103472077786349576) (lf 52232641470487) (lf 52232641470487)) (node (lf 3514795) (lf 7010456379322219577356) (lf 3514795) (lf 3514795))) (node (node (lf 88521223397517) (lf 109960491728968) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819259563) (lf 1053936877919043628) (lf 12819259563) (lf 12819259563)) (node (lf 123160269275294) (lf 1103486373048336416) (lf 123160269275294) (lf 123160269275294)) (node (lf 3391789) (lf 8560181044298291658772) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1105927) (lf 3211625) (lf 7305703376888051138596) (lf 1105927)) (node (lf 55528894308389) (lf 123155771719708) (lf 55528894308389) (lf 55528894308389)) (node (lf 56629748359235) (lf 1117015865104990262) (lf 56629748359235) (lf 56629748359235)) (node (lf 61030076604459) (lf 828743704423596040) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695879) (lf 981870489734168604) (lf 1071965575314260038) (lf 1695879)) (node (lf 59926403915789) (lf 109955995041832) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 1053958868151484500) (lf 1695823) (lf 1695823)) (node (lf 2007253) (lf 8560081958509419560968) (lf 2007253) (lf 2007253))) (node (node (lf 819742003734659206) (lf 15032811531) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3557187619) (lf 94564711301164) (lf 3557187619) (lf 3557187619)) (node (lf 2040033) (lf 1103466580496564236) (lf 2040033) (lf 2040033)) (node (lf 3211535) (lf 8781388846397831544844) (lf 3211535) (lf 3211535))) (node (node (lf 2214846487) (lf 15033491542) (lf 2214846487) (lf 2214846487)) (node (lf 35738356211759) (lf 123158187737140) (lf 35738356211759) (lf 35738356211759)) (node (lf 1053968771877191842) (lf 1103509463061299236) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3359031) (lf 828753600967917590) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155659) (lf 3260743) (lf 7453223280784909303834) (lf 155659)) (node (lf 1318945) (lf 136354475212807) (lf 1318945) (lf 1318945)) (node (lf 175926222913568) (lf 6711590964) (lf 175926222913568) (lf 175926222913568)) (node (lf 108203214755541699262988326) (lf 1103489672657010736) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 221195) (lf 3539315) (lf 828759099599880230) (lf 221195)) (node (lf 88859811084653856798556166) (lf 8633941003393546321948) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 9150539929242110165056) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960495) (lf 8191029983444245594120) (lf 7449960495) (lf 7449960495))) (node (node (lf 11879456905) (lf 109960491499560) (lf 11879456905) (lf 11879456905)) (node (lf 846771849111306380) (lf 105558888153128) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1513254010252492816) (lf 128657893703766) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 136905775456441) (lf 8191246156226359771144) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1269787) (lf 1035927979182309430) (lf 1269787) (lf 1269787)) (node (lf 11437512784544503480342) (lf 9150449846254446313516) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 990912328639266970) (lf 134702523645972) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3375389) (lf 828750302298767380) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204363) (lf 3375445) (lf 7453376403172240179226) (lf 1204363)) (node (lf 15100813457) (lf 774704900767809564) (lf 15100813457) (lf 15100813457)) (node (lf 6644342851) (lf 1117019159478976564) (lf 6644342851) (lf 6644342851)) (node (lf 135805189808295) (lf 134703328395332) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10537279629) (lf 3506557) (lf 909818389563260966) (lf 10537279629)) (node (lf 57727112241161) (lf 1053928081825906716) (lf 57727112241161) (lf 57727112241161)) (node (lf 15638012101) (lf 9150620994035402981440) (lf 15638012101) (lf 15638012101)) (node (lf 15973810352) (lf 7305631303900850290696) (lf 15973810352) (lf 15973810352))) (node (node (lf 14161207443) (lf 94567060111404) (lf 14161207443) (lf 14161207443)) (node (lf 16040468655) (lf 1035944469373550632) (lf 16040468655) (lf 16040468655)) (node (lf 981901281160872082) (lf 128657893703780) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1720439936224313406) (lf 7231790286609372577804) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 18143888236565) (lf 1053947873035026443) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076653869361651826838) (lf 94564711579692) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 1103490770423824406) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 7305703368091958116372) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 7305793446681575456800) (lf 4630683653)) (node (lf 11476983971) (lf 7379472334386467536924) (lf 11476983971) (lf 11476983971)) (node (lf 55531042054213) (lf 954863183272247350) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139051561) (lf 6124949611188743929864) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 647215) (lf 85764591550471) (lf 8560181059691454447664) (lf 647215)) (node (lf 129204227498147) (lf 864785690750451752) (lf 129204227498147) (lf 129204227498147)) (node (lf 15772377291) (lf 9150566955237920948296) (lf 15772377291) (lf 15772377291)) (node (lf 2023635) (lf 747672310303211528) (lf 2023635) (lf 2023635))) (node (node (lf 954848892909928580) (lf 1053936880133685292) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11215908654132681342992) (lf 126450683117608) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 65426780905495) (lf 134702523547656) (lf 65426780905495) (lf 65426780905495)) (node (lf 3211529) (lf 828750301761896460) (lf 3211529) (lf 3211529))) (node (node (lf 103914386186381) (lf 1117002667811340360) (lf 103914386186381) (lf 103914386186381)) (node (lf 104466222563498) (lf 900819985864507444) (lf 104466222563498) (lf 104466222563498)) (node (lf 15101304993) (lf 1103509462792863776) (lf 15101304993) (lf 15101304993)) (node (lf 3522861) (lf 1071938082557263892) (lf 3522861) (lf 3522861)))) (node (node (node (lf 581639) (lf 3441003) (lf 882806693040783396) (lf 581639)) (node (lf 88255274378863047984037892) (lf 1116978477548339228) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687883331) (lf 8634112154473037873206) (lf 56630687883331) (lf 56630687883331)) (node (lf 13355929156955920744490) (lf 666607517010395144) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 7600842271574581133446) (lf 123155772432412) (lf 130854232637520) (lf 7600842271574581133446)) (node (lf 11068532859376786292748) (lf 15032811560) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7449747535) (lf 8486484175180238897236) (lf 7449747535) (lf 7449747535)) (node (lf 8121147479) (lf 909828288926007304) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237141) (lf 9328951348) (lf 1237141) (lf 1237141)) (node (lf 12282388643) (lf 7822239236948668891180) (lf 12282388643) (lf 12282388643)) (node (lf 52233044189267) (lf 1103475376589717516) (lf 52233044189267) (lf 52233044189267)) (node (lf 3326223) (lf 828759097855049740) (lf 3326223) (lf 3326223))) (node (node (lf 4228112411) (lf 126450683002891) (lf 4228112411) (lf 4228112411)) (node (lf 4228309023) (lf 1116998268757737524) (lf 4228309023) (lf 4228309023)) (node (lf 59930162274341) (lf 101166210785318) (lf 59930162274341) (lf 59930162274341)) (node (lf 3244351) (lf 792716003158392854) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548883) (lf 3490121) (lf 828753601236353050) (lf 548883)) (node (lf 1297054836638056464) (lf 126450683117579) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 106115691323553) (lf 123159932780596) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805726957799) (lf 1103503966308384816) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1269899) (lf 3424633) (lf 855785095410728998) (lf 1269899)) (node (lf 127005875298467) (lf 8043681221830785957916) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729796874309) (lf 1053947873035206720) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943847) (lf 6272586614173472079880) (lf 16040943847) (lf 16040943847))) (node (node (lf 1543675923) (lf 119856096297000) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 1035933474257109032) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 136347495727190) (lf 1728595) (lf 1728595)) (node (lf 893021) (lf 999873890375827464) (lf 893021) (lf 893021))) (node (node (lf 10404368996933625331722) (lf 954868683179196480) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 101717107859607) (lf 1008916279237083180) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241869853) (lf 1103492969312894996) (lf 6241869853) (lf 6241869853)) (node (lf 3490077) (lf 6493992585651732906004) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3490133) (lf 738678305187987488) (lf 1597587)) (node (lf 1335331) (lf 900805692213231644) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 864791189785149494) (lf 13624713411) (lf 13624713411)) (node (lf 9076843046387410583718) (lf 1103503967784779846) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11610988677) (lf 3408255) (lf 101166478917674) (lf 11610988677)) (node (lf 57727649128457) (lf 8634058096983858167836) (lf 57727649128457) (lf 57727649128457)) (node (lf 1044945627757707400) (lf 1008922878185996360) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 974947) (lf 6125057697579801018376) (lf 974947) (lf 974947))) (node (node (lf 1220629) (lf 900814492802809900) (lf 1220629) (lf 1220629)) (node (lf 12819226791) (lf 15033090088) (lf 12819226791) (lf 12819226791)) (node (lf 12544308438262509879364) (lf 1117021365481701482) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3227907) (lf 8191020978444014092300) (lf 3227907) (lf 3227907))) (node (node (lf 51129505521685) (lf 954873077803057163) (lf 51129505521685) (lf 51129505521685)) (node (lf 16711622839) (lf 981879283478380588) (lf 16711622839) (lf 16711622839)) (node (lf 6376054863) (lf 1103472078994309146) (lf 6376054863) (lf 6376054863)) (node (lf 3522857) (lf 891813891221798932) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11074084997) (lf 3424613) (lf 6494001601647080685604) (lf 11074084997)) (node (lf 15235113123) (lf 774704904525938716) (lf 15235113123) (lf 15235113123)) (node (lf 13490495683) (lf 100062269718582) (lf 13490495683) (lf 13490495683)) (node (lf 16712016103) (lf 7305541231908302716936) (lf 16712016103) (lf 16712016103))) (node (node (lf 1302673) (lf 774704900767711243) (lf 999903583229689918) (lf 1302673)) (node (lf 15771984035) (lf 981879282806915112) (lf 15771984035) (lf 15771984035)) (node (lf 13624713357) (lf 1117015866312949832) (lf 13624713357) (lf 13624713357)) (node (lf 1728691) (lf 7231889363602151653384) (lf 1728691) (lf 1728691))) (node (node (lf 10256632915856606773254) (lf 105562176487476) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953460911) (lf 1117021358502264872) (lf 12953460911) (lf 12953460911)) (node (lf 15101239497) (lf 1103490769484300296) (lf 15101239497) (lf 15101239497)) (node (lf 3326217) (lf 6125057699778824273932) (lf 3326217) (lf 3326217))) (node (node (lf 6936696433977169445004) (lf 123159530528852) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 104465551409306) (lf 100062269456436) (lf 104465551409306) (lf 104465551409306)) (node (lf 7181475939) (lf 1103478676735262756) (lf 7181475939) (lf 7181475939)) (node (lf 3309873) (lf 7305604289999667413014) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1630343) (lf 3195245) (lf 999900283352629284) (lf 1630343)) (node (lf 11074289796) (lf 1008906382558543900) (lf 11074289796) (lf 11074289796)) (node (lf 98531217821735768226848774) (lf 8043681241621995257920) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130857656139978) (lf 5682272789415183171592) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 3288473613) (lf 1053928083772227612) (lf 8781650082664010203198) (lf 3288473613)) (node (lf 103915728511147) (lf 136347495333928) (lf 103915728511147) (lf 103915728511147)) (node (lf 6375989319) (lf 1035951073825439828) (lf 6375989319) (lf 6375989319)) (node (lf 974903) (lf 7231979435594699227144) (lf 974903) (lf 974903))) (node (node (lf 1237129) (lf 128651921014836) (lf 1237129) (lf 1237129)) (node (lf 29140480991253) (lf 819749696892747820) (lf 29140480991253) (lf 29140480991253)) (node (lf 12765570287955625000986) (lf 1103490769752735756) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3162391) (lf 882782498147827724) (lf 3162391) (lf 3162391))) (node (node (lf 6375858207) (lf 119856096378970) (lf 6375858207) (lf 6375858207)) (node (lf 12953575583) (lf 123158724673588) (lf 12953575583) (lf 12953575583)) (node (lf 107598678076771388835266596) (lf 134701315129382) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375425) (lf 1044936278686892054) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138821) (lf 3260747) (lf 828755800259641370) (lf 1138821)) (node (lf 12953329823) (lf 136348502524004) (lf 12953329823) (lf 12953329823)) (node (lf 869299194305118368) (lf 15033204788) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 135805324288167) (lf 134703731900490) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 24740957921293) (lf 3539321) (lf 101166210482214) (lf 24740957921293)) (node (lf 1035927981061849222) (lf 9150485866255372320796) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12101532530700077023300) (lf 8634058116775067467840) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16040911023) (lf 7453178234893030866952) (lf 16040911023) (lf 16040911023))) (node (node (lf 3422740499) (lf 6711214091) (lf 3422740499) (lf 3422740499)) (node (lf 4228243499) (lf 123158724673576) (lf 4228243499) (lf 4228243499)) (node (lf 6107619411) (lf 123159932862554) (lf 6107619411) (lf 6107619411)) (node (lf 1810621) (lf 5682263784414951669772) (lf 1810621) (lf 1810621))) (node (node (lf 10537361555) (lf 105562445103168) (lf 10537361555) (lf 10537361555)) (node (lf 100617327796375) (lf 954857684774584364) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810651) (lf 1103512760522489876) (lf 1810651) (lf 1810651)) (node (lf 3244321) (lf 738671708118220820) (lf 3244321) (lf 3244321)))) (node (node (node (lf 872488965) (lf 3473751) (lf 747685504442744864) (lf 872488965)) (node (lf 2886000675) (lf 123155771621404) (lf 2886000675) (lf 2886000675)) (node (lf 14161600707) (lf 900819986804178998) (lf 14161600707) (lf 14161600707)) (node (lf 66527500755045) (lf 134705073340496) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 253969) (lf 85770966892555) (lf 882806693846089776) (lf 253969)) (node (lf 10920940892388331913224) (lf 1053965468576858140) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 12175328513094792527882) (lf 9150539933640156676168) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 811059) (lf 738665111048454152) (lf 811059) (lf 811059))) (node (node (lf 10182836931262867980292) (lf 123156845395975) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 26941189365801) (lf 136347495612456) (lf 26941189365801) (lf 26941189365801)) (node (lf 12544308438262509764628) (lf 1103463281693196296) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3318163) (lf 675616915288408076) (lf 3318163) (lf 3318163))) (node (node (lf 10478164982626875817996) (lf 123158725189704) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12819341467) (lf 1035951071141085228) (lf 12819341467) (lf 12819341467)) (node (lf 123160269373646) (lf 1103472079396962336) (lf 123160269373646) (lf 123160269373646)) (node (lf 3260715) (lf 7305793440084505690132) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221601413) (lf 3359079) (lf 8560036937906308562980) (lf 13221601413)) (node (lf 29140078338083) (lf 864776894657495068) (lf 29140078338083) (lf 29140078338083)) (node (lf 14295801989) (lf 8634058111277509328950) (lf 14295801989) (lf 14295801989)) (node (lf 1925227) (lf 5903624711100845686792) (lf 1925227) (lf 1925227))) (node (node (lf 1433739) (lf 864776894657298443) (lf 909835988728627270) (lf 1433739)) (node (lf 26941055131661) (lf 1053936877918584872) (lf 26941055131661) (lf 26941055131661)) (node (lf 13557596300) (lf 9150620998433449492552) (lf 13557596300) (lf 13557596300)) (node (lf 958565) (lf 828759097586614280) (lf 958565) (lf 958565))) (node (node (lf 10671546515) (lf 116553870114827) (lf 10671546515) (lf 10671546515)) (node (lf 12953460881) (lf 954857684640104492) (lf 12953460881) (lf 12953460881)) (node (lf 1745097) (lf 1103509461182251016) (lf 1745097) (lf 1745097)) (node (lf 3260685) (lf 7305649320498383061004) (lf 3260685) (lf 3260685))) (node (node (lf 8117414155484147122316) (lf 1053958870097805396) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559213) (lf 900825483422728244) (lf 12953559213) (lf 12953559213)) (node (lf 15504007363) (lf 1103490771363348516) (lf 15504007363) (lf 15504007363)) (node (lf 3424565) (lf 720658409120333846) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740205138888510980100) (lf 3309935) (lf 882795692287361060) (lf 9740205138888510980100)) (node (lf 56627600613411) (lf 9150404801462079504412) (lf 56627600613411) (lf 56627600613411)) (node (lf 927851487757353094) (lf 8633977051981774651456) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1071985919098699946) (lf 6272568599774962565128) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 5435957257) (lf 94567328481320) (lf 5435957257) (lf 5435957257)) (node (lf 103915460059277) (lf 981884780365135912) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966972619) (lf 1053958868151599188) (lf 14966972619) (lf 14966972619)) (node (lf 16712130791) (lf 8560145008904202862600) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416360585) (lf 136347495333899) (lf 12416360585) (lf 12416360585)) (node (lf 1387172460461588500) (lf 7379562415175108132908) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 121510733373595) (lf 1103509461450686476) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293463) (lf 7305586274501646270484) (lf 3293463) (lf 3293463))) (node (node (lf 14966595743) (lf 1117012563415990362) (lf 14966595743) (lf 14966595743)) (node (lf 12819292319) (lf 1117002666804314164) (lf 12819292319) (lf 12819292319)) (node (lf 61029942616135) (lf 134702523826218) (lf 61029942616135) (lf 61029942616135)) (node (lf 3522881) (lf 6051252716781923729434) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 286725) (lf 3162439) (lf 6125057707475405668378) (lf 286725)) (node (lf 14966579351) (lf 126458870415371) (lf 14966579351) (lf 14966579351)) (node (lf 175926223028256) (lf 1053958868151468084) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029808136231) (lf 1103509463463952426) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 900799099506311300) (lf 3424627) (lf 1071946878650286116) (lf 900799099506311300)) (node (lf 56628540137507) (lf 1008911880116764700) (lf 56628540137507) (lf 56628540137507)) (node (lf 1646665) (lf 954868680830386240) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 7305586267904576503816) (lf 1957999) (lf 1957999))) (node (node (lf 10805715085) (lf 100064886702120) (lf 10805715085) (lf 10805715085)) (node (lf 846773498580123812) (lf 1116992771199516712) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1071978770998051014) (lf 1117012562409111638) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1693419988264583272) (lf 8560172030501967134728) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1515681) (lf 123157517230134) (lf 1515681) (lf 1515681)) (node (lf 11437512784544503578662) (lf 864785693166534700) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999920078253867210) (lf 1103473178103300116) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277083) (lf 7453178241490100633620) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1204359) (lf 3244369) (lf 101165405175834) (lf 1204359)) (node (lf 106113677893777) (lf 1117019159478976523) (lf 106113677893777) (lf 106113677893777)) (node (lf 4765294659) (lf 128649974808628) (lf 4765294659) (lf 4765294659)) (node (lf 135805726941383) (lf 1103490773108179006) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 95117487743109) (lf 3416479) (lf 7305793449980110340134) (lf 95117487743109)) (node (lf 57727112241189) (lf 9150539909450900865052) (lf 57727112241189) (lf 57727112241189)) (node (lf 15638012103) (lf 1117015865776078912) (lf 15638012103) (lf 15638012103)) (node (lf 1949928) (lf 6493974564656153624584) (lf 1949928) (lf 1949928))) (node (node (lf 14161191059) (lf 128652189450280) (lf 14161191059) (lf 14161191059)) (node (lf 11879702699) (lf 981901273039798312) (lf 11879702699) (lf 11879702699)) (node (lf 14295916691) (lf 9150621008329054142554) (lf 14295916691) (lf 14295916691)) (node (lf 210014640652350) (lf 6493920523659648335884) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14698111123) (lf 105562445217856) (lf 14698111123) (lf 14698111123)) (node (lf 9076653869361651925158) (lf 8634031084182186917932) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810645) (lf 134702523662358) (lf 1810645) (lf 1810645)) (node (lf 3211559) (lf 7231889370199221420052) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3473755) (lf 101165807829024) (lf 2483134469)) (node (lf 11476967587) (lf 774704901304713244) (lf 11476967587) (lf 11476967587)) (node (lf 46734143692867) (lf 954863182332723254) (lf 46734143692867) (lf 46734143692867)) (node (lf 57731273269289) (lf 5682227753418909384712) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 385031) (lf 9060401163) (lf 7305793455477668479024) (lf 385031)) (node (lf 11745468587) (lf 9150620974244193681436) (lf 11745468587) (lf 11745468587)) (node (lf 15772278987) (lf 1117002666804428872) (lf 15772278987) (lf 15772278987)) (node (lf 2007251) (lf 7231871349203642138632) (lf 2007251) (lf 2007251))) (node (node (lf 10537312389) (lf 1035922479140667403) (lf 10537312389) (lf 10537312389)) (node (lf 35737416572945) (lf 126458870415400) (lf 35737416572945) (lf 35737416572945)) (node (lf 47834326425623) (lf 1103473177297993736) (lf 47834326425623) (lf 47834326425623)) (node (lf 3547567) (lf 7305604284502109274124) (lf 3547567) (lf 3547567))) (node (node (lf 121506840682651) (lf 1035937874518523976) (lf 121506840682651) (lf 121506840682651)) (node (lf 12819259547) (lf 1116987273641754668) (lf 12819259547) (lf 12819259547)) (node (lf 122610177917086) (lf 1103489671583268896) (lf 122610177917086) (lf 122610177917086)) (node (lf 3440941) (lf 8781541973183208931348) (lf 3440941) (lf 3440941)))) (node (node (node (lf 73735) (lf 3309929) (lf 792723699739787300) (lf 73735)) (node (lf 29140078338053) (lf 85768618278940) (lf 29140078338053) (lf 29140078338053)) (node (lf 47834058006599) (lf 1035927976699265078) (lf 47834058006599) (lf 47834058006599)) (node (lf 13355938164705535475786) (lf 7231790284410349322248) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1433759) (lf 981870486713761803) (lf 111063023091786) (lf 1433759)) (node (lf 11068262641749675245580) (lf 116553870114856) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5436465227) (lf 1117009263874195540) (lf 5436465227) (lf 5436465227)) (node (lf 2023543) (lf 855785093397463048) (lf 2023543) (lf 2023543))) (node (node (lf 10805764245) (lf 15033524276) (lf 10805764245) (lf 10805764245)) (node (lf 3557187603) (lf 1053936877918650412) (lf 3557187603) (lf 3557187603)) (node (lf 2040009) (lf 1103469879031496716) (lf 2040009) (lf 2040009)) (node (lf 3244303) (lf 828753600296828940) (lf 3244303) (lf 3244303))) (node (node (lf 4228128799) (lf 15033090059) (lf 4228128799) (lf 4228128799)) (node (lf 4362592311) (lf 105559827677236) (lf 4362592311) (lf 4362592311)) (node (lf 59930430971973) (lf 1103512761596231716) (lf 59930430971973) (lf 59930430971973)) (node (lf 3408183) (lf 7305658333195195957270) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 286731) (lf 3293511) (lf 738675006653104154) (lf 286731)) (node (lf 35736342749213) (lf 136354475335800) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115691421873) (lf 126450683002932) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407277777123) (lf 1103490772168654896) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 352267) (lf 3252619) (lf 7305703377987562766374) (lf 352267)) (node (lf 88859811120682653817520134) (lf 9150449837458353291292) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874311) (lf 123158187917376) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927759) (lf 8559964864919107715080) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879587985) (lf 116557292929064) (lf 11879587985) (lf 11879587985)) (node (lf 846773498580074636) (lf 981890277923356712) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 184723389923344) (lf 136354475212886) (lf 184723389923344) (lf 184723389923344)) (node (lf 16712016057) (lf 8560181037701221892104) (lf 16712016057) (lf 16712016057))) (node (node (lf 10404098780955983101962) (lf 1116992772475125814) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 101717107957927) (lf 7822320301741961707564) (lf 101717107957927) (lf 101717107957927)) (node (lf 999919527894007962) (lf 1103486372243030036) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3391773) (lf 7010483405318030360596) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335435) (lf 3391829) (lf 891797393983979546) (lf 1335435)) (node (lf 15101075617) (lf 85765396955164) (lf 15101075617) (lf 15101075617)) (node (lf 5033746499) (lf 1117021358502264884) (lf 5033746499) (lf 5033746499)) (node (lf 9076870068535266394310) (lf 1103509465208782916) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11611021453) (lf 3539325) (lf 999890383050244134) (lf 11611021453)) (node (lf 26940786647049) (lf 1116978477548617756) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490495625) (lf 9150639008433912496192) (lf 13490495625) (lf 13490495625)) (node (lf 1900720) (lf 720650712538939400) (lf 1900720) (lf 1900720))) (node (node (lf 12013756563) (lf 94561490010123) (lf 12013756563) (lf 12013756563)) (node (lf 11745452199) (lf 1053958868151468072) (lf 11745452199) (lf 11745452199)) (node (lf 1744981) (lf 136354475212900) (lf 1744981) (lf 1744981)) (node (lf 3162371) (lf 7305577262904345001996) (lf 3162371) (lf 3162371))) (node (node (lf 18143888236557) (lf 1116998268757737483) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076653868811560468630) (lf 1035922479141011500) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376087639) (lf 134700241387542) (lf 6376087639) (lf 6376087639)) (node (lf 3326247) (lf 792714903646765076) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 882793493264105504) (lf 4630814725)) (node (lf 12013854883) (lf 7822194192156302082076) (lf 12013854883) (lf 12013854883)) (node (lf 55531042021381) (lf 8634031089679745056822) (lf 55531042021381) (lf 55531042021381)) (node (lf 66527500509225) (lf 6493884492663606050824) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 81605370723245044590002182) (lf 85764591550475) (lf 909823887121399856) (lf 81605370723245044590002182)) (node (lf 15772000427) (lf 900814488306286632) (lf 15772000427) (lf 15772000427)) (node (lf 129207314768067) (lf 123158724902984) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023603) (lf 8560036922513145774088) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 1116987273641295883) (lf 1237015) (lf 1237015)) (node (lf 11215908654132681310224) (lf 128649974808616) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12618104422856248672326) (lf 1103486371437723656) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3227913) (lf 7010483400919983849484) (lf 3227913) (lf 3227913))) (node (node (lf 88521223348365) (lf 981901273039798283) (lf 88521223348365) (lf 88521223348365)) (node (lf 104466222563482) (lf 954863182198259764) (lf 104466222563482) (lf 104466222563482)) (node (lf 123709958095008) (lf 1103512761327796256) (lf 123709958095008) (lf 123709958095008)) (node (lf 3178801) (lf 6051225692985136201750) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122439) (lf 3457387) (lf 891813892295540772) (lf 1122439)) (node (lf 94569074278532) (lf 7084369465202851627036) (lf 94569074278532) (lf 94569074278532)) (node (lf 98530627489893313900199942) (lf 9150620988537844842550) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13355938164155175485482) (lf 8191020976244990836744) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1187857) (lf 85770967482396) (lf 7305793463174249873470) (lf 1187857)) (node (lf 11068532857727317475340) (lf 6711312424) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5302214727) (lf 8634058127770183745620) (lf 5302214727) (lf 5302214727)) (node (lf 8121147447) (lf 101164197216264) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805764233) (lf 126450682724363) (lf 10805764233) (lf 10805764233)) (node (lf 12282388627) (lf 819749695953223724) (lf 12282388627) (lf 12282388627)) (node (lf 52232909905995) (lf 134702523580428) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178773) (lf 7305703363693911605260) (lf 3178773) (lf 3178773))) (node (node (lf 6375596059) (lf 136347495612427) (lf 6375596059) (lf 6375596059)) (node (lf 11732417495893667069982) (lf 954873077803057204) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 107598678076773038304280644) (lf 134702523793446) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277119) (lf 8560081966206000955414) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 548899) (lf 3162443) (lf 7305658335394219212826) (lf 548899)) (node (lf 1297071879269629968) (lf 126453166162020) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 106115557171377) (lf 119853479051316) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407277777095) (lf 134702926594110) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1400971) (lf 3449251) (lf 882806693175001126) (lf 1400971)) (node (lf 127005875364007) (lf 1008916278163341340) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120437257) (lf 1116998268757917760) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943823) (lf 828747002958528520) (lf 16040943823) (lf 16040943823))) (node (node (lf 1812111379) (lf 15033491496) (lf 1812111379) (lf 1812111379)) (node (lf 4228259887) (lf 1053947873035026472) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 1053968763756265558) (lf 5839167571) (lf 5839167571)) (node (lf 208914994790492) (lf 1044909887320621064) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 10404368998033136959498) (lf 954868679756480523) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 135802102669479) (lf 900814490185564204) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241820701) (lf 134700107169812) (lf 6241820701) (lf 6241820701)) (node (lf 3522845) (lf 828752501322055700) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597603) (lf 3539285) (lf 8560027928508030550048) (lf 1597603)) (node (lf 2617548835) (lf 954848888546983964) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 1008911881861595190) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266164902) (lf 1103509465343000646) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11611119757) (lf 3441023) (lf 891806190077001770) (lf 11611119757)) (node (lf 10920940892388331929636) (lf 9150566931048665137180) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1663051) (lf 954873078876897352) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 6493992579054663139336) (lf 974931) (lf 974931))) (node (node (lf 29139004465171) (lf 954857688062918700) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040452263) (lf 6711590952) (lf 16040452263) (lf 16040452263)) (node (lf 12544308438262509879316) (lf 1117019159478976612) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3252619) (lf 8559955859918876213260) (lf 3252619) (lf 3252619))) (node (node (lf 51129505521677) (lf 109960223178824) (lf 51129505521677) (lf 51129505521677)) (node (lf 16711688377) (lf 8634058105779951190060) (lf 16711688377) (lf 16711688377)) (node (lf 6376054815) (lf 1103473178505953306) (lf 6376054815) (lf 6376054815)) (node (lf 3162411) (lf 101165002522644) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221568645) (lf 3457381) (lf 828753601907441700) (lf 13221568645)) (node (lf 8338730055520019054755) (lf 8633850931400998748188) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14295802051) (lf 1116992771199778870) (lf 14295802051) (lf 14295802051)) (node (lf 15638257865) (lf 630578719991365640) (lf 15638257865) (lf 15638257865))) (node (node (lf 1433745) (lf 85770967089180) (lf 1044939579503476798) (lf 1433745)) (node (lf 8633859947400709554314) (lf 123156845396008) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14832722061) (lf 1035937872303915080) (lf 14832722061) (lf 14832722061)) (node (lf 1108019663920054450) (lf 7305676339897124077576) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10256777031044682629126) (lf 105557411659787) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106114751766673) (lf 819749693805723692) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711950549) (lf 1103492968507588616) (lf 16711950549) (lf 16711950549)) (node (lf 3178765) (lf 6272631652368769122316) (lf 3178765) (lf 3178765))) (node (node (lf 8117288054694580748428) (lf 116557293060180) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1581245) (lf 1035927976698888244) (lf 1581245) (lf 1581245)) (node (lf 7181492323) (lf 134702523777060) (lf 7181492323) (lf 7181492323)) (node (lf 3326257) (lf 693636811356061718) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1122313) (lf 3162479) (lf 1044936279626416164) (lf 1122313)) (node (lf 94569074278532) (lf 819740900799725596) (lf 94569074278532) (lf 94569074278532)) (node (lf 98531217821735768159698950) (lf 1008916280579260480) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130857656139946) (lf 5903633718300100444168) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 5435957261) (lf 1116978478555529244) (lf 1044942872669454404) (lf 5435957261)) (node (lf 97318390292621) (lf 864791188308672552) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 1053965472334954580) (lf 7449731143) (lf 7449731143)) (node (lf 7986798679) (lf 7453340364479616499720) (lf 7986798679) (lf 7986798679))) (node (node (lf 1515671) (lf 128649974415371) (lf 1515671) (lf 1515671)) (node (lf 1387172460461703204) (lf 8486322023603420708908) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12765561280206010400794) (lf 1103492968776024076) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3211543) (lf 891789697402585100) (lf 3211543) (lf 3211543))) (node (node (lf 10805829787) (lf 1035947767908483083) (lf 10805829787) (lf 10805829787)) (node (lf 106115691372719) (lf 109957874253876) (lf 106115691372719) (lf 106115691372719)) (node (lf 107598678076773038304034852) (lf 1103503965637296166) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3408193) (lf 8191210135125922136086) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204357) (lf 3293515) (lf 7305676349792728727578) (lf 1204357)) (node (lf 123708011454623) (lf 136347495727115) (lf 123708011454623) (lf 123708011454623)) (node (lf 869299194305052832) (lf 126458870415412) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 128108608413863) (lf 16443179088) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 80999653353768227677749252) (lf 3187075) (lf 999900283486847014) (lf 80999653353768227677749252)) (node (lf 1035927981531652230) (lf 1008922875233206300) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12101532526851584983048) (lf 9150566950839874437184) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 131407411994831) (lf 693629114774667272) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5570224147) (lf 9328951336) (lf 5570224147) (lf 5570224147)) (node (lf 7449468971) (lf 109957874253864) (lf 7449468971) (lf 7449468971)) (node (lf 5839151171) (lf 1035951074228093018) (lf 5839151171) (lf 5839151171)) (node (lf 16376365244) (lf 5903624713299868942348) (lf 16376365244) (lf 16376365244))) (node (node (lf 14698127515) (lf 981890277923356683) (lf 14698127515) (lf 14698127515)) (node (lf 105015642742935) (lf 8043735273822407524396) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832853149) (lf 1103469879702585366) (lf 14832853149) (lf 14832853149)) (node (lf 3277089) (lf 8560027921910960783380) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1409359877) (lf 3490135) (lf 7305676353091263610912) (lf 1409359877)) (node (lf 3422871587) (lf 85768618180636) (lf 3422871587) (lf 3422871587)) (node (lf 15235342531) (lf 1008916279908171830) (lf 15235342531) (lf 15235342531)) (node (lf 57731273498697) (lf 134705744511056) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 385041) (lf 9060024331) (lf 891813893100847152) (lf 385041)) (node (lf 1400875) (lf 1117015863360159772) (lf 1400875) (lf 1400875)) (node (lf 12175328519692063694858) (lf 123158724788296) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 679987) (lf 8560027915313891016712) (lf 679987) (lf 679987))) (node (node (lf 10182981046450943836164) (lf 123156846141484) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35737416622121) (lf 123159932780584) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832804037) (lf 1103464381204840456) (lf 14832804037) (lf 14832804037)) (node (lf 3326211) (lf 6051225687487578062860) (lf 3326211) (lf 3326211))) (node (node (lf 10478164980977407000588) (lf 123158724673547) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12685041835) (lf 1053965469650599980) (lf 12685041835) (lf 12685041835)) (node (lf 1008928926708908190) (lf 1103473178908606496) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309867) (lf 882786896194338836) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074183301) (lf 3408231) (lf 828755800930730020) (lf 11074183301)) (node (lf 55528894275619) (lf 900805692213329948) (lf 55528894275619) (lf 55528894275619)) (node (lf 954873085387358340) (lf 9150566945342316298294) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 61030211084387) (lf 6051198663690790535176) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 1695883) (lf 900805696441352220) (lf 108863999836230) (lf 1695883)) (node (lf 24741897609229) (lf 1116987273641295912) (lf 24741897609229) (lf 24741897609229)) (node (lf 14765605004) (lf 9150639012831959007304) (lf 14765605004) (lf 14765605004)) (node (lf 958549) (lf 7231916385199915925512) (lf 958549) (lf 958549))) (node (node (lf 12282159251) (lf 119852807651339) (lf 12282159251) (lf 12282159251)) (node (lf 864788446912544912) (lf 94563771777068) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 2040021) (lf 1103512759717183496) (lf 2040021) (lf 2040021)) (node (lf 3293453) (lf 7453223273088327909388) (lf 3293453) (lf 3293453))) (node (node (lf 8117414157133615890572) (lf 1053958868151468043) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12953559197) (lf 954868679756480564) (lf 12953559197) (lf 12953559197)) (node (lf 15504007331) (lf 1103492970386636836) (lf 15504007331) (lf 15504007331)) (node (lf 3473717) (lf 828752501456273430) (lf 3473717) (lf 3473717)))) (node (node (node (lf 79791760605864921497911300) (lf 3342703) (lf 891802891542118436) (lf 79791760605864921497911300)) (node (lf 30239724216359) (lf 7379562406379015110684) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486430125394151096454) (lf 9150485886046581620800) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742821) (lf 6493929528659879837704) (lf 7315742821) (lf 7315742821))) (node (node (lf 3288604689) (lf 3489988619) (lf 3288604689) (lf 3288604689)) (node (lf 103915728511141) (lf 123157516566568) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714443) (lf 1117009263874310228) (lf 16040714443) (lf 16040714443)) (node (lf 16712130743) (lf 7305793433487435923464) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220745) (lf 136348770959412) (lf 1220745) (lf 1220745)) (node (lf 1499191) (lf 7822284272944942678060) (lf 1499191) (lf 1499191)) (node (lf 122610245066955) (lf 1103512759985618956) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326231) (lf 675621313334919188) (lf 3326231) (lf 3326231))) (node (node (lf 10671579287) (lf 1117012562409111563) (lf 10671579287) (lf 10671579287)) (node (lf 864796144030826654) (lf 981901273039798324) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61029942616103) (lf 1103489672254357546) (lf 61029942616103) (lf 61029942616103)) (node (lf 3547567) (lf 6272613645666841002010) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p41442 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a0e0f6808d250549c60339270a513100c53f528787061eb2942c5050b8d4a0e08d8383241549d693a84d0a50300f4051527f875e05c41d3527d86521aaa93dd20d0f7549de2738067085e49da93cc06724ef12442385273a4e6033a93ac02b01d949ce3b3920d00fd49c6004807c8edb1db4067526f80ce055a936c665098149ae1bf8298a4d34834413473780ce1cda933c763019d4996248850a84f309e41464885914e2214360526380ce0a94020807aa4c30d6420f525fa41a1f4a92ed1dd0105496e07c82a9062a1eb292cc87b0f3e08528e4c403069d1eb603391f3109a1eb41458013000e47228f9c0670ea61df48f947ef90f61fba8e9c0cf23a6085a92bc2d906bd475600c80cf23aa1cca3dfc84d0f7d495619686a2900b223c402525384e209d4928c247061520463f98810a3c7478c067524f80b6493617d924b848e09ba3b2c765019d492619686a6a48f48a4206524582120d7a907d20f0425490e1ac830aa3b709148ed524180ce03c404f807d247f48343ad523d823605528d8c073236148ee05b830c8583023c16052218db6488291cc69b0d4d48de1a0840ca46b019c07c81e5042605548f5879ca46721ec3de523190561fcc3b0522f8f7e21343af522d89da1442915c10906020d7a901c09302120c049015229912a1fe2913c32905311c1e38392258e2e224c45388a4a4471f7c3d9c8810f6546e606791b900f91d163a28834a3630ca48d852218dd21c1a90fc3390d55487645a8843914e210a90dc5af1821486631d86870d51225644b88948ed71dac067482f914e20ba90bc63d222d22c645988b12339485628285c28e8304143a051b781aa036c8db521386761aaa3dcc0cf23aa1ee23dbc89f0f6d484611e860705251ea644787a8a41f1e74906c88f0e9d481e03582a9240d482e03480cf23d2056a904c6e106ee466c38347d18f721f441a55207807e01ea3acc8a10eb146ee8dd834aa2331b0438b911911051d263a48728a40b1b6c3a4919ca3871b048e18850a407016c05c51f7811e01ac11e91f7058648063d391ff91421ee28fec06b23ed478e3b1889f0ead1e9607a82e106951d06049805101711cf640880cf0e821db2398c7a50f5a1cc439e874b101e478a8fdc767019d1cde06787630ece1cc439b874b1016478e8f1807ea3f3223c40551f7847a0a328fac42f0a9211da8f9c07b000a05528f8c09f069247be3ac87d191421f428f6d1e9019d1cee39d80cea3d7223c3bc51e98ef2223c3b3473b8e761da28f3c0fb23cb033c3b5834d0fab1cf43ea51e3801211c23bac89f0ee94786034804101f2477e03d91dd819e46e68dc874aa3b70cd4039839105311dee43d87868e771cec3bd8154a38b47143d251d983d605528ebc89f0f4947368e687748f0722843c14807913e201a8cbc0cf232e1d8a8eac8a10ec9474e8dc8798a3a303541af51cf819e1d8c8e6c7310f3208528e5c77b10f61eaa8e4c15500f6471e3ba91c5913e1d2a3b8c8a10ee1470e4598882a27f026489f51c18e7a1eb28dfc8b510d7229c43542798f5a033c39e876a84e309c40108278a37b08f414551bb819e1f3c8dcc89f0ec546de02c80b8a36b18ec35451b380e60cd48d8c245053146be0398335048a0a6a8d6d1070e0946ae03a8433090146a6011803704dd469e37891a58e4e1d2645887491147228c38b510b8dd2442a3f5c63b0d4d1d1e3a387eaa347093c12886d6a2d30f7c2d591688e8b1d1444d51a18dca1c7a8cfc0ad09c546763748728a337224c3edc8a70fb51d0e44a87430ff210128ccc33b0809465e3989195904614328c9c6f708d6153a8c8d1430071463e37a8728a31b1fd43f2c8b30fc9462e1ed911ea3130f6c371911ea30f196435351858b3e1c7a3eec7dd080e1d0c3fc5183916222cc3ec518186f2451638b91450fb91c2636d8708a2ff167438f517d86c60a0c1c34887910e1b028bdc7911063225c4184841908222cc3c65179916621028bbc841116622428bac10f06bd45ce3a187e9071120e64598838a2e30f3c1e8837105ad45be44b87dca2db0d741aa80eca2d716ac056822903b545a611380ad03b5459e3629120a2cb0cbc16b480188a20064400889f0e5d458e2ce84cd09b5458637a83e7070d457e36f85170a694576124824707a5456e1e783d3012e091c19882d6a2b3026427d843b09a1455e1ec83d2a2ab035406c85bea2a7140410385bea2a30f7438f447d80ea11f28a7c80d229b21ec3bd514b88fe184430d86d6a293037c0728038a28f1c5c42a9145912e22a28a1c24904961b5a8a0c07509f611f289fc4fd09a144f635386af065a44ee28280eca273168c26f513783fa16fa89ac4e70a1d44ce2d184e2a263034c0708232a25f039c119512d80de043404344b180de12c404345c18a16201c44f88228b7b170407485bca2571c5c20288a5114e1fda894c6c7224f16ac892c3e10e3d448e363912187be447e2d5871ea23b15cc88dc7171082446645988a2a22f1b6c38385f1222b224c429c8a710a5444e17487170f92220445551118d8e443e2d1871ea21b18ac87f510b8e0e442639391079122441645988b0a20704c40d451018db61bbc38450f58a4a149c01c50f38db61c2435c8376a14b43d48798607214943fe126832f054143f628e8572a1f70a0c15b47058db61c1224ec46b0939) (q (ReplayFast.packedGroup 6 0x10541af53598a3215ca9abd15d04e94d5611b9263238a0a2a874c4ed09d243a486e861726a7128c23f535189d6213a9a7c071040a03b29a6c1b326414d2e20b871ea69300f424b933aa68f01f49a2c755105614429a1c03d035e02829a0c6970cf14cb61ff83db26594cfe196835ea67b13b48cb52af80e24aba99dd21100f94ce63ab80a0a66f1efc3af887ea66b0c0c887533383da063a998c3030e3d4cbe1ff932d86d60f4a995c3f501d94ca6104913aa64f176c33d5325884e11ba991c69701d94c8610a80a10eb21e6a98fc43708bd44ee19c913aa63b1404241531b8ee61d6a98cc50108f94c5e3ad80a0a62b00f403d53139056144a988c03704e91dbe3b78799027a084c987c3770fb61fdc202530d894611f2985c61709094c260ab914d0e714c1e182871ea60b10cc23e530386fe0ee297fc84f0eda1d2c40892fea60349a428952ff80fe002423752fd8dc61c7a97dc54902b54be610485bea5ef10cc24252f5805209ba979c7d5069d4bc62fc8484a5df169c38f5143a28609da976d20d00fd4bae39f87d8a5d3109c23852e78ffa1c5a972c50301d94b8e137824b0cf54b863d48826a5bf10cc251845ea5bb074405c52db86720ffa96cd1470be94b0e2a7883f11054aee08d81e30eae1e040c7528b8866117a941c74f00f54a0604f92590eb949e63ac80a288731c5c3fe8406886f10e421b86d6a4df07bc427526d80f6499e8e391d8a4b70ddc1c392418fca1f623e8c31305b608e43e882c2a3c703d402382e123c548463a691f78eb202828fad1bd0f4e47c68ff82c4875b46f43d5914d23b10e961d286cf07591ef63de87ef07dd1d9e03987668b6307d42d851e3811647c23bcc08b0ef109e60358278a29701d48a5473d89de1cf2398c06d0e6147860f291e0a3930c7496148b381fa4a2a457c4eb0a2122b618b91c89157024493648a986424a0a453c06d2421228627891f4913f022c920489783ca4aea3b4c06f0ed1223e03a91e2911b0794937488783ca496a440c4e924f121fe045928090fb0c6c8fb407f80ce01fa03dc06700f50206033808080fb019c03e408380ce020a2f9c6dd0be517d636e85f4831f02340c7428b80d60a2a051c08b01450b0e04782c2832302340c84197811a065a239c06d08e511c60368470813f022c04f44bd812212f2237c06d08dd11de036847688eb01b423a4193811a064a147c06b051d0a4e0358292851b01ac146429180d60a420adc06902b5055e034815682b301a40ac415580d2055225dc091097512fe04884be8143022c05040a5811602921bdc6e106f50de6370837886fb1b841be45398dbe14e229ec6df0a7914ee36f853a8a6f1b7c29b43778dc20dda162c08f0589130604884c08a6b1b7c29a4195811a06522fbc6dd0bed17be36e85ee8be31b742f8487b912e221a430c89710c11fa644b87e890ab225c42a4877914e22323e2c8a70f891e3e453878e8e6b223c39a4773911e1dca427c89f24cd1cbe44f872e902f227c43b47ff913e205a3fec7ff0ff91f8e3ff87e28f9b1ffc3e647b58ffe1ed23cbc7ff0f2d21264278848907f213c41f4835909e20d240ac84f10291e56427879490df220443748639102218a409c8811025215e44088568e7f22cc39f4869916621a242ec8b310b91fce3f9887e90571fcc415484d909a21f2433c84d10cd1e7e43d879e8d0b2284342473391421cca401c8a110051e8e45087a28e2f22bc38b48a5915a1c5a446c8a50e2d222e4558716911322a438b46c1911a1b02441c88b0d8121d644486c08e7f220c360468590ea1a1200cc73f00311ce639c80188e6b1cd400c47338e660062397c72f00314b4e07c806725a54b5e0f6831d07dd46f603591bca3b3046c03491d8a59f078c967522780e6489a8b2c09722c94436039910c853301cc14c42a180e60a8214ec07305390a6e039829a853f01cc14f42d7812e0b5a23fc07508fd059603881648173024c05c45438dca150a043c06f010d1c463718710a207025488141a9812a06a2240c0750901120e03a8482a28310ec8a052d580aa44b287fc07321fd4b4e907807aa5a30b6413752cf811a045c0d6818ea59b178401c52cb8fbe1f2644087c8a40f03ec90341d787ba0c1a0eac1d70e3a0752964c31701fe100c1a452c3811e07b4961818ea58f0a8c1a5523d83da01ac1c1923c8e9f1d3c447879d04294b16411850e8b6316bc2d8920a890b01d424252c38f0e0b12960c5cb257f07f42e2523387b20f423c3d2330f0d1fc642687f090431fcc41052bd8eae1e0644f8780a57704540aa52b98bd6342295bc4e70a154ad61329116a567100c10b52b18202465a957c1f901d94ab61228274a557091413952a981aa03642e352a78f720b12952c3330d4549ae0378055010d1da632b8086819f1da406751e38956021a3bcd1e301451d9e03380cf00ce1d9c447877924d60552951c2d906954a86047920aa53f201c3a5473d80ce024439e9276a53b1ffc3fe840ca5371e0c40452998126026426f526d885e49b2885c6db221546f618d91bca52f202440cc8a110314a5604b832701d91d8e03380cf0ec6227c3a5807f000e09e2949c35b01d94a460339290a3d3033c8f481569017033c3b18767113e223c3a5880b252301f4004846e89a30264268528f8136137a946c073065203b2945c4970a15) (ReplayFast.packedGroup 6 0x552a24c3292881511e35a86bb0a9d469e3408689234d511612982550dad510e04783130ed55106122829aa87f01ac11b872ea6a710cc9a9543d821e10641af543b8c0e11d2a1cc11b23d150de04884f1109d50d615a90a0a8670c840fa91faa86303ec07e9066a85f1bc4393542d821e07ec076542b821e50a60fe80eca84f140c24150f3912a43ca458c8b11121509688a8704a84717542fa5421a82a03b404a83d2a44b1b6c9129100a6df4dbc237521da43a15d29c1c1071e650e362748491270611d21c2c3850d720e323e8c6650fa1507e01e80a0a83b15c425d522f85ba48baa0dc23d245f027c91782c0a83307ac08d818ea82f0cac1af5415812e0cc407654138cee4562a08c3350531503e08a811b1e395036399874ca3d301a48f4527ba4f60b02a05c2dd281308f4160540780c609d2a02c0630071500e11c82df058150062ee87010dad4ffe1ab83dd27fb02bc18553fb89ee17f423853f981d6036414d8021010d4fde0ff812902c935de27d8d76a3db07948f68158a7eb19a49f9c3e3057e0f329f8d16f0ff14fbe1f8836b07994fb62d580b703bd4f868828724a7bf0a0c84a53d18ba617c2513c85d10a1281e3258704837306e45138565140d4eb619883fe9aef10ec23f4a238f2e06fa50ac85510d927de37193b893db0dec4edc6bd0be92726371912492df0d8c3f18376928f20d445249238dc64e9a0dcc1b9112648844918a148373285443581b9144623ce33f939e8373210c0dc93ad140d06e64e48a150d06251c1ec88430372024404589ed13ee4f449ef89db0e3e36546bb896f016e04e447953df93922854341894727a70f648d049ed811a02449c993de93931b6c43b8a0710864eb44e489f70b2616544ed88f30dca4e9a4e4ca0710864eb450a86e927a623cc2cb89db22c6133437289ed08b211742c391390e3e27242d683d90c9202e4382810911221aac88293e0a7a7210c9d683db0e3e1b1c9e953eb8db621da4f6c08d0122145429189ed13ed4fa62d78578a7cf148c2a153e5816e138a9f1c59d016e067c0ee53e18d0e1c929edc681114621a433553d986c60f9c1c453bb911621bc33649a990d21f0a0dcc1b91429232e44993be837326a428a88cb0372276c9dd89f70e2a04d49df8893105e21ac29c939f088a458c51149238c96248a9e9c86b273e288c0cf84cd0b1926a646581b913b6165c4798a07277627dc2c893bf112244140cf93d90b1216b48ce41b98dd2052438488cb11e64eec4fb85230dca164438a8135011a022c047889311221e3c3e2886b220a06e438f83d9128e0bb44d484cd14464e7c50a49a991964eec4fb85910dd2161c2d68729080626a29ddc8cb0b2a164c479814913b527b62bc85af13d9232e09a808d0116281c46589f727a64eec0df88f312de16941ed93db27bf46844ed53db8dd202340489393108a45bc44a837d0e0a17a450a53bb919627dc09a808d01221e449dd878ca7a7232c4fb81350db6023404888a311124eee8bc916f0aee1afc9dd48cba7a6232c503813527b54f761679156a7b71b6c45287950b32023404581bf11e64f640cf92050b5a16229e9c1350dd2145429189db278f4f1c29b48cb940e166409a808d0116232c28a86c70a46276c29b88370f2e06fc9d388f29197281c2cc81351196161c50a93d18cfe4f6a465c5ad0dd24f4c45a872907c61c9434385b90b7616644658089011a022c9ec88f3037e1e448b793d127ba160c9ef83cd27c2251c16380ed015e44e29f0c68314294f7e1ec83c3128e19e43408a22a7bb16341e783d9128e1a049edc4cd14454f661f1859907b6067c1e793d78d921c7a9e9c5b90b760234045878f0fb606fc479819f27a54f56115841ca7a7232c04483db27a20f3c1e9833122d603b29e8c36127754f3e1f183cea79b16742668586a797167c0cf8588a7931a1c35353c7906a4f1644d8708a78721149e0c8310a6d4efe3748708a77b224c38453bb86f225ba949c35325254ee61ec871ea727164c9c953b78dda1c249dad229080d4ece114821b01d94ec609c81bea75f21bc44553ad811a02442c885990b4227dc9c989daa7570b3c33b53a9830207624d4c3d713514e9e1ed871ea74b0b3c1e653a386b21aaa9d0c24705ad4e7e048808f27294e7644a886ca73748943845399841a107a9cbc845112a1c229cac5d50cd94e4e28c8576a72301ac40791f923824e3e8fd800f05194e36049810701d94e2e38e84daa71316742c650298866128423e48758c16218c43a4ff789a210d48994fd980be09d27e9cfd303d63fda7e9cfd91fa607cc8144fd983e207b40fa8fd89fef07bc0f68ff6a70f10bc249938588e24e0e94f807e8b0314040fb936d0b0208a42df538180d21524450914f02b54dfe022806901e64dec44b937d8eea1d5a9bdc1b3013d4de618b840307dd4dde02180fb056a126403f53758bb619d29b9c5a503bd4dc6021848d08e24dbe94f807ca6db1604881536b8bfa1a4a258c10d00ae12c2969c40303ce4b4a9b4c1f1070605529b3c0f70092028a9b2c0550966021a9b1c74b00fd47de8fb87a6a3eb0c6c11e838323e94b362f192cca6c315ac2df5339806a049409384850c43188431386d6887f00f499c443d887e10f436b52a7811e0c74953535f8b46136a9aed1c5051948f61c1923d23960a2a9adc32b021e))) (q (ReplayFast.packedGroup 6 0x55b4ab8806f2aee55ee77484891ddd55e61328962aaef06042905571890e00ac00d95712aeb150422f5573854a41caab8c49100ea0604aac556daada55ae290956b00ea06049b89558aadf0f8449f556d8a4201d403781811dd555ae29085412ac955a635c8378aacf224ca91c7db290d39ce1c190f08a4339cc03a806f1cd23f0c24d8fc51f6a1c3ca918a0f1192125c07e80731f4601944f28521140155962439554aa4739cc03a8fc31cce4c6e2438e638056006c73145218dda1c14449889110a620e4a23854f0be6147c2908041046e50349314e73aa4639cc98d55638552245a98dc491263654247ce531b80e63e9415289169ce7121ca91848d092200ac00d8fbf1cc7156422f4e61835e4c6a120c06f00e6398419183151ce61a94731423f848208fc39f552380de121c015801b2a461564736845f1ccd548e03795231cdd558640691f9229a47ec0068156aabf122c7814ee58baa19fc2f84ecf9dca3b3a40ac815113555760c08eeeaab70c8494346378fb60df2319c6370d9618caaacd0df2aaf123486d55558056006c22f55538a8215a2aa8c13f0a5e15a2aa7c30104e54c6e045803d01421d6c3ab920d23d6213c03d827f02a940160d9931a9e8f3d1c80281b11ea13d1e0d981ad1e8d553635f86b90a9d552e3ba8154aa9313649985547917e213aaa2c6e90e49550e2668674aa830c0c1af4f0d80de01d47865297a52e12eaa9fc42f097550e60f59438aa7b0384013953ba31606a2a9cc8932a6f1f6c1bb552daa5a39240d88e90aa5b06cc0d68e46aa5709a434185f6a637028498d813eaa3f01bc04580911ca2135477648c7918e47a277ed51f1dfa1c3ca90855f090e01d4037802b003654aca968eeaaa57121c037802b00361244244952aaa6b4dc47755385802e001c9c2553386be1abaa8ac3db2a2954c628b9192aa5f0f741ac8422aa5b124424b845f21b154ae22f8ee89ccf01d47338491092e3ef2733c07500de39a42448e66a6e3124424b90d8a61f1bfc1d98710a1230d8c9874f0daa463c32847c42726e1416603a807300de3b2482c82af211d416e039806f1d9a416c1579090aa5352241bb5527a4be0d2aa92c987140a0a0c48b552381ca03842e251cb8526472c0ad551f9dfa038407285c50e1e43aa77ec0e301c2547c1db83b5122e0ffc4c3806f1342258c1f38efcaa3f038407285c52a3e1c4437e89e52a4211ac50255218ace26f2a8fc07521c13bf61b186f5231e22d445b87db0fd20ddc1c382a5054e3bf2a8ec3e7231e546e20295198ffa22ea772c2a31dc9545e1f080b7061d4fb61f093ecaa2b167c0cf81d8aa271f6c1bc551185563adaa87c2f306bd543615482a520c5542e03a806f1dd60aa485f55098036541e0148274aa0b1c6ca3252918ea2203424892908ce719c4339862ea6f3079c9bc5503862a09e2398c7310519540636886d504ad53fe16b94fd86d653ee1ec83cea9f308dca7bc323051953d628592eda5da209aa79c805103553c6281847ea9df187ca2054eda076124481e54eb8d3e176c31754e981b2035c35154e7a3460a62a72c4bd0d26213440f522f85ba53940c78005002648baa72c7890ef61efc3ae82c1000e027aa71d18b017153862b88196a9bf023c0468ed907923a7a917c313245d537603481f30ed5536e08381c50171536622186d6a9af0c6c14954d586520bdc12682d6a9a707c40ad54d1820a021a1a1c0910cca08f41a1828d29a21eba1a1c3430f830b0c3e094d18fe61a4a1a1c3432903520434954cf8462173a9d9d3b329795336445886f0ccd532e4378846a7df0f5c9f754c9896e199aa63c073053600bc07654c59126214c2f754c387ae1c7a4f6c6eb0e0914e622689ed0a721aec35f85f529120de24f6c833106e215c3f189eca9831134a5fc5d50bdd51c635b86b928e152f62d285cea97707eca0a54b990a221a433354b787c202dc18554b58d06098c1a082f0a9670f9c20353278132025c99354b190b61ed415b54afa116426c33290a2a95b00f43bc54ab911245bc1bb535da6ba01faa54c28310e9529e37e8710a94b00bc14c54a38cb21c42a50c5a32531220e441949f906a14d2a4ec5ab09bd526e3438726a93321dc465549790ee224c9104f8d9f1a3e0e7c181af1e5152561bc94938fc6227438454918126007404b802f28c9523e3259116a91b024c04b830aa91717c4a44c8570fbd3e3e1ee8f8ea90f0d8c1bc547587be024c04a9474a90b04d40ee54838b321c7aa40c84d0ed551fe7c581af1e4151f690982e8a8f751ec48f863d124951ee322864b142d288e5118716a8f351e41308269123d51e6480826312d951de2ea85f0a8eb169411581daa8e7146429b546b813202542cd946aa8e314dca37c37928db1f8c41b546b8a461632a34c0db005a0592a33c60f0dad519613a830ca8a321bc334538789de4e1a9d7c30d248700740178274a2e74ebc3344f8f8126025c9214f459e9e3d121c4c6ef07113d3ea288f8f03623d3a801d173116d3d167a29002a8a71f8ca29438987121c243a3889ca8c700f403e923f10fd5186111841ca8bf024c04a85a5044a076aa2ec7450a6d516e43d88b6a8b314649e0d3c11111515e4a38534a8ab1c742115453913a1c127a2cf8503663d12a28c1ad035e3caaa27c32f049a0a6aa26c499056617ac58f544ba38e) (q (ReplayFast.packedGroup 6 0x3dbc1e48f0d0d4a42e27b7c0751c4e45fa77fc07500e642ac77f8321063643c41e490b69dff01c403a8ffb00e642ac07c803f003600a43a7926320fe09bc16c830105e63ddca0d90b68e9f079407c874e9b77006412080f901a601d40398071003606ac0d981ad1b7642ac7fd8f77205e079405c82d91dfe480c17b907f216e498c11b831b24f53bfe03880751ff601cc85590cb1dfe481c15492870e9643c43db83c9281242da7b4c4d90e3d3cee03a80730b3a37cc38f4dbb848203840d580270032125c6dd81a90366111c03a8f3b1aea45fa7aec59d09bd3cee22380191e76038401381a90b3a01d426a95870e3d3cee07080270352167424384db0a421c7a77fc075062a0c8418d90c5079242ca6ddc1ad01f201d4039807100ca36ec7a39017204a3f5481581e509b213548168e5d0122139c8119207062a4772223c019048201d4069807300e2006c38d871d088e173c7ae8f3b035606b47b784971ed23d1c80b902b0172135417e8305205a409472e901f201602442738fd51dfe0c6c8f04f6f80ea3ddc0e6902e9e77006412084470e3a173c2d6881501f200fc03a80711ed23cec03d87510f3e08540f281e31fa93cee1ef83e101c6034c79d4f69ab2a073441f4f5d8e3a111c2e785ad048206cc1ed8814907f160c89c48158ab2159447088e311ee145c376854f107e4f12223cf89088e090409a8075102a07547a388e8902b1c7438d8019102a245c77f934b1e15111e00c807500e607342238f691eba558c7b74f5d80e601d47b4871d0e36038c069934b122e0d7c15282ff1eb93e2612081351eff01c4037818a888f09040d981cd088e006401f81e501f2038c069928111d24a0c16c83df1e770d7c7708efe888f090403a80711efe3cea0e6c0d3003607342234f7f83660f6c4744f17a6064dfa786c323063642ea785c0e301a6550277fd55d00ea416415290649dd701d400d802904ea3772770c01b25e93ab607180d326960d7a00cc06f00ea01c474382411dd600640c38ead03ca04540ab91eb0f3a3c2c0808215035606cc72a806f00ea01c474381e5022a055c3be87d501a6006c05c82d91dfe3b8476b4eff80de01d40388e8703ca04540ab877723fe01cc764831b28113b86069801b01720b64039807500de3b2473382f71d763b84151831501fe0d2a062c1b30189399e069801b05f602e26a9c08f047a1cca062c0f301410066120806f00ea3bac00c8559030e01bc03a8ead00de01d46aa85a30e3e01c474381e51e1604540398ec9090e0194aaa8eff09c6354c06282372a123aea6a9c0d3003606ac223c3d9017103160268101042a1e743d08773105604fc2878447018a1cd240ac01b00524c1c137454b808a03cc802423f8d024e6a00cc06f00ea3bac243802b00360064387855f08be3c1a00cc06f00ea3c2c1208eeb00e23a1c0c38ead1e1a13ac2a2854b020204540398ec91aa6283c40a804d092a1c14448823f1192019450084490a1e20ac00c481588d2193c48b44698e0a205424f424188d2090403a806f1cce55ec7754e67848211a47334eab80ea01bc7558eaf09123ab2783c07500de3c1c77f8f0b092a3c3a783ce6b1e0e122478b4e678302399a76fc4891d99394e72b84891ca539c676f84891dc539b6038806f1d0a12247454e6b891e557a733c06f1cce39b272dc027003615640a644699cb6125c234807521be06047e14e698706221a730c2e10145396e03a824108d243640c08fbc88d3124412080752ab20904246849103023efa120d59103020902207c7fd080909061208e69081e01c423485491efd11a6120840f1cd213d4ac884870a4201cc0388e5b09263f2c7bf8fa503e611a479984d909aa3f2472e8faf01220194ac54e5d81c6034c9a5933106bd11a62438521007a03c42348faf1cba4d2c0398fa501c6034c032835f0d4a0b647e683230ef139760398fa500e23dfc0708065004e16ac2ce818703523e447308f8888d303c401e80731f4a019400d802905520c54234877925a23e7272dc06f1cd9090673484912b22123c20784f500de39c412080711cb607cc03281871cba04042878823286e213c735808b09aa390a734c40f00ea565c7348fc29efb14fc38f4e6980ea01bc734849b1f8a3e8c0388f7d03e613ac07e80651f82560a7d6c82b0a1d3e8e03980751f460c541918fad0d4a3f1a7e0c0750116024479784d51f81565e0c09590ab2b038401383db0351398607c8e60ab271f8c1be559180ea01bcab285411cca3ed42488fb6ab1f1bb43844e6182363982ac6c7052337466c1bc558b81f60aa418a884f23d21d2c002807aab131d2c03d55879c66561624b8e2aaadb08f413c54038636500a8fec31b23f955ae1529354aabb0cec1549058aaa722c49104469862a08dc1708779014611a43ad87a90519547e15195029da7514ca4345218056006c372845e881f55ac290806f081e0604778440f8a42554cab5956d01c6034c039806f0b961724aae81811d8a3534754871f2a3e0c6c19083151da63b9c76e82f5081e0d7aa8fc48900de3ba4a8f810100e23a040f284e900ca560e42792c4aabb1484ab5806f2ab956060cf836b079d511ea238608a8e7164ca39557f81f201cc0388ff9215241f40f29570aafb411c2489044aaef4134248904eaae31d3c93155539dfa148424395530a42) (ReplayFast.packedGroup 6 0x22f401f811500ca23043a7920720ce239638f84171d5a238e16c8f168e9f06cc3a748c181162302463c487091a124445e803f022a01d403980652aee40f44638f53011603c4a849035118308dc460926308c65032463c8c72a1240d2463c073207a00fc032823709aa39748299043012210bca069206918308dc152808b01e2498c3a5877523ae50fc0ab846501920a3229fc241003204f41428487118214fcaaa48c18032124c248848d027a121c87b870f0b4e15a2142c5a30ab2121c2468491117a061c14288c711825594827871f1e1654247ba81b32afd231e45e934b1183555486448bd8a4238b2142c5590922123401f8187022a121c039806501f6230403d88bd0e961d4420083b10f3e240c45f891302a6118c23382170e5e213c142903c918301cc1549555215122f60c3950901f600fc03d874b23ae1dd408a848700e6230429088bc9183124424690a9209e41f418a88c0917b045407d803f00f61d2c3ba874d0eb2475c248807500e622f4a7681e5250603140d68f6b0e3e073480c48bd81f6124418a9369118e22f41bf888726aa40d2463c491209641ec460c88d046e11ac14648bd81c603841ff481588164da4aa9413f912a488209ec019048201c4037801b005204f474081151dde13a445e81f30a92230476e813f008a012c728954f1d7104fe037813d090e09040388e81022a3bbc00c84e909123ba445e81f30a92230476e88150eee1dc47c4955500de01c4740811500e63b1407080d30a5e04fc0d58559046610541d28ee707062612460c06f00e23a040398ec5062a040c46348bd9f1204f403780191dde123c03980711de2172c77e8a0f117a261c1d283e32aa522f677e8a0f00de01c474080731d8a0e0caa948159f1204f403780191dde123c12080711d0204540398ec526d2102c77885cb1dfa554c5074447808a022c08a81e5018a03cc3ad875723d61cd4427828502a904f609e80fb00321244860813d01f203c400c849101a601d400d95591c3e3dccabe84d90e3e0c0c96e413d80321244039813d213a498ca849072827b1d2c3ba874d003212441208071027a3e247f98115088e20542e5840b21d5205612080190922121c2908759007e134c26a8f73014206aca619130888f090400c849100e23fcc08a8073213a1d343b8874b007e121c03290e7012210bca1f8d5320e642d4aaa852f0a7e04fc0d58e6709bd102e0f9854902ad04f600c848d0922436a00cc0750032205409e937121bd04f600c8075102a04f4871849b21bd04f603a8815003201cc84c801b0052437c07e813d0e96498c13a906e827b205400c824100e201d47f88115027a437c07e840b0b9643840f984eb117a173470d80d300361e0438f83bd07b60f6481280b9283206c47b8440b8032205403a824100e23fc486f80fd00e64264032840b21c207cc27588c1217e111c18a92072a8e1d2a460c8150032090403880751fe20454243813d21be03f420590e103e613ac45e8e1b01c2034c20a823307b63df4aaa48bd80e201d47f88073213201941d290d106420e0c460873a8817205403a813d00e23fc431d8073213216b477e8a0f117a102c1f18383074a261a205c075217e083486884151342102c470d229244122f600c8075102a01ccab19098902b061c09e477385c2027a09ec019048201d409e9045102a41043b980751b92397426c88e08ee701d401f8f5101e222f498b88bd00ea01c47ed8115007e121c3b9813f0a5e5554470d04d092e414245ec0751ea203c40388fdb022a01cc81d80e301a63d1c470904903e20c841c19369250e1df415287f120660fbc200835f05b20bcc45e903e91c3038c069807508260f2481f9257117b01cc03a903b047a0c6c078933705812056120807500e204f47ed811500e640ec00c9207062a1d2c3db877526d2412440a88bd1ea23d1c1e4940b207d22f61208019027a01d440a81ab00e640ec90387530faa0c5415480fb01a6006c95180b8902b01d40388fdb022a01cc81d92070e9a1dc401f813f0a5e414403a84870056006c24b845f2aed1dbe1ed81d8827b090400c807500e601c407c8dbb027a1dbc06581e51fce3fec7f592071f5a1d523b7c019048203e401f807500e61dbc85590cb05524a0a3b7c019048203e401f848700ea01cc0388497042a1e749068773102a481c7f3876f214d205603a8071218e3fac3b7d555022a14bc09f444780ea01cca859098827b04f47c4427f8b4a1c7a09ec13d048204d407180d3088e104c13f4447890e090400c8dbb102a125c223813d11c6238408a88bd08021dba471c07500e637cc88f48e180ea01c46d6911e917b03e401f807503ca48d410983830f3a43bc3b9813f0a5e555240ac13d1b760064120807500e601c486f90ab1ff604543b78401082639cc91a476f826a038c069827fa7da0d7a09ec33b1b76111c00c824100ea01cc03880651dfe09fc8558ffb205e50640f2811501f200fc3c28781241a1dcc8f59263027a4da444b83630edd09fe45e8019048203e401f8065092e126c47485590aca205447088e311ee07a427585170dda0854382879d0f32224c448920d23d6213c417883900f614d42a98593112e239413f8f3a9dff22f400c824101f20384032802703523bfc24d8f3b1e1a23a440a81e909d6473a786c0e1004e06a403a83210636)))) (q (q (ReplayFast.packedGroup 6 0x492a72ec5230b11395e36b84371ca7177c01c4e4f8dd246b43924e4d885212ea724c3ff07ae0f4a6ddc61729e1354e1269164930b07ac48dd1cd23b1244e02784950bd6114a487c4fd0b06170a481c5e1099619d2472c8e51206291c1328a54920709841318a6691cb28b451f8269145d238e2d29124918f0b3c18348c18d961b1436891a3117b0ca414d424185ee084e02e80b883a31bac2e994c50e0907361b19118827b181ca7b401980e201bc109813d003207340e881871ced07462488071030e3f720e6c1cd0426006424381d1091a231c38f85a7090e555445e41d18482084c038806f03a239140d9820d039a230409a88e908cb16ac0ef41d180de084c0388d3f039a00647b488bc839b084c00c81cd088a123473641cd827a23040c3807100de084c00c824108ca39dc7428e8b00de084c03880731cf604f400c824109d20404a848e79009608dc4718e7f062a239472281cd03a239d41f081ad11d1239612081b305c255bc47448e38e3a1c6c038806f1cba3ab472283e1036623a2232c1870e3a1c6c0388073007e12447f495091fc20a947ee80f924c61d2c3a6875908ca3fb472e8ead1e7a0b649bd4465a3ae01c40398fe9046e0c5414684650ee63cf40e68fd7011a045ca1f477383661dca463c0710a4236aa461c2a9062a477a0e8c8c301a601c403780650036073405c8e7509aa074408b8e891cee10bc0f191d4918701c4037808f011a39f41e18e749183121c00c82131cc622f60388e6d091a12447fc453f8b4e150a233c5930a3214d2223c725220e1c22142c2372a3d084e120813d090e01bc0c3828504261484223809b08ce168c2ce953d0b5654b4474446788ce4a3c223c285042601cc03784471c9a121c26c85210a7e1c7a223c2132636111a2e4c7432441111e223813d030e0a1400c806f01ca03844f285490b91111e00c89e50a920064120813d050a084c2338447091e232408081e509d20194ac18efd141e0c84aa94771842a3eb43d045c98b8a3ac2223c18700e601bc03285c91d9a3abc022808b022a07940798447018917262438521030e01bc7578e5709b2172472e8ee28b93121c26c81e500de3c44277809100e63b34290811500ca03fc18a85c90e760e0c77c8215035a1c7c1de8e9e88cf084c26988bd0ee1111e3ad875923d6119c0ab80cd08c6111a45ec4870426148409e934b01c6034c38f83d906bd1de617a835e8ee3084c24387711cc623223b8c21309aa134c142813d030e0064120813501c201bc01387711d5e3a9c72484e902061de40f981eb1d623a442c1959503be06a23bcc04500de01cc752831500ca1de417095091d451dc610984d5050a04f40c38241022a0064070807300de019401381e50ee2395c7268e4f09d2040418a84170b92152410a8e59035654b440ac58303511dc60f282410e9f0114079934c8a7f1c6c069801b07b2538a20bc1e501fe47a217cc6e30ad1084e142801900de084c17c808b011a394c0e68e9f09123a6a17cc21300320a1429f806f082e39c418a813d030e3aac07f81e50482045403284670e9e3c0c17c8427009a354a17cc06f00ca3c0c76c8427009a1ccc11b8ebd05f23b82109c019050a14fc03784171ce20c5409e81871d5603fc0f28241022a01943a78f03084e01343b888150b92119c1098d530e6606ac0d98ed9046e394c7338ebc902b01bc047808d11863b6474f83c9083d1dc629f831501fe01bc2018ef929be01bc781804d084e079429f811500ca119c3ac8d530e663b6411b8ebd018a493c72944678eee119c3b2474f80320a1429f806f082e39c418a813d030e3aac07f81e504820454032848909d21dc42018ef50e9e08540d68e9b07923b5404795828ee30c5407f81e500de019410b879d0b9247ac047808d26d23b5474d83c91de91d3e0f2811500de01942e4808f011a3b541e48e9a8b931e743cc91eb109e119e2338156882f0a1409e8187003209047558f070e1e1724037871b0e3a105c7858ead11c6394a2e4c01900de0a14120813d1e0e1a943a784f70a7e061c75581e5022a17247818d5102021c7c3b885a311911dc619180e301c201bc032873b06fe0e0c77a873988260ffa2e4c01900de0a14120813d1e0e1a943a784f70a7e181c3878e6b0676045424484271ab21c7c3b885c90a92102c8a784768b930064244828500de3c542e48739123611342d3890e8ee301bc04580911cae135c78847398482006414280650e72283a3a7cf1909123c2239cc115084e013491088990f660af411b8739229a205229fc07300de3b7c7634285803212442468241007e04f40c38487117a0a1429f88c701f21d3c3b888c100f63974a84905a9183124424680732152045407280e10e961dd43ff840b111a42bc231846709aa16fc856856b09751dc607c8487091a124445e80650ee2542447288c11cba4322472d2631cba419a460c0650ee2121c2468491117a00fc08a874b0eea223423184d51cba433c8338091287d1dc60f280f9022a481c15483150e9648343ba91d7111a11ac233938e8e9f542407c8493092200fc08a807300ca1dc43a790b1118242123b8c0f90922039407080731ed63d84931874b0eea102c2e28f788e9f1c3c07c8487091a124445e803f022a06cc3a788e500f61d343b8955091cb239482d474f8e1e03e4243848d0922) (q (ReplayFast.packedGroup 6 0x2bbc60b8c2517aa14642eb86f10d1252a2827c4d1086a0bdc2714fe9a69e43127d5c2cb1016134401182751f553eee1f390a49f5712dc40590b109a200ac01a8023029a1da41ec82cb1f760c3c26b8099058e02bc0768fab1fcf0f642e7871f297642ca7d5c3d9061e02bc16582c7057e3eaca5d94ff077242dc3708fe7209e3fa433f905aa09f32946908c631a1a0f9c2d790d49f570b2c16382bf21de082c1fe829907723f6c3708fe70dc2413c7e38b45157204e47d58fa105463e5a88fc51915653f6e82482bf1fb543be16582c7057e0814a7f83b9216e1b847f386e121de43647e38fb19572318409c83e71f6143be55e8d2d169204e41328f969f774bf426b8275061d1da640584d1086a110c22090b1057e12dc0c683cb0ed20bdc7fb90ef21e21b8415f84e30e321b5c7dd911f22533f1c679511f9f761b8415f8fc720b7347455c8d2f0a3204e482d8d08a173192c95a4fbb806a008c0a68cf70dce42e435392a528020ee487b81391a5a34d45a4864b1f7543de5648ac31486192c85f50b98c76348485c8d34a1e312dc85b50ef89a2110c22086e30dae1bf4952870b0d4d438e6458fc7190d432e7e38ca08ed3202c16583d90ed2432c187507b8a2e41ea86ccfe9219f19fc65050cb89a2432601182748ed3202c2688035035207dc0ff80d507920f2c011814d21620f6426b8768a18f431c9d88ab8a18f1e348bc93931a391da635586af0e3e4a9437186c30ed218641d790c58772062a85fcab5159242e69c991770e0942de8248fdaa1630f641638359215e13440158035004642c485b90b9061d42ee30a92a4a1730b2c13a50b786b242bc04c80af09ae03b48a883f521671b24a7d50b1879206a40fb841ea15f13fc355480ba14e202a856c331276542ae9738408a05f40bc44950a9942a19b2853c59d033e44a42c448b191621c2283ec44d22bd419632c86ae9017202c8324aad89c61114556507b8272416a833c4ad08bd41962ce85890d8e4ee282dc6ed278d416603184e2a0a7116c271505191261754442504f99ee2af469a901918c54106ab39100a0330d8c09c919b22013fae43788b90e4d3f769da91009017202c7ee4aad8a7a14d409c851715593f0635e83789b030b2c0d383d90b3a4102405c59d07b21c7c16581a71f82131426480990b9e202c47ac0d3015e3faa405c20d07921b840c682bf013212dc7eb806500de01c403980751cb6406447a902b027236646c78d811b0e364c69e8d9703ea0c8427a854901fa1234405504d90f621b2825c22f0b9d412636d86df1811410e0fb80ec9f83167426284c9057e026425b83d9034e0b2c38f8fc120833f5c01c80af0b9e138c08790409f831b8c4b4897512f63f042ea86e91d1619b2820c063061d3fa63708fc711124eec6798ab922de1af409c83789fbb167415f84b707b21c7c36c8fdd1fcf33cc7e38cf69fbb0b2c1e481a707b23f742ce84c50992026416c84e31fce3f5c7f48038a07f01a48f64fe7831a006c032806f00e6258c4748a23200a04e47f3503b8032256281ad39d13d940ce3749116a05f20bc43585350d7619b2816c1392045237e00c88dea05704e429e917b037523d64778fc711e9408e29e901fa8da0df24d9c019136540664ad89dd13ae1b847e35017810e062a805c3330d514016091814c9ff707dc1194ff98d5e3fc63558fed8cae4a927f5c03909c63fa6031835b061d3f9e6cc8d971b1e361c69e84eb01ee07d419094ac9fbb131404d80af013206345118fd69fb730747e38c209faf0b1c0d280ec94472804504896311d2274433f8a229fab300c6038fcd8dba3f1e33f8fc69f9714dc7e4c6bf06f13f1e2ea93ba94471b7c09c8a229f8b0ccc3554fc397d619fc5f34fc192d219fc4ba4fbf81fa53d27dec4f329c93ebe18b922e9f5b03cc9404fa583da4a9a4c2c0f91309074631e81d08ee703fc3b94fa381fa4a427c8c103069d3e260359432871b03f41c64f7d83e64e027bcc4f726d53dde190923c9eeb140c99c473d81fa1cf2733c0931ccd39860238e609edf07bca704f6b8cfe53027b4c4f728753d8607b80a09ea70caca164f51808a4dea7a3c51d27d13cf61ed93e29e7703dc9a44f19863a0b02457c101115d22b607f88ac915713bc45548a7863e229a450c06d1141227e01e889e9dfb167c77e4e5d8b36397274dc24f1d35398e0318e629c9b139c726490f8406243a78bc203102909060848240818b01140624f158b564f92788c67f28453c361f3918e9e17082496d489780d2225a447c10d111d21fe078887e9183184c4604f0980a25342783c20326d93b36783808b011e25045018ecd14153c1e4a0826914053c0e30387309dff1aec2bb4efd833e162a77cc19f1deb162436a83d29dc7141419980ec9dc314048144edf84d20bba76cc22b297939760cf8e5c9dab091414c4ecd85de26a49cf4ec786d60e9a47dc26511f53af637687049d5f1bcc3924ead8c82098c34193d09d570ca414f4ea78066007c13a480b9016000c008936e9d4b0a7c19b927c9d47041c96e4e9b871e0a72748c24505393a2e9ce87089d0b4e141474e818da618d273fc0fb0e6139ee36a83aa9cf3471c03e4e7785b64b22398d3850e6139ce28292f89ce308f4a6b4e6d80be0532735c3d305e6456a54ccbf7196e04e454c4e6780de041489d4e6385e6) (ReplayFast.packedGroup 6 0x47b61ec91ed0799431e1ec8535218e48d61e991ed8d924ee2863c3d925fa14d45119303031a47740d48373079a0f8c8638cf719d233cc67c8ce10cfe16bc90250c7806614d425b86df246a47b498b9307067609d4186809b225619fc86353179932323c65085af0de64c5a91ac6df184230746118c15181619fc3749234a62f19fc3a453079d4e0c1a981c3d906b20c1c18590af09ae4c1c26886c9006a455c97cc3cd040206a297ac64b25cd288e04c8535098a16741ec8ef5034a4a44968818d25ea4be404d8a22a5f3006c0149464a5eb026429a84c50b3a0f6477a81a5034e132494992a7060e092490f83cca5cf175433f92dda28e17c296dc3632a714b461ec85cf27721b2436183cd243e01c403980e307fe4b260c383aaa43f4a4c90f9282a56b19fca4b4fc39f86525c5f652a7a52600e405a830aa523167426283d9013245441ac93ff0d8e1b24183830b0b120f3405a81a507e6541c076528f8baa19fca665283a5264ff407652818c9e190c5a6527d8f221c2292bc6bd0cd9493e04c84350a8200e40ce81dca47b1bcc91ac5af0e9148be0578110a45303a41ff51ed9a6a343469086ed272e3d1a8eec01f004606a407484d0a39b0f7497e519b8db61b74614517b8b4e4f4a89dc0191399264600c89909fbb0f9c7ee51318032272a871c1a70596169c7eb8039015e416e22e84e29fab16ac82d480b826a0de2072c0b707c216ac9f681db026a06341bc86bf0aed00ae01580e48cdf0cec2064535901619bc7ea85ab057e12dc859853521b2438c89d86e922f6466c643913119e546b69238708a3371b8415f8fc6a2f71ba405b83e1096e45de2d590a58a32429289dc3e10b564bf437084b722763f1c67f513b896e435489d91658cfe4e5289dc3e10b564bf482d8d2ea1c716ac82d86e1057e12dc7e38d1ca1b342cc9d14535901619bc85985ab07c24bf47ea82bf096e436429a8d0327461ba437085ab21c633dc898c5cf041a44a635386ab0c760cec9238704a1ef192c5974535a16602dc1f085ab096e146487b8ff709863c543538445095a14d422f882d00c245e40ee911f831a4e4a87bc51907c216ac05b84b721ee1ba485250f787c216ac878d2fd1a6943be09a93eca1b316ac82d8d20a1ab146405b83e10b5612dc4368871106221249c9818d03ba04d429d84451e29432e37a83e70e4d42fe3778704a16f086407650b389fe134421a8f14a15308840ed50a58e12224c41788430a6e4e4c09a818d03b9039607284d09fab16ac15f84b71faa1b7c8528fc720b63072852c5ab1842416e11285ce9dff168c82546b3906a2162358ceff0d621acc33694cb0aed3bfe45193bb22f23bfa827c63b244140be1d4901f83fe04a40d44fdb8e123eee44987db105e3f2a7d8d46d0a6d3eaea9c92209f331f74a434f8590ee2224449916f2ad21c12754c8a322f215cc2d78d0c9b3304e41be4ca9928e14ea556c70f1d511fd61fe83a88e1b1bf4317470b8fb20dda337c80b057e12dc858870d098613fc3fa87190b461aac353833b0c761c2c85b86e1155a43647e38cf30dc23f1c68e8ab91a5e146409c9221112622743ed884310d61ff41bc8573080a1af4391866e955b33dc69a8abd1a5a2d24910813904ca1e4631b88928e1718ec19d80e909fe0b2c1639159057e12dc32a86590bca513c3c88ca921660afc3708fc70e161c3c5568ec71a1234746958c610b5e3eea654cca50e161c3c5568ec71a42343463185af2a392ab61e283ff0dae0eac096852c8f233f5436f8c210f223e1460e47f589fe130c07490b107b20afc25b92fd0d560cec17b84e3088a1fd42e7871f0d4e083436c86c90c7612b40bd845f003e06a4a7d83e31f3232a420487f70ff220bc44a8aad1f8e36649108cfe9b3314f429a8139223d2ab655692211a0532a636c8ca921c636645478a890dd21c1433f902e9b331b6409c8fc71b32326c2d78c90995332a46454f999faa3e0c3c887691f0b19fc2ea90a91ed51da660b8c290ed230327c1cc19185e1da460847f58d560f6497e82bf096e1fd47c186e11f8e416c6794f8385ee138c2228cf7157a34b46908b4902721464132901f0a753d3e56486e921ed32a65468ca9162e04e413290228feb0f6497e8fda8f233f1c5fb478da17e4ec43c8878d112a45e49c992211a511da62d795528e1b202c85882bf013212dc268802b006a008c2208443029a1da47d5833b05ee0bcc9498ff7209e1c643868f4f0dc23e641f183c507fa1b5c1dc86e70fea43647e38cf31572318409c8f831f091fd665284050ff21fd444a91050e4e1a1c353863b0e0a34d27ccc4d1006a008c0a682cb058e0afc25b94ff1f320ee437090d91f8e3ec46794f9985960b1ca7f8f989e9f0afc878470d89a2110c179802b01320d6c17b833b006a008c0a68441058e429438686e109a200d4011814d05960b1c15f84b729fe3e6489486e1057e12dc7a7820d21663f1c55c8c6102723e16a4393f108193d3e37090b31f8e2ae4630813907ce3d3c7c250b38dc2432a7cccca519ee2af46968b4918c604e413283e71f314296268844108860d6c01a8023029a00ac1639159057e026425b8fd518424294386c3c5269e1b5c37e92a50d4e196438680872976062a852c2cb058e0afca7d94ff06c21b3c14c90a50d4e18d495250a58dbe18ec32a8fc70dbe))) (q (ReplayFast.packedGroup 6 0x4e42cb86df0b3a4144340888922de20c47e5505196ea41447cc820d0b9e2eea0ddc1390b2e1b7c25b81bb0cfe3f1c9478889057e1a1c8b7885527de47748258b8d230e2b345be864d1ed5477636f85970cfe222c4378889106221548b7928f0d0e0dac09c937b143a461c1be837904ca1afc567844d0a75287633f91dd269a506c5cd41bb8272165c36f859d098a026499890510d02222438b916f0f2e4e541eb88f707e24bf40c681a5143a06ec8b69398a72b2c4c130837ca6630dac25b933126f71b7c2cb86810e2e1e5c444916f02720df41bc86bd27760afc16f82db276244ac0c683e307a94cc65e38565177546d69a68b7697b31c4c0de84098272165c7ed41bd8b2e1b7c2ce84c5013206f45b38c270d06222443b8831116a10245ec91b5185e1b8ca618beb21961a1c8c38bfb089a457c60851b58b2e1b7c444889522022f62204cc270d06165c36f87170ffa222442a8895081230bc37f8af31d5a4e14615440992ea165c2ce840912b22fec32b86af067646d45f588f7034a45b28dacc210b9e27b6106840c92b31b7c3249496881327b461541bd896e4dec0de8959081125ee19983cc92b319fc2cb86df0b3a131404c84b712b23f1c9478889057e1a1c42a883126624d349ca83d725fa3bd44bd8bfd034a3dac8b691b4a72b165c5ee844d22be2f82998d40b0dc6530c99849598b2e19fc36f859d098a026425b8fc7251e222415f8687112a2154474934d27ca2f744ac83d71dea06948b686aa91d327b48808bd6881312dc0de85970dbe1674262809912d22d945ea8be70d021bd41eb94c325fa1b1c3648c290b12069443b888b22da22d443784090d0e19ac9f9872688131b7c47486a8837b500433f85970dbe16747e3928f11121c5c15f868710aa1ff43cb939f272a173c35386ab041a18ec19d92e71ed610249e383e305be06f40c685890daa0f529cac6df0b2e19fc3439395269a508c32a86a906764fa489554238dbe165c33f888910aa2ff4a0dc7eb1ed5502e3448c2ca813413c35354018b2e1b7c5b28bd507ce1a048d3888910ee309444a88b521961a1c8808c2927fb195435353e987ce2f4a5f4c67f0dbe3f1c9478889057e1a1c42a93ef0d122fa49a68bdd27cb19247b553e3a7de0fc4a618d530d864f161d88ec6a6f712dc9bd93b50cfe165c36f928f11121a1c42a93c50fd64d3436f92e71ed64f1c1318ae4a78f2da48c38b5aa78b1a1c3448c2d230e2fe47b5864d15e14ed62cb86df251e1a1c3f5867f0dbe525a9cfc6df0b2e4e5e33f938f8d0e4e3a9cac689183d4e3e3f59496a6f7165c36f84b716ca1a04445886f1fce3094380937b18524e1632a9381876a1c429bdcb650d021b7c2cb9498a6db1a1ca5c521fa43e199a9b5c6e920554d5634386aaa69f0cec356534d8cae1a9a9a4c26925a30d8c1bb4ef98b3e0f6c77c52a788825362948d5930e2d47767f38bc8a14f222c4378fe6a0a32e1c5e3904d87ae4bf2825c26906f923d607580d911e93f9e2eb86890ccd3f5ea4d86a69b030f6c0cf858914471b1c38f496f92de1c5a4cac59f033e530c363858891ef0f5c1b583f1079d23d61af90ae91d318eca4b476982723f6a389c4c50992288c2c890c707b24bf438a80990e263bd40d2819f25224b4447483d90132274467b8cf90dd24a9c94983710ed233ca474c5910e2a165c1ec92fd01324b444748abd157e4a9c94986e906e22ae43b4c307079a175412c8769236a445a389c8f70132288c2c883d9218e132416588f5098a1c4c7eb8d81209626527ebc3d925fa278467c8fd71fcd265647b8099144616441ec90c709920b2c47a84c50e2636048ee91110b9e1b243618589041a0f247eb8071132a158c0c383a91fba3e0e00c89809b030b1c15f84c5013212dc4e88c0119ee1ba40768fd71f0616241fe851518960d8c67985d5209a459247bc0991446164426484c50b2e41441ec90c7059623d485392fd157e23dc6c08fe6a0a3288c2cb80990b220f6486384c9059623d426290a70e26414488885891fae158c46f5051858e29944748abd01da3f5c3748f830b120ff428a8a7506c62ae48288708a67319fc38b532f90b2216c3f18835265e0dea4f6c63d13d93f6ea388fdaa66f1a2469953318d122fa27ccc3e71f314cbe35f853aa637445491053078dbe526295ac259060d4a0e344928e9da71bac3228ed2a43f4a7443951dd8b324ee2863c52b034e1622855c26527a13f267e4853a8e1b1954386502b8dc24e6a4a3c9470a793f0e1b594009f0716247a7c6d529f5288e1ec859d0a6a3be436c4769813213fc19c92828db314d4511930307b21b6426b830b061a0d4c75387690f1a03a410084d122ba43223c6c1a9265d1da61e683d106e2477413a46d98a6a288c981802b07b2026425b92fd218e173c9dc820d260e1b643649157079a06348ee81a907c6487c01a84ff0ac6061c35586a708be0cec31d84e301361da43c68ce5081242ac3fb867f0f1e06f45504ce5990e4ad4646478d99de33942d78e208ed31da43c68f4f081242ac3fb867f0f1e210c9d8939315653d3e7a79393109621243cb88a5276219fc5444f4f99362a1463a844d20551e367a7878d027251c23b4cf831f8610243b487f7262f19fc43b530783ee07ec1e852358d0e4a3a8f6c36b07fa0f32863d0c707b214d48f682012469) (q (ReplayFast.packedGroup 6 0x4eec33382bf0d0e0f34356897b87c6466249bc1bb0b3a131438989d10aca173c04c84b71d16256c49b89d704d242a44ee897b191542a604c84b70d0217549cc885110ae21a444c86670d0e1a9c355863b244227848548c8c93af173c4eb897b190d24de2e7893712f62dfa4adc5cf12b625ec5ef4e8b841a3a2c9b68ba719fa340c34182690dd21c24449889d0fb61ff41bb840d0d7a0cec88b93c78c761aba9b6c20d26da1a047d58cff04d217549cc885110b621a49cfc7fd0cce1a1c33786aa9f571a0437487091126227443587fd081a0cec35586af0d0e18ec333866b0d7a0b6c7d5536d97462ea433f85d50dd21c24449939f10a618ec2f8826515a13a2e5ae8c071806302434085d5273e18ec910889310a64e641318ae693a306ec2ce8713096e3a2c4e84ff983660df2745cc011d163fe2878cba325062e92745c71519ee33cc5d082691d1617549cc936d0d4d3a2e2ea863b0caa17c47458cf49ff333dc3708ff90d02222c42b93e319e53fe65d1928f0d0e1a249fe8ba493a312dc389859d0376131404c90f12842502438a8cf719e633e464289d1174209a42ea86e929861b1c3648589034a45b47fc93c7222d3fe61eb86af1ff21aac32b83cd07e61a8aa04cba10dc2502467e8d030d0643dca4b54098dc216742628099096e08fc67f89e1191a09a47e3928f07ae4b9c15f868728123bd211fc6e1047d50860dd8c00a1e343c46005255a4aa445aa05c687269d4f1e67986491969495667992498c962ca2878d0f10e2a33dc6798cf9174209a42ea86e90e12445c449889d0c761f6c43587fd06fa199c0da86870cde1ab2878d0f1249233f4681868326d54926878868126d633e2878cba3174e2ea4534c67f26d5291e92486ae932b495435748d386d61c041d541c18a2e3ec4a4341bb8376167426284c90e26070446985cf1b02291c4ca90f1278e09a45348ac9209a2a32534c683013212dc2ea939910a2216c43487cd0cce1a1c35386ab06760bc404d84e3095a117c00d90a9151e19547f38a8a948f12dca058a470aca2b22523c5cf148e15941068a5904d24e6442d87fd246e2912523c5d50cfe29b45238a6910da2154472939894d33f9c3338a690d0e4ff2a0dc6df28ad502e2b28ac4a81318ec0d2916d0d514f1e52c904d149543c6536904d14b926566c08a89209a2b12469c1c1037616744698abd07b643c2469c1c1037616742628713096e234c4ca83db033e3be497e8589057e1b548b283cf10da0cc48b782d7005206f4a0a83fd184631949a48bc0932b167425b8a6514a609a44ca8abf243e4b6c4778a74a5b7175436f83630dea4b443ef87d910ae1cfc2988f10a43f175433f863b0caa17c455d8e8b90a221a47f3499584d219fc36f921e91df1bfc9c048d395720f6c97e8d2e838306ec2ce87130382234c6c08a5715861ba41348683260e1c2444988530fb60df41bb853313b5235e96d910091a707040dd859d098a1c4c04c88d71d16173c6c088ef0baa19fc04c84b711a609a49cc885110d2199c34389950d4d234e4698a4b043e45b44ca86ae91df173c54488ef12f53a2e46b81c1037616743898d810b3a4f1c745492d925a4fba9e3c59d278e294c53a94018dd209a49f9c36327d354e438453e384d24e629e3d3e3150d4e766a993c4a43f222c42b93989d17360455c48d7838206ec2ce8713096e235c2e7820d1b0225a433f85d5243e26562ea867f0c7648844498853132925a652a86e90e1222743fe9237147d235e2ce84c5013212dc46b896907b6067c77c8589057e1b548b283cf10da21cc1f1833122de1ff416b8407005208340de81d901da04d41fe837d06f209a41b18b7292d319fc9838a530dd2258e13489558e12224c42987db1e2214cc1be48d78b3a2ae40cf8ef90b121b541ed83cf06620b5c01481bd01da52ec1fe81d9026a4104630423f8dd208fa0e0c1bb0b3a07046c08a6a838306ec2ce84c50e2602640e08e8b0b9e235c1ed93d712a9235e4b48099096e235c52e89632153087c8b64e8b8b3a360453249638baa19fc4b186af0c76265647285f092d3299c4ca8be692ab0f6c0cf8ef9132a0f3c4aa90ac925b0afc7459164838306ec2ce84c50e2612dc0e0892d12d2173c1068d811fba296a4b4ca6517a63be415f9165273a4402496cd8114cd07062ce89690cfe175449681c10b9e258c9cc8263273e18ec910889310d6459415f90a8a73f083490fc6a70d5e1a1c19d921ea733175433f8f110be2111431d84e30d4e1abc04d86870676199c4d482f092c7175433f885110ae21a444c86670d0e50220e0c1c107b629920e0c36b0b3a29944b181c0a1533be4517492d86d624b452383db033e3be41e7833107fa50848b58b6292d30dac2ce8a6712d20f6c0e0c19f1df20f3c19883fd284206f605690a883771c4c0de81bb03814e56134868326f704e41be859726631b7c8a241c18b3a4cc42e7820d26f64e5456e826903814e5613281c0a6f72f145a7826103814cc609c859720a31b7c6968bbf04d21a0c9484bd99aa63b1a4bdc3d72986533c4bd41c18272165c1be90230fc211143ca84e3013607024bdc6c9043e45b407686ab07e625ea0ddc713037a04e42cb86df096e2f640dd90510cfe4a3c444888b0d0e45bc42a883110de412c8eec1390b2e28748c3948716d6113429e50518376) (ReplayFast.packedGroup 6 0x2dc1ec802b01323f2c29a833b061a3a9c031803906e245741e6818d07c634846529393081e212a390c72112b206ec7518fc321ab2c3c92b4fc38dc6462c7e150ad8b262ac27e1c4b715721b8c8ac90ad0d4e291c27f86a309a21bf401b844108863f0c14c8634a15b239490f4ea38e42327e37193b917d316442d586d8961f3b645f44a858b46530a4e8c5a327711c860dd872112b2274458785a30b9e281c07580d909fe42bc3538ea30b262a1464f8ab6950b18ec19d820d244222743fe840d193e2fa45424ea38c761b7c7518c9f14b250ec5624ea38c760cec10686df244222743fe840d193e2fa4525943b15112c3e4e8872112b206ec2d185cf041a281c07580d909fe42bc353833b0c762c3c2c98c1b14c64884115889d253a2f8a587cb0f14da327e115835e961f24dc9834a07805602642688ff70046041c75194e329b602e436483d3215a0f3a4e8c72112b206ec25b89d10b46173c1068b0f0d0e13fc7fb80b70db21c542c98ab3156e1754374866710da22545038a3a961f06ec9d186ab0d4e0cec31d892d0e2a164c5878d25193e2d0c2ea8265081a17c4828c8550ff12c3e9108893113a214c3fe840d19362c3c7e6c5d504ca17c2496c3d90a6a1b6405b8f15061a10d44964b1180c6117a4e8c72112b206ec4e887150b26305c60d8a63016e3fdc89984ff088a1a9c31d931b297d27461ec81bb0a6a1b6478a80b7086a42cc18686a7125b018c83348e98d121bc439247218dbe06ec25b8b1113a223a44968d2f0cfe175469185930a323f342b99393031a23dc94788a318ca1c841b1873e9f9b19fc88d492d8dbe12dc37490510cfe175486a85930a3224b4a1d8fcd2232192c15f836327de2bfa496c6df0baa24b45b990f386c622149de50d58dd212dc5d98269125a4fcc62c50518dbe34742c9851917761a0445191790ae63f062d78d0891d3308c5fc893707ae10048ac84b711d23072534c263222d27465888959037612dc82889d10a32164c36f8a691a5e19fc2ea928f1f9a228c15f91790ae64e4c55f8721031a0f6c9fe911894d3164c534823f847e2eea4e8c4b713a21c546918bb31a3a1ba413485d51f81274636f90d5177234bc55b826907b6274286aca691a3941465fc8c151846146449b86df0dd2299460e83db0baa4eec4519119057e45e41b0911e962325640dd8b1106b23f2c2c990d915613f2e36c8535296d2c464ac86df037612dc5888abf194e34bc691867f0b26146429a928f114652dc8bc833b281215ca4e8c67f193e4b9c451863b10d22742588c3d9037612dc3748b110e2a164c5588d1d0baa3f2c15f916510da2254382904b8c962cfa7e5c0b7061a09647e0d48f167d2c4637483d90dbe06ec25b86d90a6a02dca5b830d067609647e0867f0baa3f2c28c90d50cce412ca478b10a097228c89591790e4615ca7e5d2f5167d3f0637491771a392fe62c98c14943b45bc8794959943a25640dd8bf91f8204e42cb81ab17d241427e0c1ab17d230825fcc959037628745fc8fc10272165c92b90509f83165c09c86df08122f2c69c8d290d0651625fcc5970dbe12dc60c8c2716ce146434188a322f2486c2b94a1d8b2e06ac36c495997f2165c0d581bb0db228745f489591f821a047e3c5970dbe2224418916f02723f2a7e0c5970dbe12dc5dd928f0d0e12dc2cb86df1f8e0afc9f7867f114621a4444883110aa45bc8ee4959835625645f4c3d70132168c9da94c30b9e03ac07490af0d9210548b883cd035200cc16b49598272165c36f84b712b21a04444916f290e412c5f4868727b60afc9f78c6097d31faca1049598272165c36f8bbb0cfe3f1c947895911120afc343868922de4fbca4391b516d52876a16859703561b645fc81390dbe06ec25b8fc10b46173c5f494570cfe4a3c44488a30d0e215443493e31439515e36f8bc71a4a1a04a2c4be98b4623d497e84d117d23fda7e0c1390b2e1b7c25b8fc10cfe4a3c44488a30d0e1a248b7885510d2412c8ac84b7143a23d426884430e1a2ef27e0c6df22b212dc69788f509a2110c5dd86811112228c8b788691fce515c3438fc10ccd515e3868d2aa4af1b8c47a9256a87709a49735433820e02e2a16c40917f1508e1b583d323da06a2a10c6df17761a04a4b54098e4644aa9dac4d10046168c7fb94cf0171495e2d184d11fee1c7c5f485ce97f3165c0d593b50db224dc92b86df096e222494788550d0e2fe4353536d8d861b143174bf98d0e1a2431d8f6b17f219549a68bfc97f330b48c38bf897d3008c75148e98baa1b7c7e3928f17d2222445182bf0d0e21548bc93e50dd223a49a6936d17e6447e88f83d291d31b7c444889511d14ff61b083d2a76b12dc9da9256a6db1b7c1b086cf0da621ec31785190cae2fca3c6c1a90f19495e2cb81ab0dbe06ec25b86d9126e228c8bc8597182e14642b985af18191e363c683d0a42f152479a5199a8de14f2854c1390b2e4cbc7884ff986d64fbc1f886ff0766354c1d34fb18a2e3ec2745c85d11212d962e986eb242d2a8e1b186f90e7d24de33f868116c91c4e2e7820d1f5506ee49b81bb0b3a1c4c25b8d81149e2a945308aa10d0209a42ea939910a2215c43488991fce199c55186870d4e18ec32a9221154d27763ed886b24ae0de24ebc7fd0f9a1f8c2068ff905e1274637087170ffa1f8c1bb86bd06c2))))) (q (q (q (ReplayFast.packedGroup 6 0x292c91b8b4a949709a40da81b706fa1f7c3e494b516951b660728443089223d45258559178209a433f86e10b36148c444916f10aa1b62525c0e5089225a62ac8d2e91eb156461144498886039472e8aa50e2a23d42ae8be908922a245258a7f0baa09a432490328893110c55288f50e2a03945f4855d096e11242cd8e5d1572173c106896897d3039464f8c8317d1327e55280e5088623d42ae8715096e112464f4c8388862a9447a80e5096e1c542ae84498ab23b342248269119624f62cd8523190511262ea859b0a4624f45ca86492442224c42987db10d617c42f791650cce097c135844508920c7c2a182c1026a1eec1bc83670e69327e0728443154a23d42ac8bbb193e32e61308b44993f327c35a86bd27d1327e38a84b7193e18ec37487091126227443589d72816199a64fc715244222744eb83411689320e42987db0db33c4436c837c91eb039438a88f50aba15645b18bf50c921754910889310a617c4587c26315d92a9622180e5161e2a92602c67f0d0229525f4c55919412c3e9b5867f0d0215645dd4aa5888624dc503c6db293123d62ac8c1c8db3111409a85428a6b0dac1fd83cc888745ec072440f81fe0a120ddd19d031a4f3a072c40f0a6a301c37081bb19de33f407286e323162a942ca86d9174e09a434184431ff23012221c6e111ea134422084430d623012072c40f0a6a33f40dd80e5140e2c3c67b4a07881e14d467e80e5180e340c0dd8c8b174e1a0c374936b0b2233dc2e78a07041a13fc89440e5881e14d468181bb19de2fa47e58c8b0dd203942ca8aa519ee173c10690b32251039620785350dd2039487b870481cb22743fe889310861f6c2078535180e06ec7e58c8b19de12dc072496f8dc225ba602c96f189d2e961f3912a8a6b327c29a840f037600ac8ac8099180a32e45d286550d4e291c27f84d1006e110c7e64ba587ae4bf42c884b7174a13fc35184d1006a320a5d2c6a70c761b845d2868121e132e66028c9f0a6a103c0dd915911ea134401b844108861ac465c86550dfa1c3431a869d053132e6371918b24ae24b447a84d10882110c35886e1096e32e43438faaa14b1a047f3c34122553eae9478c8719f631345d183e7234d32e6371918b230e1b8425b9257125a43c43408cb8993f327c29a4c058a6a1b8c8c5840f03762ffc53085950db23eac20785350dc6462c53081bb17fe165436c8c030dba456425b88f509a2110c60292350e19301620785350dc6462c0dd8bff14c216546018c050dba12dc9414cb9974a3f9c67d8b2d0c9a32e27f3c6e1214d2e9637090a70dc233eca1d8ba495031a247f391bf285d256e2d790a48d631b8c1b586ff0dad14d629a840f0376256c7e58b0f19f206ec7e58b0f081e00ac8ac80990d6213fc2688037006a110c21a8c83150140d636494c299070f5c07383f306660f341e886c92a752a0635182d727de3f346418591125a530c55a86c915013f3616b93ef0d5e0d749138a810d9e18d2641c6e10c76320a540c3d701da0b5c1fa83cc8d6306ec7e58b0f07ae103c25b86ab0d4e0cec1aa863b04e21ac42c894c30d921b0c5d08fcd15020f342098dd704d233ca540c2bf1502224c85f8c4a9f9b4fbc672c3f127391ac637086b11907339437787051126214c641868110ed320e5d18ad10cfe3f32540c86b0f8a45945d18b2b0d02098417446b1a2b212dc9f788f7057e0b5c6a9818d006600dc12a84d101d206a48c586c30c722a0464186810d613f2e86c90b12605256e29a840f0376256c7d5cb0f1801256e207840101320d645f490af12b63002676c51d173933963708c4d28762db2641cba3206a2e92540cceb206a33b2496cce90b2a2a7a3a1c7430e0914d620781bb1f9624b464185a30b9e14d42ca8225150114d620785351f5624b437084b7251e339434387ea925b3eac0dd8fcb081e14d48cf8cf10b46173c4968595044a2a9a496c67f0dc2103c25b888b125a215c9f18ba8a33f3eac2ea867f1f9612dc2d185cf041a1ba43848893113a21ac9cf511b8d0e484a496c4b7251e24b49e44fab83763f2c2078535096e33ac67f8c870dd2446c2d185cf041a3eac9b587091746165444e8aa10ffa02dc2068ff7067642ba88dc1bb081e1c543408ba30db242cc49686a69f97103c29a81bb1f96446c67c511f86d60f5288dcce9096e446c2ca8a9f0dd2175433f911f088a492486a517787ce424288fcf15174209a492a511b8cfe1b8494786e1271d435633f9425297d3f2e2078cf281cb1b647e580e513db0cec4f650ad8a3a339a29ac40f1806103c60486e9037642b45ff867f0baa168c2e7820d21aa3fdc50380b70a6a165453050d5881e2f7c27f90af0d4e0cec31d9247244140d633f8fe70c7a40d2856c40f180114d620783d90db214d405b830d15ce0964a4750a59fce46fc4744fc38d0621da42cc44d1ed6527c42c4acd84d209945664ea98e3a138a751c59721592ad62d5919e92b3451ca5f4721853218e2207c1bb081e1c8486a8c9f0e43103c0dd8721161e168c2e788f5140d1c860dd89590e42103c55a8ea31faa2b22751c59307b212dc37485a30db202dc8524ab59faa2ad2207c7210376103c75184b71a42146436f8d2d177e1a0c75449db93b60dda207c1bb0e423a8c7e586d906b2103c78a4ea38b263482207c1bb086a12dc3908959157a) (q (ReplayFast.packedGroup 6 0x2f2aa47d18919f13bd6364918a97b3167c0cf86f506c60f6c5ec8749057e16b477a548584d21b749a483630dea4ff43ec873f0b5a14549e5546fa462142aa32c1030a19495e1349256a8b3192c57d5115a22a4882a2bc63d0c962d1a9ccc4db096e4e62879c6ef21e55146341867f174d50ee3829115a22a51daa16c6fd0caa1c42975d2eb06f51ace3598f109d8f14742d78574961f09a45874c9f86d6327c76354238baa1b7428b873f10a21f64788853306f54876379851d0b5e487439454218166119293ac09924e9232e13288caa37f19a48df872aa81709a4a04c34105d14e1637e93848beb11142fa53fd9e1a460e8c192d09fd73fac334c5d50cd14fd613293e2a7e709a4177947727d31f3442d4d31833e0f6c9c493cb098a34c42e253e3a5a25224a3b53db91161754a2853cf8506182a953c4ff254e1342972c07525c94f1631f93d0a77b4b441308b1ea76b10f424253ad8dba4b9a9d4c6b30bed44268848708a73f12dc9cec44509b54e6e8bc8574a33f467c2c6539787a64eb41e7538f8de2330a98dc18727514c1e1a0951ca60703642e252f590ee22d439252b586c6436294ec2390e6a1eec16052838dda4e6a92bc7170fc60ddc35c939aa4ab0984a55524f86c61bbc1c352498b26348a923c341080948d6691851919f1487e2c98c98a4373c240c54d3181b634c28eec095004a44a28e4d0f1079946d6014825705a203b28d3c095005e2c228cfc4fd0b8946060fd81d8a2e31b6ca4b5129879e0f4404b90f0a1ef025404b83d0a1e30dc41b98038a1c7025404981dca1b31b848c050c7864e0b5a629c6ed0dde314a85fc5d70d124fd4a17480b8a2a1afc40550b3831a0f3a858d51b0e4d42461f893c4a05709841bb4eaf8b5e3aba7e5c5af2a8918c631a86311cbb140c23e4d3181ce08248b84d0da1960f9ca8d480b9016150a176c3db0f8e1fe4202840d07c608341e681df057e026c1764bd98dc22224445916f0f920dec177809b29092ed613092d093b71bbc81549d7a7de0fc45ec47918dda40aa321d221222e224c35e95368ba31ae4a94444380b202e2015c0e50ab200aa0e8c791244100ae11f8c21088608fc07281d10abe00ac69a86e91a422af42ca86428057157c69a802b0abe1ba45df8d2d0d06169c5df8d2d04d242cc38481351126150c42987db088a276a015c55f005602645da90f5046a34d42e886e90c872efc69686832055174638a86e907b606ac2d384b71a42343432185d10e1204d404d889303ba210c0c68f468ba31ba46908bbf1a1a34b438485af04d2224c44887c50fb6210c88282ef06ee3d1c3948367239107460728559047e30840e880e51cba08fc55e89690b36148c37293b90ab632946968bbf19a609a42e88c6307ce42441a08b488ba309a434186b1169217441a0864d13ae216c2f841d1847e0394291859b1cba162486381d099df1a0c7e5421195861a0c52b41d192d2148c2cd855d226213142648099194a34d46108d2d157a334c37486490e0a224c3ed81d10a8604d485f41d18dd21c1444887e5220a224c3ed88531416131426485230dca0264222845d09aa00e411a837103a234c46778c6306c63f7496890cb1e1a4584107821104ca13e4191827883a3174c0e885f30d0609648588bbea17f30840d2864306fa0f6494990e3256942ce69a927d1841190e69a8c211a5a190c5df50b187b2438c18650a7876a3b1a4cac9950d4d08fe072855f047d1126134826515ad08fe0728559047e308c07286e5231611227e5c26912dd33be38085df0dad1126072823f089233bc8bd8ecd12d21b8425b928f0d0e3f2c29284d11ff303ac06c835f0d553f2e25b8ecd0dc24a3c343867f111221547e584451e223f36134826515bd3f2e2d3854309c61aac7e0c059021202e27d5c5af1a1d3b366918595157d33be697823f81ca169c37293b901ca320c11f4c9f9aa60f32641c6e52315277636886cd13b92fa61b5942302460f4a5dac5a70166416a584c3d3079e0cc416b423f81ca08fc2248559126e281c56aca650b2a305211fc0e512d208fa552c363292925a637285a729851b6636d939a8c871ba4134927c847f08fc07286d90dca462c321495b8c922c22465c26915a9190e07285590baa19fc37490b9147908fe072855901ca45ec22486d9047e03948bd8ab919420f6c2d3802b22b20264465845d086a135422c84d101d603a427f89690c86354c37483db0a821c240ef81dd113a08340b983c90ffa52cc0c383a518c1190e1b886e50c86177c4ad83cd0d9a0ffc4eec2950c7125a61ed924e92b700cc1b88e57079a1c041ff48cb8e2a169c8ac84b712d20afc6a988cb0d9a1b4429284d109fe18e468e8d0912b634aa465c7150a8604d44ee88ca92d30f6c2d384e30dd225a436a83cd07c61c2444891050e261ca24b4c3db0a8604d40e4870907a6224c1b095128db303942ac86d9089225a425b86db272e4a3a4b4c5d50cfe165437490b9167d1b6622480e50dca169c9dc86d8927b3a9c3c646439a56190c44891050e2623a247ac6d30799190e6958ccf0dd6190c38246d981ca156436c823e8e273f0468e46d981ca169c25b859519362ed43898d1c88930394372859b2986039422486d90ab2397455f46d981ca110c22488f50db225a42ac8bc1127a329a525d1410c6524f6134893d0fee) (ReplayFast.packedGroup 6 0x54ee1ef822b26e554e63808634aa5b00e40ce9128aa531a64a7286aaaa3f1a6433b551b8b8e173aa89c4671705543634a8676aa17025404b83d2a9b70264a6d550784120f3aa7bc1e90e9d53b62e2858a9ec303ac7b054e5864e0cb433b54e187c6442a8e8c0e723a1537ea74933e9ec303641af404980923d82a6dc43500715366594828319e9535e08a8156a9a30d6418754cd86e60592a65cfab1a451f763ee8376a0931b848244aeb8de62baaa62c0f903c655c2a60c3a702ee0ebaa5dc335053552e619c86a2a7b31bd49ec54398a9250e2869c10921a552ae26484daa4834b4492093d88337066c2c454a98c0e423aa4fc0191dba242aa4ec19907fa08640b0820aa9331c0478786d6a8ef00fc03e4edd9dba3ae4a869056a7e7098415b539b825a1b5a869d4e90d55433686990ea9e1f0db47874edda7363b72787c36f00713a3e74785491e1d3fbe7f7854921994f5e00c890aa73b0cdc14d51098dd244221a1c3230685111e3748446a1db01acac550d3a1da1c8c869539b855e0a8c762536b9de6430c15490a0a65714742d79192a4fb16b47275235816e52728c1cce10b5e33a276ed08d2a1a3b7285cc7e9116d42de09281270dad088611090b6a123341c84682ad1db907760ed817b03b940d62d584e09fef0ed41d34fd7922e19145024ef5a306432a734c28322c1360605581da9a0f0aac15a8ec499cb02ac18543f387e64caa64ecff7227131762268958976f0dd429d47918a32164c3c84b8b84d2190a50ec2bf14392d760cf858c95d71bc468c4a1d896e19b24b1c0d701aa0ffa333cbc904d230b211fc23f0dca25522bac5d50ccd0bb675c8fdf20ae418c8358e69206108fe176909105da258c11f81bd0aea16941ed8fd71db216b481a86e918ba164c28c923492c706f42d283db27ae527a11fc1bd0b4a0f6c9eb823e92ab06f4465c5a5274d0bb677a8575047e232c6c081bd07b6255437482ed176e164c28c8709037608948d342ed8dd206f42d2868319ca164c1768c1892ab1b745c58c9d0d06341a465c1bd0b4a51446458ba70dd2301c176c2690e12190c93e88950c7604d4357833b05d908fe2ba8a1d12c606f41ed8d811196169437487090a32164c44981bb105e16b4233823f2739232e33f8b610dd24dac465895492c715d450e867f0dba341c2ba8a1d1b0219fc36e86e910f652644b18aea943b175433f85751b02287485c8b5c943b06f42ba85d50cfe52a404d939b04d240cc31d86af06760bc450e87c6a73715d4374887b15cd4e6610691a78b5a52f2856c32b07fd317662e8c189faf301c5d39401189d341e2c9949893fb0f9c20245759dea15d24f0d2310a1d1ace35984668d83126c6a2456d84d21b7437a896f26924ff41b187e30ada1b022bad0ad0ae91e469cd88a28aeb525c36e83db0f22340c68d85751b0234a22bac5930ae91e46a4b83db234e06f46c094a9015a27f43c885a513c2304c6738593176209a49cc49e193fa1b741ed86f30aea164c04d85a507b62ea44f08fd7181127f604d85a507b62ee44fe8d0718361bcc7ebc2691fae06640e285cf0b8e141489e86ab0c760ceca3b93e9a7d20bc27ebc269079e0f4c1f182bf05de4fcc3e1863b220a3f5a9ccc6dd2836222c2228857273136060de83db033e36040148b08a95344e411f8ff789fa3fda6c0c5a507b6067c6c083cf07a645ac2dc85bb2829523e1ed91a7037a067c584916b005203b426285b91df9521675693e9296933b628c8ceca15b06f4698c3db0b4a4bf23c8c519215906f664181bd0f2233cc2c98d311a3915d62d785748f2306f46968bbb0d0246246978c1d0f223422a1dc59318b1317662e9401176d42e637490b915a14b6e8b68422a16719245ee4e5389da0c7c06745d18ba217c20decc83037917762ee8e529693116426d45758a3a229491e884907c642cc2ba41bda5b650ec5df82690d0606f437486430c962d22a1dd2db037a19fc2ea86e921721124594895526d54b6e96d8c20a847067c1e752db96c64b6c374887b15d9502e2d78baaa66f16bc0dd52e788ae150a96dd1891845339636e8ce48beb1a0c2fa525790561e8291ac1bb0e1146fe36e9256a36b14640ddc8931122210c88281bb0ae921ee2ea867f10f522c637488b0a1234fbc6a990910d86462a698d40b1a61339634194988beb1b74134888910aa45bc1be8377026a1af42fa854297b319fca1d487b8c9629a2432c4b70ae506f60de91891a5d06f68c4948f292e34d45e08c23037a09a41b58c6525b625ba0dec1bd2312308c69a85d5292e523c36e83db10ca492491a88771146222445a886910f642fc6328d3327de1c046724865a3122f041348d35292e1b741ed819f11ee0f3c63283e306c61bd45ec94231a1d06f68c48bc1184609a469a9497291e1b741ed81ab194e06f49248d2325ce21dc38b88a3111616ac45a87cd22f221a442b90bf1e221114226844f10ca0afc1e9818d2726456e25b84da837b46246538d350baa308c5e08a13292e0f6c0cf859f290a0f3c1e9915b161231941f183fd057e354c12a81bd236a13142c68efd0b5a140428291bf13ba4cda43dc3630dea21eaa4fc3db033e0f4c6a98b0922b6469c0cf83db07a609541e783f50b3e45a48da84c50b1a502e363918a90cb09a4a058edf05d2194c07a80a10eb22192a4bc6830cfe))) (q (ReplayFast.packedGroup 6 0x249406e801d005e585614d8ec9054e3aee13a8ebaac27192c13281d0a7eb19fc9fa561187b20bdc19583d3040203b2b07c7152a0f192ca83560d8072069c894560b898a16e42c3413786ce04dc1bc5609a89e230433b4e0d8dca383496f8e0eabfb3574afe8e3eac0f48fc43f55dd8932126c2498e2d2bba38cab02c4911bb9580e2638674ac031b2438d950aabff04e451855fd892238daafdc173075157e66d78dad1b5603f484755f790a654dea9b86bd0be557d62c19136abe71c6427155f181fa03ec709520781f60aa490383152bdf497c1a7428f846e0a9414755ed89d21432a29c6ef28a64b42284c77f10561422af5c0fd268d57a65768c1d04c62d8a988c0632622117a65cc44919722eeaaf3c30104e1579635e8376abc72e2c5d055e18e3612ac4478f090615577e16793eea387470c2f755dd80c65752aedc0af061d4a7e94f8080abb303f47d1551f8d8a547aaebc6e30dca32f45fe81391539256633f8958abab1b9494555d3a1261a9aae8c1391479573e57281391469573638c86c701be55442df55cb8e020eba9e7c6f9279d435e3218eab0d513fd68508ff50706435a911d22327e557261b186f9050640ac305885d0fb143662cb90d8ab8f098c7724441888215fc26850b7a16e00e2aacc6d70c72468caac55c18596455aaacc33507330e6414c550784ca1742849c5052ab1421e2668efca107141427e9374a0d3080ca834ecfa0d23b3c75f5069a1060aa41529068a107417415790929d0f019c034806d1d0d41fe843908309da41fa843c4e909ee421aa86c06701f60c4c06751e388060c5c8f14349ab4e0abc1a44b8b8dd21a0c5c554f38e3a0c2aa12c429097a53cc22953e5a84a4f92800c5db2a193d0eae090011e8557163e9834a824f048c0938588ab871a549ba55c183663d0a868d0d10c024252adfc6012b2d3c0e27b8f02ab7b03c403f50c3ab7a41dc86182a3214156f6ade82b1054e4232aded0630556415aaddd51929653d3636f859710ed3d0e7a681ad1e8540060d89000ab732d4457a826915bd56de1308263185156d6ada8bd504c22dd2adac26504c62d5aa52d4a501d9569e02095a6ab670ad404155b1808201f2ad7c11b02ad56b62d091a0ab570f7c0ed55a98ad606a21a4d25f0691474e18b91d2ab4f0abc03d55a5885e13bc23855a3807a01f2ad0c6ef0dda30f27a0c08f011a3d028facf2b1e363c8c8fa8f24ab3f040410a559d94ea28f41418abaab3709341978298ab3313ec21d8484ab2f4e4423895958022005c13c438b80d201ac1c55593a3d61cd428f94d6ab2313349c44643866e0a7a2e8c6430d6a1742a93c0fb2a4e01faac5c8912b1d43ce37090f2aaff018c13b545ba8b61ca2abec5a709c555ee85786970ce955e634393a28f7b165443b424384861ef41604a698baa215c4378a690be149861ee9260aaef018ca6d53db8dba4f6a464c8c9277d490637a92409cff0c5473f50038dea400c8c7557185a60b1c0de527380ce49caab7c61f26a555a6081834b0a1a20ac3eb53b5807e045c0d680f90322550403e4e9b9d3612149da8037072e0a72ab3c43b22b2504c2ed8484aa4313bc217846ea8bb045c0f18190a81b04a478b441188221c7a97dc1f325f54df6062937d112d261e1528986a74b03e444b803f1cf14d8e2ed93aaa637067c36a83cea3cf167c0cf83db26353f5e0cf8e8f87b60f3a507c59d0b11282609c9486940b432c85c9160940301d403990990a92427a4d0c07300e21b4c36583aa930f0104a1f9362922f503403f43eb922e0fac50780192a4124fe28b945d0e090fae1f58a050dd63f5c500893f1d1e268438288990f660f648f3833b1412261cabc90fa94131bac382889310d6280450493a50e85282688583e306d60f3415f82cf0cd228228f3d1e70d5554962a4888ca74b0f8c1b583cd0d120b3c50451e7940224fc1f58fd7140a1bac382889307b2226443185d30d0e479ca92860aa3cf1a1c7f78a0922160f8c1b593a49d1f24fc1f58a051402174c3758fd706b20f7474786870e0a442c44c83e310c6106c30583b12a493fbe33f885310d64f44534ca690cd13a3e9d1893e94d3096415f8306927f0fac5028a010ba61bac7eb893f0d0629a24f2c3590d5d26f61ac86a887d70fac3258a009193224c417915e87d72324071807500e601c40378065005200644de86570c661a1c34a8a092442393c885889307c607d44359567130e0f9c1f589a107ae55a436783cd13ca0b5c2da8e8f05b20d648f38feeaad301cc03a86330d0e18d43698a01079a0afc334556780ea01cc03887012a721b4c1d7556587b24e92ab0d3ab059e23d2a7fc333288a53fa81ac62b27391dce02287729f230c647c84ea3816e40d22bac67f0ae92d762cf8b5c8cd319fc3344b498b4e2d22496cea3125952fe33f94be9ccf082473348c787b2231a730c0f51cc13d460798f50a3371b848cd41cd8dc2073239dc0690e7543a627390e8a6df01a4ab04fa3892e010c03e488d9f4612448a6888d002a00149b7556380aa46427e1c6dd1f85251e36f8946aabf0d5c1a880ecaabb168c2e75559865a50aaaaac09301321382aa8c09501321632aa7c69d0d59551e36686cf026547761ed8095012e036c06e932d23b93ebe07a8fae98f731ec3448c7caa831e0c3a64aeb8dd22baaa9ec6290dad) (q (ReplayFast.packedGroup 6 0x3552290c6a7090e1c64364871b06b6391c5a484df061a19c429084ff1cb24a52737c6710d921c6c03a850301da3966834802a9c8f38bc24d8d51031238625a4c7190dca018c26f8ae3886a117a523c01508dd286e50d907721420a947794a1b94360ab41538eb89437415c1598ec494273aacacd900093f313aca9249f5a2ae08041e649c1a1224daa4c6c519278615ca4b6c683089a544a450cecf131a22844b68ecf131a228475b49a795c62b34589498d9d9e0ac415982a71d8525b61558eb48b8715942e14915971e165c52645c38b86458c2de47798de64e3a2e1c6a70d2e291c35780dd12da1de410180ed0212245448785c2922b1de4101896d0d4e1a5c48a85c68ef325142ce86a7128a13342b28697148e1abc3bc92fc8b873d742e1496d803a00c44c6845e929b04344a4c057010d25162b285bc922b1abc06e85bb227a042426691388ef316342e286cd0da20354388867b076e1de2480c45f006e55fa47ec021006e117a476c5a325f903762b283ea804b009406e864b1202009406e864b11da23f43248915129218f44a291be929302642c989c11692284a4a2c0970cfe1a0c4a69001129123b6049801d012e00bc13a8e4481bb25b40128097123e27e43279001138a037450d8f8f128a1a0436d89f512e223b41b0925481bb025c4fc90011436009448f864f138a1b6c04a89a701ba05e44fa911f128a23b41f190a481bb009448f801d005e09d438180dd01a2024c04b863b05320ee4861835f1c8b0f6418649f587b6517c0de4915922a1674a5089b0922b27d4012864b1229289628b85369443026404b809507a20f5438e86d50b19285e09c90d891db02645a488ed0b2e284ea5089d491db528447649c1a94227024fcd47b004927a6add8f0c9363037c06d8099012a53b24bfc31d0e75009601280df0132024c81484dc92e30f5ca8543998dba4a3a04ec6cf0da618ba012c09d004a0e62486d47f1f0124267a58ffd03623e2a012c02511a31bfc94d4025921a037406d897112fe242448389ab11a200941ff83e7012602540c38f44804b04d44838909004a036c06f80d101ba529431d890106c60de43ec91050fca432c8b086870bfe18cc49249ab806200748ee498d81be036ca3585570b7d25fe01280db01be034406e94a5121a007401783ff24660d7c13788a092e3036c06e890d012e025431d83ff0e221b3c1ea490d81b6037431d930f012e025476b8e490d9e26aa450c2ad056a0acc82a4399813a24ac15982b5055a0374068801d012e00bc04a88a10732447c0bc835f04de41541c89062914325fc04a88f71dae263c1f183630dea496a245c0f128c505e604b809506d6455a04ec09d02f2122c1ccca212c3228a406f80dd01b600940688097012a18eca528399103f1b3c740481d9e4217ac796456d8b8a16642c64179813a05e4245c0d1003a159c0434179812a18ec0bc88f7136105e606e80d1012e0254200836b22ae54ca04ec179013a243406e801d012e00bc04a836b22ae09dc24586010ada2514a3c829b1d6915b64868601003a00bc13b809d0c820374017829b120223f41348eb4891700740178097012a0dac8ab827727de03740688a1712e22524134829b124a0d7ca888eb482f3027448680dd01b618ec40e81790c02285c514898d103e2284512867f0baa122c36a856d07fe26ae1db87108adb25c404b809507a248cc76b871d129226acaa8856d13f1228604c80970cf1207e06e80df01b6025c04a881e82f3037406f80db012e02540bc881f8d46064c369839882f3037401782a101323b2c04b81791da217f433c8a24903b1b3c245c0dd01b6025c04a83999c920f520c9c099012e19ea0bccec10cca3b4204ec0dd01b6025c04a809d02f21b3c3808e4882f3027406e80db012e025431d81790da639249c08a1282f3027406e802f0c7618d41cc863b0c6a027475d871114250276486806d0132024c0448097012a3b9ca0194691d06585c7e981791cea391473e8e8d1d1215c427a842f09760c742b8881f103a20843df877b0eda3dbc0c9809d00263c620bcd4032c2a51a474181f10bf201b404c80930112025c04a88a11e2639647508edb09de0c74245880923f21e0c8fd941901e606c475881791cdd122e04c8f13085e13bc018801d08e2121c2458f050abe117a450c5f9013200c400e84f50a922284723847708ea109c2438f0108be155c4f44e47812a026474e811b101a453420548a18bf2024c04a88a110121e0c74f8e991c8e046c7b74e9f812e025474a811b1d913a662fc88a123f213d40f8806d0112025418e929723f603dc74f4e838bf2026404a8ef71d32585c74192971df5585e04c809300620074b0b85610aae117c26e561781be036c2e25297885e13bc2b892971141585637e863b0e21500e37e929b8c764e02773cee7012a025c88f4ee79dce3b5c1dc4ee7812e025488f898f1dce3b5c4d84ee787ce3b9a76bc097012a3b5a919c097012a48ca76bc3d707a13b2604b80951d2a39f476d8e5591424a6c7b7490d921a39545094ebb81ba036c04b809507223922509d4a11425395631d86fd0e220ed42fc80dd005e0a64764801d1d76025c76b82a71caa48048fe4e55812e3b5c04994031ca92436b0b961b2c2a190431f85671219585606e801d005e585448f561b94425866320892aac2f) (ReplayFast.packedGroup 6 0x2d24271489f86a60d6416c889f1bc248aca318d78913f142409086e505b237c474e88a71b8e35cc44f81ab036639b46c848a78e320b6426f88a728c6359a453c06304ea091411a80290dca0bcc740812105b2229c73694631ada35ac6b0831b007e01f43a587550f6e20ac16188af0a1a3aec32e8d7b0196359489f856b2769229e37287190e361b8c1ac82d90356076c44f8d6d1ad63aec413920d0f52020c1568d7d1ade1a9496f83b91afe35d41bf88a69d7722bc2868d7b09ca080c0ae4e9d8dca36f46ed8d69113e06ac0d98d851d3301840a64df18a120c046ed84d50a120c046ed805d02421b946ef89f900fa00fc6c280b7029927e627393448a13010c28483011bc2125c03e875506024c4c6f047218c023742284c4452be5057638d835b25264a5404993ae824305740c08509024203f470f41218a123a9c6eb8121004e00b494984e5006a007c3728e1f1d82117c70c8e99092e4d12090c0e902ba04846d381231b723a9c6eb8509004e00b401987190d8e0d4c39082091ea638842c48dc301f227e470c8e991be21d2c11b87751bde47641bf922693f303e401a801f0dca117c2508e1b13f2387a6f8c509004e00b41a9803302ba04847538dd7024636e43908f531b8603e46d3808d0082019c08980351d321d2c3a887750e5e37c42058429035e386c70e8d6f090a456417b90009d333e8c70f4df183d64962390cda70d861b241d48e17053237bc15282371eed05762848ea70e42361401f815c8e431424020815d8e421b24363815d02660d64371850900ee07dc0c583b906fe080c0f081130e321b943be85cf0ad2121c6f8807d289636ba6f8c509090e3a62390c5091d4e00cc1a9872102be05cc0bb81290532370c6dc8dd71b1a37bc0d694c48e433a9c2848027005a4a4c3be84e5006a007c3908de11b0a00fc75d84e50dca117c6ed8497268a3e8a390c1130a120d4c013802d25261df42728035003e00cc37280411d3a3b0422f87211cde4d1a390c4e50dc61a9432d8ec30e421d2cad892631f4612446f8861f1c551c86371865b0c761c643ba872109f6136a390c6c50d861c841bf815503e607c4aa98ec909225612764c6e319b62c8c1328bfc9d8717e46d98dab2bf23e8c30f874b1b46475c15294f89d83142402084e51d77121c9a34e9d8a1201040898353004e00b4949877d006a007c019835b1b5e3aec3a587751d823b0c719840b1c7a3a7427e86571c760a6c048842f287e37d2761c503094e1a9a760c4e500ce1b8c372845f1c5a513471f86a50cb639042fc908f1c6613ec280861f1c7638f46fa81f3064650da75dc509006a007c37186e52b62498c2438e6f1bea117c32d861f1c5a3ade2468e328efb03f407c8dcb030e387a284c01f06b6142404384b30ef93a861328b4a8efb0d6c00f8509010e009c01686c50d860d4c353877d0d3603b475084a90c693a86019922702ba1b0c36486c7031205fc1d4820102651df61ac83530a1200cc36186c905361df475b8e828efb1df41a9803305360d6428486c30d923a8475a8eb782be06241d54eb58dc60ee470d86011bdd3a8635380351d3d1df635380350efa3a7e28184848efb1424753877d0312375a3bec35b0a12007c04384af031205d40bf8e9d1c3238846d38e1b0bd6152468845218a4217fc3008e388a4337e42fe8df28a13356400f80350dca3a7c22f84ad0a421df41ac8eb102be34fc1bf8113004e00b435390931ab613ac0f9850902a93a7e290877d06b20d6c758815f1a7e01a41bf8ea71a8a044c013802d00660d4c16c8d51009e3a7c6ae86a70bd6424c6ad81f302aa1ddc3ac87a326ce34ec17b8d49011e08e4399826d084e0a9c6aa90351a8d3a7e6a88eb102be00cc36186c90d4a357c2768e9f0cae0a6c9644e9f9d62057c69f837f02261b8c32d85f91d3e35542138471101220343ac914d26ce47642058d3b1a82356c0e285cb1ff53a7e0af86c30d923a7a290c77d06b2007c758815f006a1b0c36486e30dca121c290845f0cb635442448d551d3f187c964477d86b2007c758815f1a7e0dfc7538d45022600d437186e51a863a7c243852108be196c35281e502aa35442fc8d5f0efa12248e08d550c3e351c191823705253a7e6a183591d620dfc0898e9f0242048c69f8d4103d605543bf882b1d413ac637183b91a993a8608085129d3f350c0808ea71a8a0d641ad83531d3e3a743528d5f09da3a84412850c9d43357c69e8035004e00b436286c90d8e0b648ff87591ea234ec17b86771a920c7c11c82c30cca355c27e913f01da160c0ae81329d3f34f46a181011ab622bc413882923d61e7c0f48113003e08540d68e9f1b72353409480871b4e102c2548e1a9d3f1b8c1dc837f02be225c0c48d3e9d333a9c74f80411d313a7e07e930100f93a76013802d0d921b1c89e8207040604ca74cc03f1b093a26ae78b189cdf0d6c24385211d1239bc71f8e2d1c66124c4a48d589ceb513ca24830c9cdf3a640128e751d12148424387190e360d6c1a986a71ab238b4aee8e59061a39bc26f4e998a4238fa744c5211d12126471f4e8d89f24782744c5211cea3562741c6e30772388a740c0370046541273ec75910fd39d629081891c3d14862908495092e391e6ae81891c45148624385211e12391c72c8e2f0936354272cc05d2ba9391eafe848f0936)))) (q (q (ReplayFast.packedGroup 6 0x6246a245eb831234fc6a48d591aaa079418d810109d256fa284cd5d1c0e36c471f8e3702fa023c18d81e5020213a42848d9a851f1b0c36286350d920eac7418eb51bae0a9c581426d851e073c36186c906b20eac1368eb0851f0a3c17b86a50bd6073c3be87a30f0d1df60c0877c8f470144af047878bd61b1436186e30c72196c0c084b30efb34fc6a48d591a7a0794047810109da142608a873a851f1a940e78d5f04db12cc78441cf82421b8c1ac85090f4e0bdc0e783b906fe1df41c883930f0e03e413686a5051e55ac2f5c31b06463822147c0f900ce37a46d187b91bea37e404781e5229a394a136c78701f2073c1ac86e307721df41c9839106fe1e9c17b85090082048416c8e6f2b621d2c3a6877523ae1e8c3dc956b051e0c8c15285f9046e46f41368e070c0217ac7048e011bfe140c97b47b98dca368c44b91d91b0e36dc0e48e9c8f0f073c1ac86e307721df41c8878706fe1e9c17b85091b8236fc18d956b01fa372a3bec78706b21b8c0e783b906fe142402081770302227c6e28d831b3e07c408a8155229a1d443be8e6f1b9a0acc040477d8f0e073c371835902ee227c6cf81811b0604546e281f10f720ee41bf86a51b961df46e784ed0431227e3dc808f039e05dc3d385090082019c07c889f1b52079c18e88a70d4a36bc6d984ed23f6483403e8fa3090e12446d58e591b59229e3dc81cf02ee227c6d480f90a1208e416c8e6f2b621d2c3db8f18913f03e428487b90472073c0c087a705b2079444f8d8f063a229c737927b2b61229e04780670d4a365c6ce84ed0eca47ec8ff920d05863e8c3328d9109aa365244fc1e501f214243dc8239011e1b2436183590dc6073c1dc8177075e01cc1bf87a7012601040338121022a225c3bb914d0e661d44212807d090e39bc32d86a5052a187c01c805d113e38a47208e3309ee086244fcfa3092238aa3dcc6c90d860d6437181cf077205dc1d781810f0e0dfc3d382f70a1201046d28d891b82225c07c914d0ea201f42438e6f0cb6187c70284911c011e1e0c381ce8433023c4bf41cf8dca04843d3889f039e0bdc284835306b20b646fe82391b1a1ee40d581c5043236e408b932d1c2e3c643c393328f73227c0b986e502421e9c44f81cf05ee37f4049850906b60d646c68da70472023c03382d91c3e1df4453823303c207f40fd8e211c2e13ac18e87b91e31229e03385cb1c4213ac9628e2103e604540478775109e535c205831d06360c7c5008e1b1c2e38942818f52839f073c74e489f9b8603e428487a705ee37f411c8067113e0acc1528e231bde1a940398e1f1c4a13b45a4874b2b623e8c2438491114e38625a4c31f011e0b643db884f058607840f4866502ba388427e8e1c913f370c07c85090f4e0bdc6fe823900820b6403d874d0eaa1e8c415826d113e386426a8e1d1c3e139c28684870922229e72c8e1a913f17ac71186a51c3e389424b922c8f4f142402083590f4e227c07e807d0e961dd44538d6f0dc60ee40c0837f1ac2061c0bb8d67112e358a453c89f01fa1e9c740489f9aca1e9e38d850904b20c3409087190dc60b642438e6f0d4a196c2fc889f1af239043d38df500e6187c126959b1c660dfc2468e2d09be536c0308d971c3e0e540c38daf26fa372a3d3c2a529f239f43d3489f8dc6121c737865b0d4a1c6c2848259061a0d6416c80fd0922227c45386e30cb6498c5a4861f2b36386c1bf83950302061c6d68d9326fa37225a4c6e31bde0ee40c08177030e0dfc6c38da326fe36fa453c2d92c0d227e2fc8d7f1aea187c6b582a524c64714a7c4509913e2d244538ddf01fa227c5a492430a120d4c6f88d711ae63e8c3aa882b0a1a139427584e91af63baca154d71913e2d246ef8df101fa1b940318275048a35ac6b88d7f0d4e13b496f850d1aea209c30391f9241a3a2693888809ae3227c5a4806304ea09146b58ddf0e32137c01480fd248614241ad83530d4a13fc6be92af02ba3d4c1568d6303c2556c6b84df19bbe0b6407e94629bbf37c46ef4e8185b2518a6f8cb49113e229a6efc89f1acb35e416c848a9693227c16c8d6901e2518c44f8d6901e2022c38d830d00ce1c64371835b05b2121c737865b0d4a37846f3849109da3774775861f09be374443f84fb06461d5c94a81e1109d227e1808b491aca227c24384971cb2376a44fc0b51aca01d45a4889f06020bdc6e9808f0a12019c38c86e506a6377c6f286a525be379c26d84ed063e13ec8cb81e12719377e6b280751692227c18080930a12048431d8ddf0d4e13ac8498de29acb2d2444f830100ee04843728ddd092235943528de51be212d47408e891b0a3a7602c814c9d131b94aeb8a990c963a22740c50905ee1b240e291569be31244274830100ba377e37280b70a1a05344138d85241a51da6b2cb490602377424884e9113e0bdc6e98de71aca13546ef8665085e371c2864d6586020bdc6e98de7063e1b1433b8b491bba1244274889f011e024c28483531bb6010c2138df11bbe359403994a91ba135966b284fd285537c695b86651b8f209440c84bc9acb378c6b28dd91ea600ac2834d6580ce07d48dc4b498602378244fc30101fa3782284c35306b2142407c80f11b7a48ac6b345098a12227c2438b490602376c6f08e592c092d262438719114e378424884df22823772453c4870e32) (q (ReplayFast.packedGroup 6 0x3c6c1cf8f2a871b023c3158f2f00da186479b80ef01b2035406b80d1071a390c0858ec11e663c7c79384e906260b6c1588e0923750e363158f2f0c323cdc077804109260acc03f874b0ea60e343ea8f27103b0c4c16d834a871b3ccc1c684e909da3cbc3158f38871b043c78f8f3301de03543ba8807008217e40478d61103a3cbc248838d110236dc00a87510f3e3bec064831d063e3cac79c86230c523c0478d854902aa3cd41bf8f0b0802085a780c39f02ca04ac9cd4efb80ce47844278f1b03c6079c78e8f2b073e4fda40ecf3301b2010430f8f37093636dc2fc82590e961d4c8eb88671dee3c8c30f8f370566126c328902910393bde11c831b054a0a32775cf331de603bc0868e431e66043c78f8eeb1e46035c77d8f2f1dee0a6a77dc10d1c863ccc0778491268a56c277bc03701b21212779c4e709d23cc4acc8f2e9dd7023c0f2831b054a55ac8f0955b06fe13ac2768f291e563cd479c8ee788263c2a76dc31305b60b0276bc5491b9d05be0f981e91e363c7c0b78df91c853b464038d8f221a43fc79785f90c3211d42498f369d9f13ac8cb456d841219c42b685c69d973ca48ed8f209d93043425586ae9d871a9479b4ec180de04340764ebb83ce0c5c4274eb5811e0c748fd4eb1a7063a0627484e709d613b47978f311e6a3ce411695989cfb0a2c8e280829cdf0a9479483951e45394e21b94049c833ca41ca8f1a9c3b1a9479c4e0983ca37fa703d3611c9937fe0ba8f1a9bf336cc7938103055e010403f8755105637e26fecf27055e040c18c944f06960b6c7924df989ca51926f8c10b2706390c6d982af008236da6efc4131e51373e0b28f1a9b8b12a46dfc47d01b2021a6dcd329242d36de07e807e9b6712446d4c1851c85369616d92c6902f040c40b882309ee49926d1c3951e51360e243848f1b051f0618f87c09b3b0c9c6ce835e9b3f1c8c7954d9d859e00ac6cac4fd08813646acd8d8f87223ca26c1d1411e5d35fe8ec8f1c9af712944a44d73811e55b20c1c1831e5135c67998d6f9aca35ae7218d6783123ca26b2c10306460aa46b1c4911e0521f615182db10f935062c19158969313b47994a018bfe0aac48d89f5811e0234792897f87923c7248dc31500d609e43b591bb046a08f442682d91e4a1a4c1dd83c90cba0f1458448a78006003c9ae422d83fa140403a86171e6e009434e822d01d9227e04884e70ec508b60fe8501045a171244bd2871e351f5e6b087d71e5607b40f88f1d1e36462ca0647d789fa02f406494b90cba19c42868f2523e220923dcc7871e511e9ea278f24869b0c6408184e900da123c3d387b91f220ad415582b11c863ca47918f210306476c78f8f2b03ce0d349fd8011232d0d363d387b91f220ac479082b51c863ca40c18f1f05563c8c8ed8f2b03ce040c18c834d05b213a4036880f23f221348fd8f79011e19746a98f248f731ee415a82ab0562390c7948f231e42060c8ed8f1f08063caa3dcc5fd091e13a43dc847123f21f5a3dcc48f09d21ee43ebc82728c91ee62138f2d002e002418c81030f4e0d2c16c85fd091e13a490687a900fe0a347218f2300ae4aac79082db1e4a354c32e8f79102e208ca3247a7891e13a43eb882b28c91e8e0bb8f288f4313a4799478782e23c7c0f193f71e3917ae30a94668a13128c6dd43ada48e4fc481542a79e863e320e7c3d913e9066e6468a8f02722fb20b4c59f0335048607e92ed256d01460e780510242350c0c381cf024235320aec65b0d4d04860c48051030a370a028c1cf02421b8c372835b06b205741bf83b91d6201440298169010e05346d384870356079470f81012b3e4c4c3d0405186b21b8c0ae837f0772363416c80511ade073c75882a702ea369a153c1b3008a07947d6405186b21b8c0ae837f077236340e78eb100de0d6c17b83011e1201446fe8dd7011e08e40258175095212bc6d385eb1c3e386c70c806903ca045470b810109d2109c18e91d482bb08340e7835905b205741d685091d6234fc3c3818b1a7a0e449bf88971a9e34ec3bb82f7060247fc6a482a71a891e1e36186c9075a0d640e785091d6206041d48d3f1ab20574090871b0f0e39d414a8fd9039e142438d8d3b1ab204041d68d3f05b2351418680470792028c6a081af25751e1e0f281010dca3a740e481ab12363502284c17f02ba14240c483ad0e361e1cacd92271b4e375c6c6830d1bfa08d40348115112e012c784808f0eee12a425787331c36109c70c478782ba14240c483ad00e61c6436186c906b60ea42f580510efb015c27145eb8312021c2b184a9095e12cc3538dd70bd6388c6d38e1b1c3238842a492b88bd74ca410495cc8a13015495643ad839e05d414742a784723c62136c503206a18ac01b848482bb073c0ae8d47031237ba0aec1cf02ba09b4147c1771a9909b60ba815d85b20574136828f0312369c9bf817f03123632147c1891add09b60ae81cf0d861b241ac82d91d6234fc69d83ab26fe060469e415d839e1b0c3648359060209b4147815d07563ac47418dd71e120a9c2b18afe82bb1b24362830105ee095c36186e306b20ee41d786a7039e0c04284807505ee0484281815d040217ac69f8d491aba350415383ac8bd701d4049871900a23c2425280390876136a284cd4509523c22147c26d1cde0c0417b81cf06b20a3c28485eb054e) (ReplayFast.packedGroup 6 0x2fa1c6cd8f1e55055e30f829a817f3c6c05f815684a313ac93941579e3e07ec79581fd1e6a00440ab847304171c8c79c41579e3e07ec0fb824f049a0f5205fce43002203e41058f3908e609141268f211e4a010403d874b0ea61dd43ea81571e5602fc73b8ec282af0784100838d281e055a105ce4301f200440f08b4908820944001800500821cec79083190416430c79342518022110407c81e104a201ec006944a84a3019c00881e101f2110493691df1e3a0c941008f2a8023359c008415980aa09d2008c1e101ce390c0089441289e0a7c7908dc51e4a0dfc7378f39011e0c7c78d8f29072209447998f1f1de603f40fb940f0e75004674d8f370c323ce40088f1b040a081c8ab8f2a80233a6c79b86191e72187c79784f71c8636440088f35041207f40ac4d919d363cdc0738299048a3c847948d910caa0ee26c8ce431e520abc7938419082605661288f1e80233cbc2a48f390bf207841bf81590efe20446dc847700f2004400a873b064a0c7c6c88f2a9d37390c0f080e71ac23a6c15982b51e6a3c847948f271daa51041ca8391071e0dfc1cb8f1b1e5602fc78f81f7287a3c74a0782f323b240043bb87831ede065c3918f310ad64a9c79c447381ce0a6c30c903508e63cba74dc207041207f478d80bf1e3d11ce79b80e70532058478d84730a923cd410481fd1e3e359c05f447381ce0a640b08f1b1e6e0dfc14d85f903c205643bf914d10221d446b38e430926020400484729b8b3c8415982af1d8536e62a4847488831a1c1bf80d501ce0a64acd829f048a3c94790808f063e11046e28db91c8511061bf959b1e4a0c7c04780e705320914790829f1e52062472180bf23c23cdc27b861f1e5d094605f8f371c8603e479581e101ce019c128837f1daa566c14f8f211e4a187c30c8f2f1e7213dc75a920d2b6212447994251817e3cdc72180f91e5603a46b0820b1e420abc7938f290d4a3ce41288f2f0c3e3a6a128c1e1064a13dc12885491e6a080c78e940f0693023439d4251a6de40fc04780111e4a11dc2fc944e841702fc79b8e4301f2039c12294ef28823cbc2fc86191e7213dc84794071e5902fe72180f901ce02fc79c834908820acc7908ed5289209441bf85f91e5e124c1058f3504063c748ec877f229a20443a8807d001222047994441869202fc79c8e4301f23cac0f080e901ce019c6b091b906fe46c479080410c860a64acd807b0bf218a431582351e4a1d2c90691a31e5e0c7475a87b7270e13d47988f350882197416251b99c8603e40f080e923723c84020926d00f63c743a5874d04061dd44018f3502b205542a480151e5e40a479689131e6546e605f8f391c8603e41288f2f0926082c0418f350e96080c3ba8d7e869302fc79c8e4301f23cac0f080e71e4e0c5c20182b506920dfc97991f28693390c15a8f2b08060c5c07c8ed51e4201041a482d905b63c94126910d21fe0b5c79785f90ce24e1c79840bf9c8603e479580bf1e3a080c8abc7231e693bae8f08737ab36023c792425181ce18aca20420b81f2152427a888d1e6502fe05f81e11c8602341058f2f0bfa13dc249873722ae0acc1228f20841708340a7818d0416023405f80e90d0e390c6b091b9006e0944122824d1e421214159862d23c2468c2798eeb1e6146e605f8e431692455e08d808d03c2039c3b340bf81ce390c05f831f064a0c647928f2b1e4e093410282011e363c748618f2100820acc93690d986fe0a62861c3fd2361429613c884f000e5622746c4e51e66126c07e85109c9300cc1cf8fd29b8b07ec1048f1f1d1a3cd26dcc037004236e46e28f2e9b7300840438487049a3c9479c831f011e0a541228335006617e427b8db908ea39247e98f1a9c93060c78f81e526de04047994db980663f4c78d8db90a92082479a4151849a3c9404782451e423c6c85283350a923cd410482350bf236e47248f3102a23cca724c295049a093c19a82092552160c7244eeb8cee11026dccf211e36152479a8235005e00a407684fd1e663cc46b58151885e01b402092770e7a20240a88732871b093479282451e4200bc0148eeb0c560e346dc8f2e9dd7093479282451e4200dc01780291d3e3cbc2a48f350a0a4ca477592c1022142961268f25048a3c8401b802f00520c7c79c8fd926523cd42a48f2f212318ac74f4fd9863e3ce41898f27071a3baa7e9c20502c936466c88f249d0b0dfc03b806d09d203f47ec874b241a201c8eb909102ee3c6c7428f230722513c7958fd31e493a1624982ad0c023a127ecc49101fa56cc04195b11e4e0ab47908f23048a46c41ca8fd91e3542462748e4301fa17e4248888100124d1a82ad59b1e493fee0aa81e5030e3c7a7ecc0fd0652123c012807309d20dfc1c88397071e0a6c79585f903e2423c7968fd91e4256c43a588070eea220400a81549fb307c46b08e5300c609bc08982f304323c927e9c1f11d693eb61949449053e39bc7904f91821e4aba7c6c4e7085212f27bcc3151eef1a947934f45890e126423f84331e593b0e7618f269e8717e4789cf33065e3c9404783291e4e0cdc79c8069062203ac073810309da1db43b287f30f061a4c33287231e623cd42e3856b0b063c74a0781969e0b07c403483831e0a47ec90587a900260a4a782c00d001e472a780c3351ade3c8a1a1c4f306853bee1578ace9c13))) (q (ReplayFast.packedGroup 6 0x3c9c7608e42825b058c79941298c4a18b436b40c3862200cc061829907463ce41c68f2f0252030c0668113002235841bf836f098217e430c869f0ada3cdc096852b1e36171c79a92fb0efe20446dc848f1e651306061831100660a6a1d1c0c3062200cc14c832507463caa1cfc03521210e36061839f071a030c01a832521223ce21d1cd8f01850e7e061831100660a62094c0c3062200cc14c80c302523ce4192838c82b70e7c0ad412981860c4408980330982140c28284ff1e663cbc79a8f310f160a841bf8e4902523c6c2a492fb073f453ca9041298066030c188878b05423584094812d07460e7c79594ff1cf139262488d6a8f1713042818f2f09fe3cc421785051e6a3ccc06180cd022600d400f8027005a35842fc86191e6e123c23888090f0643c47b7856d02623c7239acf7d1e3513060168311004e030c01a801f0066358487884c1053615b6311953c898300d4061831102260044096852b02623c6c2688f1d1e621a8c2fc862b1e5e395425fc5c71e69031ea7d8d5307a9030e1888027005a00cc0088f23062a0c6c7938f250186031c94982d6818f3c8c18d8f2506423cac1e480c306463ce400880c71e6a15b429585c6818f3c8c18d8f2506463ce43388f310cba0c8479583c91e3a033408985711ede1e2c41084be81873c8c1918f3909fe3cc42818f2f085e141479a802706363c9418a8f2706423cac06680c70186044c01a801f005a43c41e483bb1e3a15c47b787850f162084260865d1cd63c8411b8735008235aa3c3c1f50f0e0e4c7954dc780ce13ac0b1884f104622ca6d4c4ed1e6236a433284291b8d094601b84852b323a7c24084e50a023cc479c80911d123c8c1268f250cca094425584a31c863cb42148dc7116509461268f25063e09147908f3502c63cdc2548e430566010412881f303ea3c6c7248f2a9d1302442808f35090e13940b1823500d60c8c7448f370f5e390c0c18f1f1d1b07a476747af8bfe0c8c156828d0f5e20ac7464e89890e12ac2518e431e5a10a402188b31f7e209415288191e4212f41238d838cca3c92017c0330022373c27681630bf201a4744802f1e46093430f8f251e6e023c18f876b109e213441186930cca3cc46c1850c805f3a240b18235005e00441918e9b011e02447928f31064e091c27d8f211d82390c152828d23ae1d2c9314e9b864601a42768163046a00448fd87a905260e0c7948f2b06561ce2744c02f005207cc0f281f11e6a3c7c79585011ea539e618e8f24802b07c4906806902c63ad4792874b100e003400a884f06423c8c6b38e43289e17e431588811e5d1e9e0f8806902c639dc21b874b241a201c3ba8155001a00546ff8f3904da3cbc27488811d6a17e43d3443782c635847d18f2d086e01f4243849109363cbc79b861f090139de0f8806902c6000c004800500820554790877f23d6512440885f911023cbc3158f391bff13b419291fa82e33cac0f88f1b03ce05c478f4513890e058c2894da982c64adc798488f8a0600441968ec1003a00944478f3681031ebc8eb88110e9611c400480809b2336446d1c1f303d23c6c0b98f1e9b2312440b184f700da0c7c04780cf109e1db48a6874b102236446d186071e4651247558f2106fe010403f8fad1e36152452392fa9b47023c18f84f700da058c3b68811109e1d2c2488e889b2301b40b1876d1022213c3a584910bf23a22102c08f05b646ea0fcd319087610cc26e40119ad6004479982051e5e03a424b8da2817f12a48a0401180223c8c79980bf09d63cd41048f2b040e3c6c101940f02c64da4989877e817f35ac799816300223c8c05f808d0006003478e81ff04023c6c7958e7926d102fe0fc8f1f1e66058c0088f23017e3cdc1568d911e6a020c6bfc755105622ba05fc0111e4635fc79c8f791afe3ce47998163017e004479181e10ec60aa47bb4d7f9e66058c1028f2f00223c8c03581e101d20c8c8fd920d1f463cb41a4c433261907e6799816300223c8c0f081f903ee07ec1a48f1a91533c9c70e8f3682c703f40808162817f17e41028f2f017e390c6bf84ab094a3cdc79688a9040a3cbcacc8f3300223c8c03581e101ce3cc4214850b104e209441188051032213c48984bd06360c54790865d1e4a3c9c12382f305ad35fe1028f2f01d2120a05fc5f9040a3cbc79980111e4601ac0f080bf1afe35dc7988091232d02fe0088f2306420a241408f2b1b5202fa6bfc5f9040a3cbc0088f2303c2129c2508f371e5a0ab40219273115302446bf42059e660044791806b03c222a478d820503fe081c0fc8f2b1e3a3cd478f8321011a04046ff8e4309223b3a737c07d001211c26ffc8a91bfd3716244932491533ccc27480111e4607844548f1f020237142a48f350412080c1a4cf2b1e3a503c19083830691371679988a91e3e13a4080888d1ad522a679984e900223c8c0c181f703fa07ec7218f1d1e6a3cac07e8549115136a68e380829b4740a47964d9180223c8c0f0820704123c6caad8f2a9aff5664798425189360942239c0ff01f6058e6d48f1e81b703ecad340bf840a08046bf8f1a802335ac06d80bf03f23c7c07c8067040e3cd41028f2b0022078403d920d02c6566c7928eb5088313ac79941639b4602fa06dc0bf01ce038406d8d610082010c7908f2d048a0a6c14c8701073a058c72940bf9ace) (q (ReplayFast.packedGroup 6 0x2f479787a1005a030479381f9004e0044239836f01da1e8c78d81eb011a01a406181130eca1e0c0cb856b255108b60c48e42818308b479c80c11e461e8c78d81eb011a02f479780c3022604b479984e91e5250e439d8f3506fe0e0c7738f2a86df08b479c87a31e3607ac04680bd1e5e01a406184e509fe14143b68f311e6a3ccc408842f0a92392423741f988e608b479c80c11e461e8c78d81eb017a3cbc0618113002203ac19c83331e563c941c1878903f2065c27a856b097d08b60608f23017a3cbc255836f01823c8c3d18f1b06563cac1c1812d04590dbe09680bd1e5e0304791836f095735c4793436f8f463c6c0608f23045a3ca41c18f2b06de0fbe0088738845b02f41168f2e86df02f479784f70f463c6c0f5808d0186044c1bf812d0e75030601980c106de11cc45e8f2686df0634060836f00663bcc0fc436f817a3cbc3d18027005a00cc00884e509ee13d479c8f35066e0a84076836f026614ac95440cf9b1e0a62060c12d01823cdc3098619019e02f47978f39045b13dc0fcc7a31e3602340f581318226030c39d40cf817a3cbc79c84f70f463c6c0f5808d00d2030c0898035006600441bf85b11e4e11cc14c959b0eca03ac3c181970ad619dc2688f311ede12fa060c0bd1e5e1e843d180bd031a18ec0608337025a188c78d81eb011a3cbc03480c3022600d400f8027005a00cc0088d61019e45341f792fb1e6a14142e3852b29320a62060d547013a18bc3688132817b07e472185130bf204c43d18f1b018600d4013802d045a3c8c1c18f2b018202f40f981e503d63cd478f8f1d0a020f247a98f251e4e08f4154828d23ae1d2c3c540c18f463c6c098822d1e463ca41c18f2b03f2390c06085130bf20dfc061801109561894345c7391e4d18960fc8e430182144c2fc80c3006a11cc15486250a0611f424388a70ec5189606184730182144c2fc81f91c860aa46b98f250f463c6c09883831e563ce448d808d12fd12ae19583311e4e3c9423982a91ae508b6098837f0066489cacd82991e4e3c9419a8473045a3caa0fcc5130bf204c41bf87a31e3600cc0c18f1f03ca12ac0fc8f2a895718943d18f1b03063c7c0f280c10a26009c016801108f212ac7648f331e6e03b40b1833906560cd479c8f2714023c8a312c035003e36fa1cfc0d908f903061cf80c11e550e7e06585130bf204c41bf87a31e3600cc0fcc3831e463c4c14c40c18182390c2728027005a00440fc80ed06721fc20fccec903f23ccc2758f3481830304272851302620dfc01680330022189406b839f1e6e0ad41568f27251a3c8a312c2991e460ab479b839f8c2e1fc2060c39f0182139401a878a873f01dc272851302620dfc3d18f1b0e96475c79984ed09d63a0479c8f35073e185c7918f3707060ab43128f2b1e523b9c08846258a2617e409887a31e36009c008838323fa3caca0a8f248a2700d428984848b6b058c286458187923c92289cf3302c61e8c78d806909ca140479a81f3018613ec7988091109e1d2c01a8481094212a47968fa31c8504c609885011e6a1e8c78d84e503e63ccc0b18113018613ec79880910e7504c601a813108f9123eab78f36873f13b41cf8f38826304c43bf882b0a263cca1a1c07f000e0a2a098c4870f463c6c2c08f2b0b6a02f406581e502623c7c79381831c860d0c79182a91e66030c01a84850bf2123a1a1c335068516d63d18f1b022605522c0c7a31e36044c0f88154855718ac35641318f463c6c03480c3006a04c4194832b064e3c8c7958f2503e2023c155812d23f504c63d18f1b0186044c01a8027005a00446b080ed1d8203bc0878f331c863c7c0f281550e76453404680030ea23c7403e812f0262121c24d914b1e6d0d0e0168027002203b43d18f1b006635840f981e503d63cd478f8f1d0b0204bc094829a845b023c3d18f1b0186044c01981f1045a3c9c1a18f23065216c439d8b491e7218ac14d45b186520fbe01990d886870fbc3d18f1b070608f41168f2703e2023c03480c3006a00b415587bb23f60b1432e868b1e720cb444786a31c86185c79b838d0f5908b63d18f1b03e2023c03480c3006a0d0c798822d1e460e0c1f782ab23f6139c799422d845a0fbe280850304163cd2116cd61045a3c740978131025239aa1a1c22d1e3a04c409780351ac213ec1a18e551e450d0e27d822d1e3a1e8c78d81f1011e01a40618113006a08f41c182ab0f761fb48fd82c505820fbc32e83411a8246f479a87ab0b6a4534a6942ab8f524bc4738422d8f463c6c0f883e3057e01a408980351cf2065c2b58e9b0c4a3c8c11e822d1e62456432e91f51f4a0aa41558e891c863cdc2558dba845b044c3d18f1b03e239e40cb80c3011e15ac74d86251e460e0c2d88f3500d200d424285f9068639c479c87ab045a1fbc9bc8f1e9d37140427d8f350ae23cc2312c0c30f463c6c0f88069057e3b0ca21884d006a3a6c79c8e6b0bf21894a098f310cca1a4a779c37f05393b0e01a84e51d123a6e31584849d13139479c84f32ace3cc273cc7a31e3607c4047806901861dec06787891e46139401a84850c561fc65a48f388f131e243f887bf0f0a1ea411e83831e320a2c1a092d69cd700d42424e55825212123c5c083090e11f2316cf310bf25662260cdb31e06390a247c50d25c20a421d1c4fd1e610e3600882ab055a) (ReplayFast.packedGroup 6 0x3cb46b38e431b46371a04ec07501da00c423f407f8bf20272017cd671c8600bc2fc807f0a1102766b381831c8501fe0178025002217fc3008f391e5e0cb4972402f9ace390c01780731e460ab4490802f00fe1c0403a80730c76207c03883ab1e5e359c7218e851e6501fe794802f00fe038c1f7407f9ace390c0398f23055a01c40968f2b0642033a017c0251ace390c01680111ac200bc15682b31e463c84794928d236209141cb84e5071e04b47298f2d00fe423c797407f89f61372017c39d1e72009431d8d671c86004425f802f1e4618cc260929501da3c94096832b011e47f479587a923ae1d2c0418d671c8612647968ee116923e2479a402f897e0e7479c80250c760044946802f1e5e02747998d671c86124c012802d1ac2058c03f8f21236209143808e531e5a094402188110eaa36da017c4e5005a11ec79985130076452414a802e8a27359c7218f330936058ca7a44bf9ace390c25f850983063c8a23ad1a3053501fe6b38e4309260104272802d00224e1c03f8f310e9613f44038f3508ea36e47208ed6897f0e7479c8d671c86004419184c1252a3c9409691fd23ae1d2c2848f2f09ee12fa284cd671c863d142d844c18646359c72184e5025a12fc797850109f63ccc79a8f310936227c3d781ef03ea08f478e85811e5512fe2498730873b00946b38e4300220cb479980ed02c6126c28184ff1e5e3cc493b88110eaa0e74260938700823c84a2484bf1e4513066b38e43055a0acc79194491e410e760128f331ace390c27f8f310a063cbc93b88110eaa141479a849b02c612fc791862900fa359c721802d1ac2001402180411e5a3c848d882451ca60dfc1ce8734897f359c72182ad010511de18c91fa868713fc1968ec084a313a424492e8840b3cbc79182511e4208146b78f3884a30c54036816309ca036401680111ade3ce427f85051e623cd4048842f1c92368cacb876b109e47ec30091c10e9647e479b846f1dae0dfc1a193651c85081618a833b09fe3cc42828f351c9202440b184e51ace390c0208df924e607a478f416f86763ce42828f3500da058c2728245049a3c84792831302de0812116cf2708e6140c27d8f391e620a6c122824d1e423c9415887d0841707cc0fa8e0882af09440ab41f99dc207e498e8f2d2b32129c0218f311e6e060c79382b5024107e6243849b1e6e187c98e41839d563ccc0a9cf2902630dfc1ca8391072e0e3c78d87a71e55044e1548473241a020a067cf1b03e2225a061c4330a11030619480ce817b07a4a1b40bb871e3ca2016c0bd1e5e1e84799802d02263c7a016c153025a02f479781831b66390c01688110eaa020a016c0bd1e5e082c7918db3005a009c0988f3901763cd48498f2702a6060c7218e7f0bf21e8c78d80c300d20304096847725fe54842378f31002e1f5a0a9c1311e72082c79180bb1e6a009c01681131e3e060c8498e4305523c9a089c1311e7211dc09680c10f463c6c061811303ca47a2098c0bb1e6a04c409680c1017a3cbc3d18f1b0186044c016801102a63c9c79981f91e3e07944468e431d8213f4798809123d107e60fc813101763cd401381531e4e3ccc06087a31e36082c791812d018602f479786071e0a3cac0168183285610546d98e4309fa3d847b482a51e62203c790884d05e6360c34941f99e6602f4797820b1e46181c09680c10f463c6c06181f903ca3c7c0c184c082a702f4797820b1ae23c8a098c0c104163c8c05e8f2f0f463c6c061812d02623ce43038f051e560cac7938f011e6504c6060820b1e461e8c78d80c302260ce41998f2b1e4a07c41c192a0818304b405e8f2f0f463c6c1058f2301763cd40608f1d022604c40f281531e3e060c2e584ab1c860dbc79c8f310c0e10bc7998881101a45347fd8f288263082c79180bd1e5e144c795813106560ce47938d711e7104c625f87a31e36082c79181311e520dfc2898f2b017a3cbc03480c3002247ec90686230c4a1a2c154822c8c4b082c79180c11e3a030c6b985808c470a0c23585b1810635aa289c7a31e36082c7918383026304c43d18f1b0186044c39d84bf81763cd40608f1d004e00b400880911e6213f42c192a901d904c605d8f3501823c7400880eb02620244798832f8b06171a098c7a302623c6a105c20b065e3c9404780c306523c9c23987a31e3601a419a8f2b03e2213c3cc84bf1e3e100c0f88216897f082c1978f25011e030c1948f2708e61e8c78d8069066a3cac0f8876d10420cdc79c80eb01763cd40608f1d017a3cbc2e5836f226e3cc42b588aa841735ac3d18f1b1e6604b406181130066082c3b381f11e5600cc06744ab8a0a4b021b7c4fd2be9082e05e8f2f0922000c9a340bb806602ec791820b066a436410587a31e3607cc05e8f2f0a92030478e80c3022604b4905808f0b01082e0968f2b017a3cbc08987a31e360dbc0f985490186482c23b820a86df02ec791837f0f463c6c0f98033053a3d0c14c40bb817a3cbc2558f390c0e1e8c78d854901823c74061836f011e02ec7928f0507923caa1b7c12d06dd12ae3d18f1b03e602f479785490186044c09691e908ef030478e8035011e02447928f3109fe19c40d384d086df1e8c78d80c303e602f47978549022647a20fcd3912b2a11da060c0bd1e5e1e8c78d80c3011a0304793847303f23cd427a943883f3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x475c1458291000e17e4acc92f71e62027479641139e6602ec7978d671c8600bc03f8f23055211cc0ab80831e5a121c98240cf9e66033c05d8f2f005e01fc79183151ace390c154847302263cb4021849724e6229c048862c8227056c7928097019e02ec7978075005e01fc79183151ace390c154847300ce0044219811323f6024479884fb01da0ccc79c812d0bf2229c0b1c487228104b605d8f2f01223cc427d807f1e464d4c0dc85ff1e6d044e05d8f2f022611f408980bb1e5e13ec7988091090217e4096415b9e66033c05d8f2f005e01fc79183151ace390c154847300ce023c11e8d73288647ec2fc87bf241a055c7968433022635dca788f311e72199416241139ace390c017807f1e46121c08941578086125c6db412d819e00bc03f8f23062a359c72182a908e6019c85240cf9e66110479a802f00fe3c8c18a84731ace390c15487a3019e3cac05d8f2f00ea13b42738f391e62026499440bb9e661184017807f1e460c546b38e43055211cc0088d65040a12442748f3901763c9404b833301da01c478d8157117e04b20abc1f102ae3caa05dc07f1e46359c721802f05520c54274847309221cc42fc8d651e721184102823d01763caca5c81130cba1eec1624157805a00446b081eb03e6079478e8f351e3e0ef438f81c7026315ec0d4412d80ce497205dc07f1e4608f404784e91ace390c248802f062a0aa4239806724ba359c7218491005e01fc7918315055211cc73e81f105fd01fe017807f066e484a03fcf3300e600bc19d8d671c86004403f8f37004a0ad424d80ed017608b4797834d1e7205bc28284ff05423cd4798837f041639042a4815b2a4200144088755024102ee79b802f067602ec1558f2e817717e46b38e43093600bc239834d1e7213fc798927710221d54ad9407f805e359c72180111ac201fc79784e9017617e430c861d0c263ce418c812d02620abc7908f29102e476c76a83950d263cac1c78f1b0cba1c8c36b81f11e6a1cf479884fd0afe49d2098c4731ace390c090803b001201044408f21101e09143ea92a304e504b62748d671c8612442399344817701fc797802f0676359c721801128823c8402082af02421d4c3ea8dfd053605bca63407f8c3e055a017cd671c863c9c0178f37017601fc791861f030501fe7998f27017601d400883a300fe13b42738f391e620cb404c80ec80ff3c9c0178f371c3a3c9c03f812d1e4a0c6c79981631ace390c0338171011e47ec3d48e7106fe0e8c05d8075005a004413c8f31013203b419581311e5509e6793807f025a3c9418d8f3302c6359c721806704f205c61d1812d1e4a08f47948f27017601d403f802f1e6e004406581710656104c07686a506be026479c82d91e6219943e043a3825a3c9418d8d671c863ca479981631e4e02ec03f806709ca140427d85031e6a3cc479c82790f0e07cc78d42798cca023ca40412d9ace390c13c8f29054a3c8479981631e4e02ec03a806700224a540968e630a0213ec281841908263cb479a8f311e723c7c795849701220c8c0f38ece84f33ccc0b18f27017601d403f80111e520fbc94a83a309ca140427d85031e423cd47988f39046e0244a7c8323238211fc13c43ef9e523ccc0b18f27017601d403f802f1e6e359c721806700223c94047831b23fa1ea48e0847b07de03b427285010ed63cd423fc78729ba3c6a1f7cf25013224941f78f3088f73c9404781631ace390c033832d06563ce479581711bfd0fbe30886170cfa3ce4332892687473ccc79380bb00ea359c7218011252a398c27d8f2d1e620e76021809c81773cbc03f8d671c863ccc0b1849109d202ec23f8f3085ff0dfc3dc8f1a82630e0c6e740bb8176004404c928d1e463cbc6b38e43005e3cdc3528f391e660c8c23d82a51e423584098871f05fe09c2098cd671c8613a40b1807f09a6423c796412d864e543a05dcf2f00fe00bc79b8d671c863584272812d0e3a04c41f786a51e723ccc1ce8f23118239d41d1861d09323cc427e8f351b223c946ce80bb0dad12666b38e430922058c23fc5c124ed0e7616c84e51ace390c191847b054a3c841798f251b2208f41ce447b9ace390c0b18d6287df0d6409843a3ab3646c41864131805e01fc79b86a51e72359c7218f330922058c7b084e500ce0e8c79182711e423ca420c84131e3e3cac09881e72b363c94ad8920d1d690e8e6b38e4306463ca420c84131e3e3cac0f3873d1e6213f48ab412d9e5e35841d1812d1ec10e8e16c802f00fe139479b8d671c8635843528f391e661c7c17a82ff1e4a3c8411c8d91073b1f0479a8665074504b69a58f28824312446db409d892e048203fcf33005e3cdc04e86a51e7201fc79186071e5e17e40968d771e6213cc04880750646359c72180670022058c1ce8327252a0d7c28082f31e6a3c8415280411b46477a1cec163005e3cdc3528f3900fe3c8c3038f2f0bf204b46bb8f311ace390c792839d23563cb21cec4f3073904b603f8f23005e3cdc3528f390646128c7998f2d025a004403a92951e4a17e4acc8f3309da058c6b38e431e620e762148665097a206c9068fa2813b01fc79185f9005e3cdc00886a506aa3ce479983230c0e3cbc03a809d090e128c796812d252a03b479280991b5104b628084fb1e6a3cc4048812c813b004404e85011e6a377c6cf412d8946) (q (ReplayFast.packedGroup 6 0x9ce34a936284df1a64991424f8df6192c49f424d88ba14fa11cc695269908b6a4485f28417165c54a4205813213f4a1441f987ae10720e3c6cd0daa0ea20c1c3df27a905c61ac841a82df0b9c965837682b7147499b4153a28a2ed20a8c6571379044e1f3924681a708242e240cf859e19ea065c0390bc60b54064c4cd0cf5030655f859719f102ee9248cf8813b16a4059845d09c101fe36f8790805f1b4c36583a6805b13ac0fa884e802b03fc23b401187be107a007c10126a1003602e94da8013131c9ba4005801e0dfc0088f230f463c6c002802f001246c47908fd920a900266b380090019003e6b38009005e04440088f23000a1e8c78d802f002a3cac0078f251fb23c8412280c0801f005479580111e46003c3d18f1b1ace390c01780ef049a0f2478e926d0076010479082f304dd00560178f3300223c8c00787a31e36359c7218005019a032407783251cee3ce403d874b002a552a008c0111e51004e38783b8802300141908f2b062a3c9c209831b1e4a0c8c79c802f1e66003c3d18f1b1ace390c07780d700220f2478e86a51e6e0ffc24d837f24ce020a007c005005e036406b80d1001e3c8c18a8323071a22a2007c005019a359c721800f1e560c5c7938f3302a601fa007c005019a003a004c005005e043c79383171e560c4c79283191e720c5479180cd0f463c6c6b38e4300123cbc009874b1da215242558f34802700bc0878f2700123cbc00283171e560c547918df11d95002600283171e560c4c79283191e720c547918d8f2219001601780051d62359c004800d822200ba004c00d000a1e8479780cb0f463c6c01780ef01b2035c0688d671c862d247998f3909d6139c0048f351e623c8c21d8f291dce3cac009955a801b00143d08f2f01961e8c78d802f01de036406b80d11ace390c1bf800d1e463ccc27684e71e723cc421d87ad00270e349858f36801b3ccc004c7a11e5e359c72184eb09da3cd479c862b03f1001600680091e460014007cd8f0f463c6c01780ef01ae359c7218299053e46cc79082af05663c9c79b810f0c3e3ccc78f8f2f02a22232002c00501761d2c3db87a31e3607ac78e800d00123c8c4fa800f1e4e0f247928ecb04723b6a002c00d00123c8c4fa87a31e3600bc0778d671c86019c8ef800500821cec790837f00590026004802f01de004c79380cf080257bc004802f01de359c721807b0176000c04e40cf80263c9c004800d0f463c6c0178d671c8627d404e81eb03e6079478e8f351e3e4e0c05d874b0eaa475c41580cf1e5e359479c8f0b06fe46f42c040cf805e1e8c78d81e51e3e4e0c2da802f0f463c6c0f28f1f270607cc79a8d671c86125c7708f2c817700bc3d18f1b03ca3c7c9c181f31e6a03bc6b38e431f46020c7968db31dc23cba04ec0131e4e00243d18f1b005e03bc06c8d671c86019c42791fb23be43b43a587a9000e020c146848708d617e42418f2e8027002400689f5001f1e8c78d802f021e3c7c0f28f3301de03646b38e4300ce213c8ef874b0086003c0414009801a1e8c78d802f01de036406b80d11ace390c03382a9071a3c9c79b810f1e663c7c0f289f5109e47ec3a591f91f46004c7968009000a1cec141888106923cba009c02f01de03646b38e431f4601f4007cf2d092240a4797400d8f463c6c01780ef01b2359c72180671e5607c40078f271e66003479183832ab60ab4ab58f3700263c82006c7a31e36359c721802f001e3c9c0878f1f001a3cac8d88f211dd601fe6b38e4323623c84020802f03061e8c78d8f3303e203bc03382b3244e566c79b824f1e4a187475a920d086d003e0068d671c86003c15782a9013a3c841228f22801f00bc0778d671c861e8c78d8f2b03e2003caad8f22801f00346b38e43001e0104790802d848a00bc06b8298801f1e8c78d8f2b03e2359c7218067005e03bc8ef800d1e561e8c78d802f01ae023c001800f1e4a00b47908247013a01fc3a591d701763b5479140bb87060a2a04ec02f01ae359c72182a905323c8a03fc02f01de359c03d8e42805b00343d18f1b1e56359c72182af005a3c8c1c18904805b1cdc006cf2b00fe3c8c05d80cf1e5a3ccc016808f1e4a09340488f31005e034cabb8f21001a0dfc3d18f1b03e203bc6b38e43013a044c793412d8b960dba089c155238e569a067c0bb001a000c1bf87a31e3607c401780ef1ace390c7998497289601f205dc7a31e3607c401780ef01ae359c7218067109e47ec3a591f91e66027405d8f271e5a055c9bb82af1e6e3c84a7794411e5e17e412840bb8f463c6c0f88d671c86019c01780ef109e1d2c06c80d301a200b46b0809d1e4e0444794838f072e02ec7908041055e37c49398f2f0936123a05dc2451ca502766b381531c8501fe1bf87a31e363cac0f8802f01de03646b38e4300ce556cab582ad05523c8479b8f271e66004e03f884f23f61cec3a587a9000a004c7d1807d05263cb424885f926a63cba03fc02f1e661e8c78d80ef1ace390c047800d1e4a0554731914d1e5a1d447d1402f81763cbc067802f0a02368c79a402f81763cbc6b38e43005e01fc79182a9019e027478d81f11e56004403a94151e4a0c5423981130e961d4c8eb87d523fa0d2c6d285f905b23c848d48484813b3ccc05d8f2f005e01fc79183151ace390c154802d002205941bf81130e96) (ReplayFast.packedGroup 6 0x52541b0836307b6067c4c081dd07a617bc05b959105ad2fae038807317d60e941f1820d1322038489d8019276e26da5f5c20d01c244ec00c8991130240ec880889d0ffa235c206825906762fea4d0c55907d51c462cb8a2481c301cc03880e10bde268435840e19322038c070871117d60ffc603865507ce006403989c727be242a608c5db0c71301e5f58f8297f701cc037949e97d71964388cbeb01c603841ff899100ea01cc00c898107ce2fec38886fd21a2271a5fdc07300e23fd25f5c56107d52edeaa186d1279926464c88b678ac60faa113c2271b012d2636a893f15e70b541e94a9587961b5a535ca6b152a34dc3268cdc952b191c3208cda94d72c8c5a8863f16a5285631d89e494034cc41bc86bf195124962e9864d124927d632090fa931b28542ba490d997257a2484c909121925fe55885af155112967849141094a13724bcc0952085242648481b3035a3cfa45fc8bf182903d607a8f7302063db207ac0f501ee4302211c71b0845129602b84a5010e0e7e21984a5073d256e4ad850e92ef022c0488f4892eb0f641e6497389ce142c4add2310145150e87a854292b31b5c49fc52b0a5200e2099c6d10265249e21a862c843307c410c492590ae204c43185f3093e0a94306431b819e13fc9d542c380b609d211ec23d06360b0a44fc7912a82227a490c5e3059a19da48dc3d9059e0c2a470c0971dc5230e046926e817b139c08080bd232923062488e7e90f3174c1328878917f16bc60548bd8dca4bba455c3d7079922a688091072195014e0378053216d229e28286aa8e631154398489f807e03e403d489b811e0c4c8fd48978b461abc447c4df0212221a446c6830682098c150488789be084c26d4883a92e2f1c3408d38910313349ba48798c8217ca289c513080d20f636e89589043122c15e47a59cc247bc3d2481f8db63e1240dc6eb0c8a1c1240bc8e1080d203e407864b0c9e31e2407c95b16251f0638183b8866b04e43e041c7838e0cd42f7480d80c64b7a2eec0f1262904ce09985dc8b031b4c2c047f5990a165c54347f1a0363ffc8098fd1110e3a523f7ccf30cfe33da3f6d0cf1949152e08a854a86430c8418e908a8faf51b41bd454f82563f4a06fc3710aba01d423e80df028611f406f86d500ea0934878414b8a3a16bc2a741438286052c01c47d183c64ed23e0c59313191efe047950c8f7703ecad947b98b2e4ec20f6c1ed1f5d1ede15494348f5f13bca9f47ad89d237121a1c09906851eae2d392e68f4f1664b0547a381e2568a0ebc35903ad1e8601e95bc8f2306b4a2e478b8b46533a3c4c08b1e811e1e03795628eff1b7c941476b8dbe220a3b3c3db2a591d8e33f8fea8e73139487447378cfe4f8a39ac6831dbd1cc62ce94aa8e3b0f74a6847078c924a02345c0a920a519f68a084de8ccb0f5c894464384e209d412394f28c67017c8c841eb83d656ba098c2030246072c098462d8b0644fa301c3330ce24e822f7c6cd1cf516e6a9a90de80f301e461045518fd20e1a236c655076e529a1c1c683228e3ab21b7c3df06dd0aee7569051246d095e14a82568527450426d425b8ba64f3a11dc20d067646b2072c84d0d2501e62b28c2f00f255741128c1114d601e42d1955d0ab2301c2cb80e509be136c02e8107088a02e48af93b9106a014444d904f0d5d01e632185ef185e18cc353863b0c5a224441c910511321ecc44986ab06761b6c2d68af3047619942dd8c1918221474374919d0a9e154427b807884772bcc32185ef185e18cc353863b0c5a224441c910511321ecc44986ab06761b6c2d684e50b72304460c86ed0a3a46742a7855100f307c431d897312ee01e461586030c0e11b444282bb056e04741c0804104761ccc3bb815480f307c4192863b12e625dc2fc86570d262fec61388790fe61ea43b68079057a0aec12d83830525199657985ef185e18cc353863b0c5a22743fe88930f8a1aac4ba897922da4a4c5f58b67246e309c11f8fc3296a06dc53546438bde30bc31986a70c7649f2319c5ef185e16b4317c687088d17be2d68c110aae15846038bfb0bde195435386870c5e18cc416907d184d18ce37993e08c5f155c60386e30b2e462c53545ef9822155c60385170ac22fec2d68c2b0dee11ac8c9883b107a214c41788630c5e1a9c613863b0ba6113483e87150bdd18be615856117f61a1c61385d30c7e1822316cebd182105c61ee81708c4b117c02e91388c4707a40f395528c231b7436f8cb68b83574c35745b580c255d22d8c2d504ad16a62b28b948b030ea41d5833508e915ee36f93c08a2746341c345098dde134e36d87068983099424c44bf90c24f3a255c82f0dc22edc44244998dc2222c38b88570fc61262251c68304d2214c3ed8499abca17c2247c0c90da25642242d16d002111fe966867a88f7415c83583831fbd110601b8630887b082421e84410a0a067c2e3447789d22232239c1e5042911061ed81da887b167c2d28e72886f19fc62e43ef8c32190a1dec63d0dd648221d1c6f710722174a234397887a11f21c7c59720590e3602e931e86df0ec4a30434d855e4b4a1a4c4f128390cb60ed805903b10bfe03388c2858b4a94a5c83cc856b048c0d442b3887a1202116c265045a0df2155c5e301910a869f485f085330b3c72242918b4e4bf2145c67f27b509e60b0836b0fe9))) (q (ReplayFast.packedGroup 6 0x316a744c41b083a08744dd4e8582f6060420e4e819742164c5d94e7f815e137a73ec22103bd38267048c009cf716ec2e74e79a66a44e273bc0d901d208ca6c0c6a71b02225a73ac6e90d4e1abc343833b0e4a4e648d64d818d0e53222bdc1390af5335e3418888993f009431d86a70d5e09bc02894de818f031c3838563018e23d6a2b8b450c8a34aa383c70711ea1c1c66b8b1e87f32e446628b1b10f63302063c0c70c76327c1fc8d80993f1c0406383b10c76279409483d7193d39aeae88b289b0348e4012863b13761aba62ed54f01d92cd633f8adc9553035498148c98dca148c36b423b966a192c68440c7847615740634767a0963472317c0250c76272c35744798dca26cc62e40c78c76031c2d6862f0d4d031e73c80c6852f176c34a9542852b1a6c3f540c79cee0a5414b823b004a0dac0638767005611e473547678c7604a20d0c5870e321b5a063c36b1cee0a5414b823b0c761d9c06381298d2a1a9a063c6e90ac61c24012863b0056031c73d84791192115422d8039034204a455448c989ba4e2c1e694d50d5d04a64489105004a18ec0769103010a04a422288c9279239d2094c4db096a1c640944aa9955233842048c0a88f31a6c23c85068ecf158c38080250c761644496949d1cf6360434a890301da1a2c3b34e7b805648d40de4e7987c618ec73c4e778c7639dc1f18e798d4e1a1c8844e778e020daca604e75a3065512731c3fb07fa03b211dc36b047539562198e5c84771fac343823b1caa1b9438084472212398c1f185230ada5302739c5c504061632735c02b018e069472b80ec9cc7367c72dc64f0c922d1272bc59d1eba161c054893e9cab1c0c2b4823b8fd61a1c22385ad0dd2203c31d86af04765572161c30705860c2a1c6c4db071a137a729c05123a124de49b80789c9331c43248c869c8b42cc5f34e4382e6173a720cbef0c92300a70ecc910c9231ca704c59714c937f637686d90bce23226fcc36b07e240bc47b41f987e207e26f8c59720f5377e2cb85931565373e14a95389b8f0fe40764dc58a2e04e43ebc7d70a6d36fe2cb8ab89b730f64ab04db7a196446c4fe4ae3aa2e48d478a806315c536ce5f7859317e536a60db82f09b4b4ef45cb4da38d0e5382196ca4d0b2a2e4a00cc891220a224c43587db033e167c4d583db1e1a16b49e58ef91dfa1b5415f84b728464e5c8b281fb16920cb409a8019290e01e24c0c981196929a633f8a689b3f33242d78cbe9b3b0834aae4d9187c2363e05b85ab03b5360e2d6955c9497566c5254cb384560042548c22503b1082e1058a910b2e165465946a18d3e1a840764d818d3e53ac27d9374932326449ba4d7386ba1aaa6b8c26316c935be1b183bc9ad70f7445e4cd78c8a335a6b3c85110d219a26b2c0d7225d358e130826317ed35066a08ae493db4b44a438259026a27b26b0c445101643ca6a0c269159d27b69f689ed2a2d34e688a807899bb0f8491d4b49840246024fac2631d5a0d0442d87b513e9006600c8b488a8700642a148e1803223824bcc01912f1256600c8958927f006449f4133803204ca319c0190c65050e00c81428ccb006433245c18032170223fc01908fd081600c8204997300649d9448580321212137c01904dd003600c800c99630064abb4ca98032584262ec019293130be00c960c985700648e44c278032557a610c01921251d9e00c8766844300641104c198032536a1f9c01907e5304600c8f0e980f006496d4bfb803243c25f5c0191cad2e6600c929496cf0064a154b21803250524e6c0191ea5272e00c9292938f00649c649c380324ca24ddc01922d926de00c913c81db00640764039803200e24d9c01921e9268642f93ce9323450431c49818b2e2a5a385c2650ba60d8c551870a926712dcae1490b8d0619fc5cc420b8b26082a47ac64b0c7a2c8246fc22b2b55231622b845d01951f0600c9591034e4f3426683c908fe19e499480a91eb91dde16788f5019d166e1ed931b16b90fae312916286cb14142e2424f87b64612065c0192b22069c06541dd8dae064600c92cc830730f45f88a93141232c2071c523279903761c8959a8033037400c40e1884e114200dc22f0839006600c83eb0ac64f5a00ccb6722760fac4d08b67003608bc00c89b3136e563c44987db01c23dfc72d81352076060c1f8837906c62602070d58f11261f6c00c801b045e0ec481d898108122ed446f89331386583c877824e80eb0a8c6a3407387be443a038c59b27cd01be1ed95808053046c014406589d211ba014c56b0321006e5b3801a804f0f84183401b8032242c81d87c1004e038c81d83b522760064485837f03ba26444e3881b1126214c3ed837706ca0d9c00c890b0c8a40ec462807500e601c40378065003600a44e1827510f2420475f905d1fc6010c21380e10e661ddc97d4991803201d403995390bb6270c898864b2c1e4eb20eec02701c640ec1da913b0032242c03a80730c76196c38089c32c1e4eb44e586951821038e0ee80192076242c07187c184ca270a071c01903ba260407189cd0f8201cc037890b2a12228419d903b22ee26423e0c70f004d17be2e9822c83bb009c2b383b881c71f04013c3eb0ac6009a070c6070c02393a013cbeb1efe04d4070913b0032038c0398071004e006c014903b134226cc0a68fdb0b22164c4dd89b70dda) (q (ReplayFast.packedGroup 6 0x134a55ed5b51b0527b667b85971579147e37780190e0a224c3ed89ed0a3e01e45ac8b4f174e2b0c504855919f92e9e00c86ef0e0a224c3ed8b8b14ae28242ac8ba6969f0064377870511261f6c11f8b4e96b3147c4f680791a5a00645c58bbe93db147c03c836313da1bbc00c87052b1a224c3ed917b16b204e46fe4b5995861bbc00c870511261f6c03c8a5d9b7e290a29dc6bb0a7527b628f86ef003229743828893113a1f6c3fe89ed00f1297652e8a6b844a158c05b913327da48d421a85b494bb147c6524a179e123b124bbc5d521aa25dc77249db8bae1a249e7480199e6164c68e47ed91e615d48b2831f25391c4668e859515710c7628e831c8a3f1bbc28f80190e0a22743fe8891220a36da36cc23b15c514ce5ac8a5c8a3f29ac3f680190dde1c1444988530fb614cc28f89db17b22f7a299cbe715122824643451f890e1bbc38288930cfe4354388851f17be14cc36c451f8dde4354382889310a63b94027886b11e6175433f88910fca1b6c1b1825f0a120e2c4428a170a62046428f88008e2320bca918a5d17c21c445ef4a6b8ab229aa5acc59517c529ae3f680190dde1c144498a6b17ca00642d38c7d194129ae3fa8ca10db64c5a3f6c0190fda089453586ef0e0a224c42993ed16b129ae09a8a6a97b33dac5ee4a6b8dde006438288930fb629aca43823f17cd29ae37787db10d6521c5358be696b31f6c5ac4bcf803e05923f6c0190dde1c14449886b0fb6214c65087ed0baa52fc772844504b2327c5ec4afb979e583c57d4bc58e0a224c4358a6a969f2d3c5da8bc49bfb33f45978dbf84ca4b426c1cb0115962e2c5704d6383c6473a6b0d13f00550a56154829499b3014438f49db8dde1c1444988531dca19fc448836304ca276c2988b0a96b32d645898b87176a2f9a5accee5159b2b344d3826316b12f665f29349170929ae33f8bd90baa43544bbc259088a327a10fc599043d089e1ee82268e0f1c1c53547ab820648b20a5c6f3029511de07c84768eef0f643bb454f811a25da1cdc39b0a9d149629287aa9953047cac94c6980ce477a48bc067122d0bfe07d82fe85431a0c1504c2f812632a21a6c04106992a8e07f8eba801f07a40074a21944230ba18ec6e11545090e18e8242985743dc6154b79803231a45c58b78993f337450e8ea298fb488444987db10a617546b094be98bb4f9435b88588a631b6c2ea90d50a621cfa602ca770b2a316a5a0d43b18952cd66268f4d14ed285e6408f4d150523d62cb8a828ecf33d42cb8aba8c5f0fcc20e4295862a549a00cca170032035406c862e803300640748a170c76279414a8c9f278e23d435384ff1cf10a5614a80188b1f06942c7858b0daa41a22c7c1a50b1908ee028910e803318ec4ca80190ac6285c012863b0476272c62e423b8fd6285c374870911224414343823b0e4e55142d783e30b5a1d9c01581a51e9e163a57cce9518992a9631e864b1629285e00c8563037a285a0c1c1831895087e10f8e7a881f103c8804a6794ce2dd433f8b7894cf1a043418c68945f017c01c4211980a0842516d45117461a0467e4a178032285c5178a2d0c9629542cb8b34945b28b42cb8ad10aaa2b5a517c019145e192c552910111261f6c5da8a670b2e300c2aa8c1c95cf36fc6794aa5818e29dc2cb8aa50aaa3182517c01915f228bc51f8597165615545a24a2f80325004517859715ce155457643f987f22ca257cc019018e28c42cb8aa50aaa2bfa50bc019140e24dc50b8af90c9629543b48b358aba2e8a57ccb3515b1285e3408683142e2d3c13088d6954b031ca2c8c4c942f031c634864b160909762cb813923310066383825d0ab2006212ec25d199e192c58e464f92162e5c3408cd884bb006412e8e5b05c71b942d093b884bb00642ac81bd0032156450b86491776031c3248c610bf22be460e86ef0c92193c46b82e30db2235c3778aa50e1222743fe88910fca441412e81b51fba328257cc0c70c9231843778709113a1ff44fe8ca0942f25a400c457b8b2e15ea407c7d90fca45821fcc5971479060e2cb8a748033031c374863b07f200640c18c41142a31e4384840f913a1ff475e418387f2006450a85f91d62193c20740198c96192458c83f9101e031c324864b15f21ba431d87091126224444e87db220a1ff40c18a1711523c3400c86871b3e238c02886a8942f192470e8e4518fa145c2ea90f28307192406381831bfa165c6db8a7e901f28541fcc0c707f2203c6208b97163e2fdc6b188d6901f0fe450b85f9018e1ba431d8b410e122244882864f101e06f41128e4117ce360c7864e41837a16941ed8aa5026a4dcc0ec8199004a18ecaae80ad136d203e3848893101e390449b8e9a901f1c2444e87fd11221f9488288930fb6235c552825d141233f45d18e490d0248940da8fdc84bb0d8c5558a5511e22a2412e88a91fba3c344fe916109f203fc2db9502881f103c4074b4198aa2f546268c392b1e10244488a77220a39d46304a178c9e0fe43748ad91d622cac5778b4f166e1a041b19495142e1dfc09a8a3f0b26088ca8a8b4087f31924325890b047e1ba436d8b1907f228d42cb92829d7b22a4343934f13f9103e9df8891220a3c3445484f907ce22743fe87e511261f6c577891d25a24f649278fdd080a07942074eb1818e2c043278c409d373d345334e958b26) (ReplayFast.packedGroup 6 0x25b65b88b7726562dba462c523118a458a2f0c5630b4611240ed85e112da2db634a85db2b861aaca94954316d7131c8e891752a35178622481db0e0a224c448889d220a1ff42f0820b1f862b6e5b58db716f9178626691630c4a17842948eca92db11240ed8adb0e0a2db444991711ae620bc7e186a70d5e1a1c19d8e4f0b5a557410691ad12d935ce381865a95b71c0c7714449889218ec4f2896908922b6c22480190c7613342ce86af06ba221a56dc0190c9618ec0948ad90fda2b6a2bac6870ae91426704850917a5318e2ce89b1019d2ef62ce84cd22fe1b1c36285872712550c1018e7f04dd299e7c783dd0b461c7c36486c516ad18be56a862e863b2ef45b98bab063a2eca317c6dd10ed112691084490c5e0f745338898957b0f74533c3591d79297616380ec8893299c224807914ba488444987db18c628246df8969165d299e31793a30d0e442c1f1822f24c129762248a7b00f2488444987db14b9295e3ff91948c5f18bc224922111261f6c52b896914ce488444986dd1e9a21dcaf18e0894cf24dc5338a0928a1295e22492211126214c52b462f8892168ca508edf0d0e35cc355821f110e0d5401594c30c5e44fc3648037157918be01583d7040a13f43174a5791ca3b9403c8b8b14ad3b7e72785ad1dfd087e10f94a10b4635cc3558887098a26ea067c4cd019e1ddc36887c096af0b3cab2831b27fe0fca4c8cbb30b2a294a224c9910d2a4e8c224499188920f7445e835913222d5c76f945304b2231a76fcc4b15fe29d409c961296af488444c886317a62bb476f8c1e95a3248416144499322488444986dd15a221dc5ab84490ba12d5e4b48e0895a3488444987db0d063b9c5ab94531b7e521c472813912d22b425abcb5714913b9e3418b6313232644773869527453b9e4c8870306b21abc2b1865a9dc713348b18897095a196a765d543279a1a1c93e4b6d9d96236a4c8c5a316da1a5480082392b36264436194c296db1c0ca5085a307ae530c3648563045e196caae88970d5e41a427e89ba96af2b2c5ab9613027225a45b641518d2a0542233c44d08cd3b7e9d18edb8d0e096a2d8c3710b613b5e1b5897baaca25ec4634ed582720df42f68fc89da30cec3a14ecf84c60bba18ec5d30639207e09c881e9d972e2c527425b8c82096a2d8c5e30b61230615488c084af177c12b4bff8bc22ffa764c59323693b0e36e91c2995301a46544e7da1c639f272bc0d11cad3a360808e8c9b8b165c6e2470b8dc21c2a460c4e9118130be0848c2e9d830ec41f881709d7b4e8c534c68714d13aee1d881f88bff1b942ff4eb3a0d217126b7d4892a5533be75c848d20dd2b6e31e8af119de2c0a56ccad90c7a2b6a008c223002125ce92b88ae8b1709946b74095812a02642c5458181ee25ca1d2c6d10b010db69f788f7289e407c1d2425786da095a453c8a70b893ac609c94711f761c124adc0f712b51776b0385dc9d4712b42b44e9f8a2e28e274dd4e524893a56a278edc977f2efc33f8bba9d171a1c145423da37a480411e4e7b9aee53c433c49918bb6264273cc4c701d9396eacc8e5a9acf359c7724e75839e06a272dce9f0cf139261a986aa82671b4c0994b2784c6311a4d0c6410baa3fbc4d047ed8fda16542cb8b269c8b008405c4e418dba4b62090c0410241387686980b89bfb09bc33b4da9813203444434ca5994a064a6c1c039099e11fa376c6ed0dd63442527ca4f0b2e16545cf4ca58da25542527ca4f0b262942640c941237525b64b68b7e98fb1164abe4bb78b5a1a1c5db4c53879a0ffc100c3cd04020f4a627d4270d4d16360cf859f0a52133c2c64aa781d648a2513c5d30c12289c2f845518dea1c9c2a888b6947728ec6788595154d311e36e92dc97ff132c33d4be389fa19e25ecd19f0b112f1619494e6974f00d422f4b7995be19345e34a4b8d2a570c5259000969f1a544c84af995f23b1259ad1af2892106a300c5a709c117fe2d091508bfb17f42ff860121c917f684c85fd21452bee800865a95f34264248909c957b0d5420982d711552ab69139411083d2a86030845e8c5718aca134a63862a03ec154834f24be01ea30dc61b072d26364c68ee494c300fc01e8004946f03e410b45b98b7228dcaab8eee9477165c2c98ab6946f4dc42448ee8886f1b7421b4a1d889a4ea483e4927955a3aca47ace8b0e09236e46d8a630b26298246dc5970b2a2ffa3f6ca3b0b2628da3bfc8f5190115d6429886b297e4e7c2ba45319bbe33ac2ca8aa08a3f1c5491b834104c236a20edc51f0a621dfc0ed8a7b00f22de42d1840927a6313a0edc77f0b4a089428f853100f22de41f080b72aba44cc0ed892724691dfe28f8c630a6314c428f8bd50efe164438a8b4f003231543768705112621ac5d38af9166a08941ed9515033e04d4ac686bd06c24e5c1e98a1d0b1d14c628f80190a6248844498853157a3b92298c6e9174e1dfc28f8019178a0b642ea85910e2a1c1486a911711262244222804f10d62bec2cb844b0a62296c46d836722b61fb25e2c6e917891dfe00c851f174e1dfc8b8867f17aa29dc3b48c4c8eff006428f8b4f174e08945ec8bd518aa31347ed877f026a4fb45334bd98cfe134c2b186ed0db6568421b8c46974f15645a74b5994ea165462c4b4f969e1c5428f8c6117a6541c57f4b4f8a3e0064630867f18a6)))) (q (q (ReplayFast.packedGroup 6 0x35069c28cc10f82331c69cc565197d32762ce92fc8c972c6c6638cc10c9632745c886e9124234e432d89bd18e636e416783d907c63b441614d39993a09cc5c84c9d8c962e2c5f84c6b8dba1b845fb4c5787b20b3c3c64a6194c201f25c4cbfb07a92b3607c808294b7040428849a79d5618745e2498f80da024427791fa91bf20ac73f48a5959a269c5f38261170d212632a8a4a907f174469c47c182fa076a3c5cb891a811a86063831c8b573bb477885711d2d167e2e98641188d0e8e00c917080e701cc1d180b71db2299c64e43a380e620fc76c407398d61f0462880730b26317c1d1823e85df270c355407380e62dec36e86831116215c2cf8c6f114a21243e48ee30dca1b243628c5105de08fa2cfcead160d0bbe1d18c5f0b56167c9ba8677096e0afc9c982ef18ca063404d88de8b3f263c34f859f22d20fcc747459f8746317c4c7818d033201fc350878b18c901ce0398c648747319426695c318de0fd462b84cd0b3a068c9af88972272221c5bd863b00ba50cc08485cf095a1aac2d68c450d0e11ac1d1885118d61a0c77193c487eb0f6c2cf84cd07ea421c2c786d114b53b8e1318b068aeb168c35786ab0c7615d276fc6e125213b2e30b94269d7b139c4594e89820a137273fc4892bd9291e3ba88070a9213d4523840a9cf3010c03e95d901f240f26fcc56724350fbe1f786aa974f007c5d34db781e247da677ccef20d935ce063910a9a2719c43514c818cae18d261bc483284e3fe2617c9c7061d3066a2794bb0799301e2ce91cc8f1716b43c54c03975a1a046894bf98dbe1b84601427f9832137a122c24504fd1b661f085590db117de99785f697a309bc353436d86da1c046fc4bbd82722cc25dbcba9027229625c4c26504c62d6a5c2cb290b262cfa5c1c26527592df65d0859714a52496235907d124a20ca56ec07904ca01e41348adc96e73e5472f8f9b1f3a23047c94b278d062c9a5b7c141047d216628b885883f30dac1f895fb03f12dae1b59564964f09a462346f78a2e1bdc3b54af18b4e136a56dc0a909c52b666fe826f05a639e433a4ad1898e398a2c6d21f19090fae2c683ea953f1a8433b477d9e121df4043427fa73a512435540318d9209fa00ec01d0062117caaa4a8781ce03a435149ab87b20b3c067878c86cb4eb403c431d828e04dc059c1d9016e0f84a8b80b324a507660289126828f05f40ed81470c7618f4325812915e22b64a008b02828f05f40ed8137028204dc0be81db135607642ed90010d2a570c0a39571098e08820ecc13702fa076c1b287030772488444885bd063a38848c5414787b616ac0ec41419faa08942ac8563294216ac1ed88cb0282051c54386c90d8a11940568a9e863b22fc5c5831c9577015c22f4aa588be2a84a104a9fa0d209ba059c5ab01664162079c0f326412a1e2d5913909c64dcc2658aa084ef09dc12392e294b744e433a867b015a23821f5c4cd07d50d961ed83f50da20d924e9c5ab07b6288c1fa41d9828e0504232419d97f230020a0c19d028207623e0c3df117907764d981dc890b040c07d8eee82fb04dc111813702fa02dc2d595ab06b249841e494b682fb1f040be81bd026d1196481867705aa00e20a3c14728410fd62668b5c86cb16ac2669543210e163c1b2417d826e088c8b3819307be12141fa89d301b202b41ae8111180e05f423249d387ea064c1f9826f2c0512162d583df0e3e1b240088e8f06ba06648b3819304de580c242483f845616ac05b883f2b551f0609b822b2aba1f0405b9261087a4e8a3e0c137047e08acaae94750b560f7c381871f0d9241a42b187c12552171c137908302b91f068f387c0936300dc86447eb8d062c9a3e0c59d29861b1436383d70f824f34aa185051d1117b61ee8bbc8bc311142f944498dba1a0c1349112826f11240ed85e10d2a1fac09b45e1826e192c31e8449154a2c0c207c63b081d1426263867885330f6416788c705322ffc04980b517f630ac5538c2e826f14248bd89b10892178428481db04e61ba43828891113a441409b8a8689570a644bd80b517f504de22486e90e0a224c3ed8a5b125a45c4382889d0ffa22443f29105112620bc3ed84ab026e17b476a8c4b13a633d486593d91e1a27f4a5986910d1e16bc20b45ed98b2282467444ab8e0a224c4968a7515622aec54f94530ba614642f684aa950f11243fe81db059e0f645f28bd3219627f4343833b15a1296e6428c3714122a1a4d8c4490bc2142463181da92db432c5db8f0c8a6714cc0ed45e18892076c28485338b4614ca17ac69520021aac02882f5221d14ce1ec82cf2772547c3648c5285fb0b3c62941a3a942168c2668bbd22c6137c02e80af06060bf4355848f08fe068c13745098a12112437485330e0a224c0ed85e108921c1444e87fd16c622443f2910511261f6c5b983631b7e0e2c5c293d91e1a27f4a5990cb03e613e418c80ff190117862d38b8b1f862b544d8852322c65644765845d034e0642284c6e90a661c1444987db0a122dcc5298b6314122e82284c68317161422299c5e10aaa178422481db294223149108891113a441441c87fd0a66296c094896c94b7076ca5088c50b4635cc34a85db2b861aaca948b6a8a67488444e87fd11224414449844917163f0c52d8db70a65296e52d859517a125b656d896d1b6e2e0c5c4932b1701) (q (ReplayFast.packedGroup 6 0x2d0205dc0bb058e030205dc351017506768288eac81772e1417480bb044e163403780c103560af40ce4351a3120302174c0c1018e462405d42bd84c21c541a083510e0a206c35c902b0fbe1ecc3e493f3057a0ba41788e71007a36da1a8c34104c21c54449889d0f8a1f6c39382f0866b52c475642278182089c163c06f05b20a82113c0c107be16441138141a5fa02ea037c14100de02ec113c3f9100101be060819f0b22030419a806f07be363c11384ff0b120d4416394b68b13081491a44ff80de03042c891230b110fe638a86a880df050419a806f09fe0c746328ca7017601bc1fc80c107c2274c0cf8f3d184634d46c781350e6e0834a4382590fb6545c3fb866e89ff050419a806f09fe166c65344ff82820cd403783f909fd1aa60ce9507170913fe1b584ff059e03041f085910d52096466c95168d531c5441f44ff81820f8438a8cdd07a609640cf85d1033901be1fc8ca11a5e13fc060880107c2067c0378d8f07c6083440b44ff818234bc40089d303b50fe61fc8d2f07f2329c27f859b984602ec06083e1033e3cf40378d8f026a0f8c10684070fee1f6c750837c89ff0fe405d8ca7004a03041f08c65033e3cf46c78135041a308ca4387db0fee101c20683e306763f5c2cd95170daa1b243678373099218ca1fcc0c707f20c7440043f98032274c060433581820a8474042c5818e554a150c9d30379060e37f8ff682831b8c06085910282272406091851d0105061ed80c18b220a84573813701821b8c0a093b916f905061508ae7026e030449682c50d0e060c0a087f507ce0cd44b689ed0d121d9c32a86a9067610143fb87db269238220a0c2a115ce04dc060859125fa05041fc82a115ce04dc06082c50d0e461c4c081831b7e19343ef93f510ae27b475688490ecd0b161508ae7026e03042c882c5209a1fd2162c2a10306432c19a8b7d07b20a845738137058a030219ac8bb0ffa0a840c1811307f10b162c892fc85432b9c2c882a125fa0304704960f07f10a86704833509fe0b143b383f90682098457385d30c823ab4150885b0fc61c9e1be87fd248e48dc0f3874e858b0b1427fc3d70fe90b16162833587b22df2162c3f90e02382438a8ae72a0e0304468834109461ec43fb93f3080a09ec1f190a682830f7c7044073a712540449f401b9a66006c0398ac7179205046808c2d272a34da11dc335096e4aa444341418ab234ca039cd33003605043c5401b803632b411d83e300e60f641f38c6f16d60daca7e8a87058a13fcad6910f22221e9c91a935f00a21abc0d484ad174d199e36f8a0084770b8c6808d3716a629ac56380730d0e30b413281390c6e22d4575872684470144571407387b208ec355401b80e64e8c5138c2d04462b1c00d8c6f0dea0f8c3438727116a1f6c4b486668447088c03990ef003631bc6168a290d0e01cc51386f507c60d641b18727116a1f6c1bd82592a2d28a69d18072944f01cc930822f1a651f5e163830a8ccf2824680453b834e360a039cd330ab201ca1fac8350a7502b61898e8c80e72f2468c801b18de30b41b18073158e34043338dc480e730b469985a507be2f245148d370fae1f7c3e4878b07ea54ec8b3809b015a1cd403982bf169237f23ebcd3700364d24637466784c22d4a00dc3b107ae0fc400d8d3287eb299c09a8c2d07be34dc33388bd1a0200bc1fa8c6f1a4e0d8c28c85930fad1f1e41a853680e730b4659833b045616941ef81df27da026c5e48d370d06199c17887c722de4b4475d80728f1708fc69b460795ba3dac3c543378c320cdca2045f794fa04e4628413d827217da00bc6dd17f1001e27b8607010204f400b8007253e11c24dcc0f9241e2b324d5c9c3012610f2491c56b0b7923de5db8b68805f23dc9f782d3005e19c449186ab06ba25e475d4923898e00be1f8836f07ae4fbc16a836b2b8630641f88923076200ba491c3d727de0dac169897111ee0fc433a869706da06944dd841f138e3d721b6c3f107620db243cc06309b921761388de5102356e43da95b71f9a2da23dacb512b6e2f1a3bccdd51a8a37449038b728e1b3d7489c9154868b13e418c81e9068a473a334c5af050107e637f83b303f1192e37a83872172463a2f8c82f0fb63d341c1c5971da90a061408bf085830a0c9118bb48503330432587791986174c1c18cc50d1219fc58d82650c8217c46b3898d144e214442d82bf2a4221743da88091022276c30591ff0eaa30f4140827d27de0b046398341111a1e8c15e43838c96330c3348cc70c7a2e2c5c882cf07b21de41c18c730e0a22743fe88930fb6214c4dc8b1b04ca21e46df9209088a30f41b0853523da25ec78a8ea7135519a658d86e3070631cc3348b9107b2443c65f46698c96330c32085d30d060aec44684c1036e16444918a9287072c6c3258cc30c820e0c663817d1716577c5c8438387ae1b843258cc313724bf42c8824b07062e42125c3d7059e0d640eb82c304960dc45ab464b8e1a330432586870d2a331469c8cc70dd200643e0910b0e0a0f8c449886b0cd20afc768c36b12e91c36660864b0d0e2e445f882690e1a30f477a8c7302fa11b4663470d8e1a2c6a6a0c0c717151c365c88bf119821a0ca839385198d192e386864b1a811c366a085db2b8645043864d4196362fc46608cc50baa19fc1328e971a82331a74bc0192065) (ReplayFast.packedGroup 6 0x41402b908d1ece022c77084af213201b4274812b044e05fc7d081d5008a0ad404f8757014a213c84a8319087a428a113c0d1207200347628057020a3d9c09584af021a00041fc814107360f1c7f2901525760ba20a0d08d207242542109288825706ac0d781b3202a3e842a090048243079c0f2909507363f9203bc1b302810036068903902563f940f2807700ce000484e80ef1dc242642748227021201748468121241a226c845825305420244046909b202a04bc00642a1800201dc06890391dc242641138109211a019c0958fe503ca427427480ef00ba0484906889b21160a841e29094824301dc000909d02420cf61248274854301dc06890391dc242641138109211a4274274812b1fca0794033840315461e6451b412b80020354095836b02c9034619e909701a2036406b8b67211a03544e38f6702160a8219ec0d101b2035c5b3908d01aa271c7b3810b1d8a000436786d507f242746f7833d202a3cec24581b105b20b847d0905700be450a19ec0d501ae03644e38f6701a22d9c846810b1d8a0fe415a848a857b15ac15e42b580021b4c36786d51bde0b7415a42bd9c9a426a15aca9521150a8676283f909160b6417082dd20ae422c031924a82830af47d040bd856a4052000c141017a3d9c00083512131050605e8f670002050484c42279ece0506762909d09d2162205ec00121320fe484e80ef020a0424762908d005a425c02e80bd024201f43dd803f21423e842568541015e240205ed09d0002426427483f901de4d12052c3e308062a8c2108992805b0414762909907f203bc021807d0eaa20ac84e84e907f20502005c8df0ea9000600083f9213a03646f78ee1212e00b4850800b1ece04140848ec5138242349bb8753073a219c84d95990bf2194435086528017000477083f9213a03bc005908d021a3b1405e922d21460294acc8167a56e426a052c09b000237bc31080a509b902f60938826814b15fc8999154801700047709097213a026c6f780d9005a0cec05284a91d8a04444e0800b0b9644dc1ce84ed2136428cacc857f0c41029698e83970c4e1ab2016c4a70c364c72005c3f9213a03bc9a2858c8003427484f84eb07f2000484c802d1ece029481c810b021e3b14846803d017a426c0058581067a3efa05ec10b1d8a00f4087908d017a427427583f901de142c7df88251dba1d6443f82d905ba0a820abc1671fc90296045806d213a0fe474680bd213a13ac3548ec5021a423418b8313212a422c24a882510321d64052909b085e0d242cd40a581de035c3388e6120ae4e8416c83c90cde0292093c3f9024d02f685180bd211a0434762810f20720fe484e88af104e049e90687a2817b022c036909d07f20c643d58e8d104e40e4906810b044d00b6000909900da427c1fc909d0212041c8469039005a426c04880bd21460c6474640bda13610bc0839039021242340828ec500da427484f83f90d0e02f40939096817b13ac0218ebd1f7e209c41280bd1a0e0abc40288190626114c6b38f8c824f426c048810720720424846806d213a0fe409380ad2115049e02e8109020a4274093924d02433b1476e812120ad00b601681278eaa20ac093402da13a13ac1fc80ef005a1442093c3f9213a13ac0a0402d820e40e40828ec5213a0fe4077800302124234189908b0632428c0828ec502ae4272000d09d213e13ac000839f2136049c7b3810502123b148468319062600b4851908b104e48340abc0af09aa180c84b8edd02ad049e84f909d09d60fe4093875b0ec24834415802d211a04341134127a13e00041cf909b087603443548ec5021a042c846903906320c4c851908b0ce2456473080c50b3a415c7d08127048e28ba354d09d09d616261fc80ef268a1622337c1af202916261fc87a2873f427427583f9092a209c412920d100a20641cf908d021204341138f66873f0fe484e831706320c4c84a90a3211616247b3866f212e030c2c6839f1d8919be72685710b370f2480a458d8f6e1e822c4c3f9020a3b142c487bb2141162685183f9213a18ec06190970086055c2148f8d08a60abc6b3449587f242740a0c0ef0a15000684e909f09d600047b381050212041c846802d1d8a40e484e83f901de000e033882710464834007800300f900b61fc94652139000684e909f09d60fe4077808b00023f9403481f3232d0006045909d213e13ac07780d901ae0344000903902163e447628067092a230c0169015212a3b1401e908d07f203bc3d1874d0eb20502005cec5007a019c846808b213a13ac1fc80ef0b02142c16e88232116230c016901507924252000c08b213a427c27583f901ae12543ff800f00ce00040058ec5021a42342c4909b0b0212f416c82e105ba197482b93a1211516260338ec5010a450224ac3f9213a03bc8ca43f9a13a03641fc8589214212542c6458987f2121c76583f901b2428c2c4858da052425a2c4d09d09da03bc24b8ec5020a042c7b3903913c20ba21fccaf907f2426227fc1751fc90fe60828f6706a34274085903905d21d8441584e901de143a174c0c5058f05fc7d042bd835606bc80a812310290a86301908a844f1e8c762414181460b741e4908a818313a407e850b104e47e49068e6e8177366c38f406f81760dfc03782d9018216441ed82a110020c740a040bb8176030403782d90542))) (q (ReplayFast.packedGroup 6 0x42740078fa1008a13a40569097091200b2056c03d000212bc4a4403d801e3e840228ec5015a00f2060c4a1228102b684e8ec51e76425c07b8af90936058c21990a10e722784a0f409f8a9213fa03dc001013e35ec04f8433213a003c7d08ec5007e03f4250847d09ca01ec850849b268d01ee84e809f086612848a0909b08fa140484f8e5d2146139476280fd001e3e8401f880d0e4644d484a8827104a48343ac807b1dba02b47b3805d08bd02b60078fa112b6031416c935b207102960078fa1040e07f41018fe5207240540d68472813f425c84e809f1d8a0214052909a813f12a48a0935e810b57649348ebc802b1404197400f801e005404f80850b4619f204fc00f0b46005404f85550a820a4a04fc00f0b46005404f84db014b158c8a0409f80b2005421984a108bd0056000800f002a05fc7629099010a427457c84e901fa030428585f9104e483405e87a32b623d9c82b84430b460c1497e865a810b158c0074015802a3d9c00781d31bde443a041c4d502cd005600781ab0106425c0bf8ec5010a40e484e8015297a3b8457c408582fe06ac0e1901502ae021476280f1087d02163c09418810705fc0d58ec51e76427203bcc930c82324201ec7a301e2484200ac1010079000e0f48101104e20a4001920d0f3e1e8c04195b1146e3d9c19f905724064232007d09d00ee121c0bd817f02da40e47628fe5002a426425084a7212e4284aec874b0ffe027c84f8085001e405204fd5d90eaa20ac27588b2810b140448782031c0e426a007d5d90e9a200c3a58775004a010c84c81e500ce04040008def1bda023408d81eb23b21bec042800f109e427c27684e72146426c4e18f75087642541c0809f0e6608d401c805f1226415a04fc42b085a4b0a042d5d90eaa20ac0668a5a802b05ec81c816d1fca07940bf8ec500ce42740808077090e13a423b8549213e029425690a1004a02b480a808d017a1d6c8fd8015211a02149a18f66802b000400a83172146270c84a408582fe3b14033817b207205b47f281e5213a040403b84770a92427c05284ad015a405404684e9090e02f48fd811b214211142a3854d0ace02140378ded013e2b343a588070eea476406890570082037c26a909a81bf01bc21795a5122e17ec1b4876b0e7e562c59840d1890e2b343a5877523b20cec03081e524060c040d584d5137209dc1f2912b0032220a05ecec5241a1e8c0418f67013e2702056d0a11d8a01dc243890f0406426c056920d0f46020c7b389c11436072490140ad804a0004413898f062203b4282922d214502960b68fe502f640e484e817f1d8a11dc2a4909f09d2118408080771bda425c25a80432bb2109c847863b0e961d349068775014a4054098890f09b5029623b85470a9a07940338101011a046c8ec873306d2176444288750fce37fc1c3409fabce286a01ec03d267501de03b817b207101de0bf8ec5013e425c84e8077212e4274aec8755105603e4af690992282059a051c363101e521a04fc08502f640e40b68fe502fe3b1407c8569013e426484e8af909d211dc2a4909f154210d44a2909b0ad6295c3d7409f80c24a2c042c55d213a150484b80770a5e05fc76280432bb21d3440180e108a242642149141213501de24b817f1d8901264e686ac805b03dc024402982e63f92006c4ed09d6428c610909e800300a47b381051d8a0424846800d213e00b481c909d07f201dc000908a80ef019c04780ac800300a47b381051d8a019c084908d001a427c016903903d2427427580010da61b3c36a80ef1bde2a541e29015212a023420191d28053003484f802d207207a484e84eb07f203bc28588290f3e085403b8fa1005a40e401480d5035606bc05e4077a13a003484f802d207213ac1fc80ef008a06cc024d46f014100b6006909f01b2035406b89c7021e3d9c846802d1f4201243c28077056a40540f781b1022e063a03bc0490eb6035406b80d9138e3d9c0858ec5007a03bc051404981aa035c06c89c71ece042c0938ec4805b0004016833d01aa035c06c89c71ece042c762803d021e42341fc80ef1dba415c3d082e124f21d32016c10f211a035406b80d9138e3d9c0858ec507f2427402f80611dba415c84b87a105c248fc9b34029801a000436a8a0f213a003484f84eb00020f1c84a83cb03ea422c0148f67020a04240838ec5211a40e43df84030f3e28da014c001078e42541e5908b001a427c0fa909d09d603bc014908d021a3b1403381271d6900a600083cb21160f1c84a8321001a427c0fa80ef05ba00b4762810b207200a4959402da13a003484f84eb01de019ca564029801a427c84e83f912e5003600083f901de034481c8121001a425c0148ec51cf21d443cf8215255201247b380d1207201dc80a81ad1f420004092800d212e00a401683f91d8a39e43a587ff013e42742b58e4d213610ec06f8e9c80ef003484b83f901a200a47628e790e961ffc04f8001213a035409781a91e2e0af2024c00d212e0fe406880291d8a39e43a587ff013e40e4000909d01aa06bc03b9015213604bc0d4856b1c9900a60689039020a3d9c01481b3058d00a60069097213a04147b3800101a240e409080490eae1e04042839b078e4aa47f2802920290216086809f01a20fe40428140813f2ad4006c00101a240e409083f9213a03bc0068ec5021a) (q (ReplayFast.packedGroup 6 0x2f61ec830b061e138c1658cb081630f7c18583c92b5502b62c29102814b01e404fc01921a9021611c8a4a81073d848e88b9880fb16bc64d407b82722ae2032c6eb11ea182a024c0b1061500f6600800f99e6012403e807b190a2ca4007864119ea019403e804900de196401e8ba113aa1abc11c918719ee1a1c34d828b13960afc1ec91ec801f01f4032804919c21bcc32c803d1742003c1f186af230e0cec34390b080fb2ca465a864d007a2e84132804900de4eb467b836b16d6318c9ee83e319d2063490e8ce08093312c04194d9007a2e8403e83dd00ca01241db800121fe3aac1834083807a2e84032807d0caa279203ecc4b165201940378cf300fa1954600856704ca25bc52587ee80fb33cc6258b2900fa1f9c3ed8dbf180101f66428c4b18022ca467a83631cd101ee03283b30dfe528a024cc4b29b23a44024806599e633e418e806380c633e4063806f0fde45c2031ccf900c6321401e8ba1018e27541678b6b07c648846b9889d0d0e1ff433c84050676246c0578ad080c700f47608ba080930edc000403d99e61a0c36e806f0e2e2ca4131803d18961f8c9688c00808b1b840a9403d807a23445948c0104c201bc022849919e500f601e80458d0633ca01eccf9018e01bc8b8402986820f9c858400f98022ca403784c116d61fba006cae904c62d7a001c49906c900060148ec50002121c0078fa1007e427407e807d0eaa20ac001816680034274001909b0002425c01480851d890006006843308fa39748d58001207205cc0068501213e00a4762909d01fa428c27285f9001e3e8401f8003213602447f281f3008a00f484683190e4631a484a8edd0792018c1dd9356808b00a476280fd2146000c84d8091211652bc18f80e529b900f6851800d0a02427c0009039007a1c8c84a403d882a234c553400d801a00a600081852071009628294b8801b3b1457c800f1f4200fc001909b213213bcaf5909c800302947b380250002019c50b4001800242740808003213613c40f480912b0602947b38029212e0094000909d0202000c84d84f103d200f47f28045001a39548518319063e4234845824103561dc2006d099001a05d457c400d8006426c217920d23f24274080800f1f42019400694771d89011684e81010006426c4139134807b003c7d081150052425c000909d0202000c84d84f103d2143c413882923d61e7c0aa840b042e0dfc84c840107ca40a45539094805300940528f67213a000c84d8085142d009684e8003213600a484c8025212e02142548ec48053121c0148025212d00a6001909b085e000484e810109e202142858ec5104e00348fc8064804b121c0528f67213a040425784ad017a209c041400d813e000684f800d004a0004052802915f100b64568aa30f9d00a67848f668003427c84e800d2132003c7d080011d8a00fc07c807d0eaa20ac001909b09de1432000c029004a00044a440298006426c006909909de10bc0168029104a427408092b680532064001909b124612ea012c02500520094016c00326bd009624380032136003484c842f09de01b40078fa1000212bc256909d1d8a4284080803f00fa009405e874b0f0a201c23885fd138642540f38eb52116238410192cf202900a684b800d21324274080802909663b14005c00b2bb100a684b8003213642740809099214200a480a82031cfe209c41291f91032094472685fd0ad64852014d09d0202003c7d08e7f035a078c080925910510036106800321363b8484b909d0202003424384a91d8a27e4aec40159ce616f2006c50108fa003c770800309ba149403d856909b616748a98df88007003c7d0800d2072000c0228f668007003481c8015213e07a484e8015009206ac84e800d2072005484f84eb005a426408080292282142c25480031d8900560169099001a40e484e8101001e3e848a08015090e12a480a8ec50fa215ac01e4049801a40e408080ad042900561018014805b003481c909d005a425c0609015011a078c06680d1009202fc04c8001062203b41049095064a0c8418b90a3211a19c417b8e4505ad0346007800d0182135c3b740cd891213a403692b0818302fc0248203065d012684e802d212e1224274800d2072040484f80ad03d2085428581ab104e000c8fc80491d8902fe84e802d212e1224274800d207204040078fa109fa131484f80ad03d2085428581ab035a208c80a8a47203e3f92056c02d212e1e7490695d91d8a02b405f9098815b00b484b879d241a576476291f9213e012604f87ac805300b484b84870912450484c400d805a425c04c8001213a0614762806701fa57643a58781005202b484c84fb08760034076820512f207840fd909f202a425427588c3064a0c848518671032e15ac268400d813242740c280ad213213ecacc9141094e05cc7f2802d212e3b14aec920d01ce427476280fd00ce0004024909503e2553c0068b991d6a422a024c339009102b60169097030a3b14aec8755105603f40168e7f212d00a60078fa1022a00a2016c00f1f4213547b380c12132427401680f7036606c481c9015030a3b1457c8a610e9605cc7f28a47025a427a052c00f1f4201160d9802c807b14040078fa10b8e029410181fd0f36405481c8783259d00b601e909d01ee003c7d08045005a426425491412136139c4f080a0805b) (ReplayFast.packedGroup 6 0x4e00f8017017e004c2ce8073005613243168095298600ec0ed881100a613142b285c48077167400b80bf00e600ac264862d012a530c00f88a51b2a16b488f80a907c6138c162881100c21abc353833b0d0e1014a8c872a8027014c00b80bf00e600ac264862d012a3654262801f012e03042b580d300260dac88f8e6301de037c35786a70b82265408686212a72171401d88d302da030a01dc37f0726158c0c08909018a04cc070803b01a2397c7c589851ef5037e2ce80d3003e005c05f80970182004c039802b099218b488f84e3098a398c06f8c7d0d16419a06fc59d002e02fc00f809700e61314264802b0c5a365404a8013223e034c06084e300c2398c077836b0f12452c32d87010bd6556435584b126b641fc1bf85b51212030c1c98e87026600ec06f8f3f1ffa3e049be8fce81bf037c0508f651eaa3d2c1918d6281bf1d6c3b091eb105647642878fe0818740c48048f591f2e078c3a7406186d6196437f86b10caa1794010855f263d004e06980530b3a005c05f80730056132431680952986007c04b80c10ad6138c0098f0b07aa2e241b9803b08b6018402b80c30b8226dc48480ef018a03840688f9d1f26037c72f40e1a01e401c74980df89360ab451a40d1822e06543bd875d01423d547a58e4b055a227a062cf9f206e40447b18791257a0312061c1db0c76030c06883b901be40247ac81b11f2d034632a94e901a1030e0b280c281bf29b45648ac514fa4fd452240138d56167400b80bf00e600ac264862d012a530c00f801312c6505a009c59d01a6014c00b80bf00e600ac264862d012a530c1ea83730d4e167427186ab09620594009847b201241cc835905f20f23f7c75c811b01fa13b410c40d380a6005c05f8073005613243168095003e02a406980df0d5604245e794e281bf167404a94c31e1653341ea40a980e6005c05f802b099218b404a84c5003e025c060836b223e398c86980a90212095c38089590d5e183c35540d3803e005c05f80970e8201cc029859d0056132431680952986030406f81091f82034c4db40df803e005c05f80970e8201cc029859d0056132431680952986030435786ab1e162e24054805901a7030c068c5cb0465030e009818a80a7167400b80bf00e600ac264862d012a530c6ca84c5003e025c06080e70b76082410381fd23a2447c1ea81db0d9e1b4c1b894e70d5e1aac351865507722044029874105d9014e02988e5201241ac82f906303da3d62029c2a7121a014c1764073803e005c05f809700e603062ce8da8817b20446eb408187e622aa039c59d09be007c00b80bf012e221c08486ab0d5e02f430c80730b0e540472b40738b3a137c26d805d002e007c05f8097110e042435586af017a186403981a70caa185432b85f90186041c07784450e8216b478380d10e3e03041f180d311ca204404088bd029902060408e3b1c2638146e58d971bea21f40da86632409020606f8e0d1c2237ec6f58d4b09de0a9424880811ded037e06f8de91be6351c16d84911df5037e1518237062a0a343d487d3069e20746e08d491c02380c107873c81a737846a28dd51bba23046e840d18e360f045f540c18e3e1b241e640bf8b3a1334652848f055619ec33c853b034a1b44137858701521c3205ec4df21a6221a04bc19f12aa025638d86c907a5005e05f83d7077e1c6c04a84cd017a00ac00b801f098a025c06091d10ab21712060c4cd098a365435585eb2549025e05f83d707b6025426680bd002e007c26484c5012e039c06a91d105ae008405c8ff10042167422f84e2812f02fc38d8095099a02f40158d95002e007c26484c5012e0c9c7e24097812e0b5c0109445217603b42ce86ab0212419c27140bf917a167404a84cd003e02f438f86c91612008401982d1005641a4a47814d012e13141e78b2107c64bf42d680170c76354c26480bf0182100410f89bb0462108c95285f90c2e06243bc9553102103362cb8eb081831b245848021006605341e783e3272e419c27187411c3a195c16288111b0a376c6f08d45092e575a05fc6c91d6502f62c1802a802f007c04a84cd017a0b4412a80331aa6131404b859d0056005c35385bb0d5e4a9447083431376042427190290c6a54e437e83ff02ca076c1dc8811143611ec5834017803e0254266859d099200ac6ca85ad017a094c0108d53098a12dc35389950d0e02fc5ec80d320d2081c332871b2b9651140ed86e70dfa220c2ae806f002e4bd205fc25504a6007c6a982bf0b8a007c2d690690412081c1eb95cb0c62076c37386fd11061c9445a8d3510d619aa05ec2d7218e402a04acf5d0b3a007c04a824f110e02542ce871f07864e24291852b0a521b341df809701b2042405486af0d5600e41c682d51fd902567ae86c716ba4e240d3801f0b3a1b8c04b888709b6035c06c810901521abc04a95c305aa02f401c40958d5e1aac37282d7006e3fb422f401f8b3a0f6404a801f0b1e1c7c02880bf061e0c1c05788e10d5502fe00f859d07b21c7c04a80bf05f63d7205fc0510d920f64a48830b12ea02bc17740bd8e62196a04cc3a108e9007e04a83d90b3a160c262801f0e3e0f64364805120d253ec1e98b21015e02f200fc095099213142c1809907b200cc00f8373144241a41e98b21139602bc753830e812b167404a80cf005616741ec8a230b0d))))) (q (q (q (ReplayFast.packedGroup 6 0x3b3a058c97d07ae069c4a78229016223e410b808d0122022c38f94830b4227fc4f1822ba72621043dc42298116023c372897d13c6287c11387cb0e69069e05888f9042e022c04783dd0bfe278c1678229290602546b6897d034e3a7409c8d88845323e40468091011627fc9c9884b0f2e0862113c0b111f20234045879504331ee44be40b1844e086410b85a504560d6405880ab297a26ac35542279252253c10b8a1f043216941ef8263011a023c38f82711ba60f246da4219843225f210fc6810116023c13188f313520baa10cc2170456498410b8cb3067608ac04680910116023c4a7892904c20b9c0b787c30d7e0d848bc8fd713fe469c2bc4217842e28444f8904d01c6279c2c8808d01223d1c42288310ace157c4df800f20fa280a10bca110b3a413210ac4631f79083e3508b8b01c908161fb8dc68407494418741fd80722fecae041efa74a36c20f6c5d30c821faa0f5cd8d0e3d078e12482471cea45720d8cd6f269100360d8800d181906c613281b083a736ec9d141c9861e015432141c387ba106c17988aa836b2f5409c8a76836309845d641af8e2a17420d6d40b17650696ab98eee833b0d8c9fe83e72a3a0a8c32541979dba1c3c45041958e2e39043f195e4831f01e400c8ee48317174c593417b818e1c120b3c5d31b7e0994320948a82c719041a082630669055e0ce924682ab165c0a9c13902a309941be822d07ea1f820a6c67f0745051e42982652a6d047601e8b450ace1bcc48c851700de0dfc095907d089a4e144778833105a2d1c31d881310c620e423585d30dee127424f860d0c1254c42a984ed01fa0c8c2db811d0e7500a637a8028810325c4040404987c20122097c6cb025d050601789d68267164c9ac4125824a39b2098c5df1b9d002634f8008825f1b141d2412da72a03ba095c11b0aca2c7208dcb2302562c8c08d80c7063a03ba08dcae516464884449811b146a2c741ec80ef0be256b458c412b959e03bc0a38d4115c9046e58e81178db22dbc07740f98cfe25da077c12b19b61ba4a498bf701f231040778da481f303e463c811701de00bc327812c81f3045c08d8cb701de2e5c0978c4106d6004c07c8ccb0256336c37480c70152134c72788931d921a043ed882f10860f6c9ac8bf7153213cc1be8fc904ce509207cc01301f104be08b80ef138a333c09785ad028204c432781332aba1b1410d822915b1045e08d8cb70b26045a0a0c3e701de2e5c08d86111fce2c7a098cccf023655745fb8a99041a3e62097c0ef172e4c1c58f412d805e07e41d18cda81df03bc0968cda81df04bc63c83d90262006491080ef190632dc8c586c9028216b476c8cce82832244882919d1d920f8c7eb8cca81df04bc63c81310032488444987db17ee03bc620948712d22a62099c8cb199d04c613987030cb62792097c0ef025a336c66784010a65031606286991c9103be077812d87b223b4667410b9d4e06a2077ccdb01de0f8ca7e818d025a1c54085412d818e0f648b88591002622f438f82230a6104ae2b28cce824f55e4a17412186b21c740eb8f091d29046e2ac8cce8217031c37487051126210c08541178026332a085c01319963b1c14040f98cd2332a077c0c7058a16b47608c79199e367440b40e581c6308c06080a5183a3b040be40e3814a03041ee8aed01c62fd40778c1f0de2307414880e481df11b405240e3818202941ac906481a7398c5b540d180de2222052c0d3183e029413980c0814b038c6118019014a01e40778c1d0cfe03448b840ef97ea3074641806f18ba00f2071c55f014a2fd403c806f007a2bb460e864d086d02962b380c118161bcc03c8c1d0cfe175461180192442029474b8893088a09644358c9f14ca3d342ae803c81a7034c57686411839034e0778c2301a603bc611922111224414071807911d2004c45f40e381de308c910889d0ffa2f940718d7322361012078c3e31da103be60e8aed0ace2fd4378855f01cb00f4226806f124a302a071c0c101c30f8c5b540c587b20bf2060c0c31846031460e8b630d06243432c8bf50c760302062c0ef01c2307c0728bf5183a18fc0618c23018a170c0378c0b189e11ac87c80e3117d03be0708c1f01ca2fd460e863f0ba62d8c341890d188d03960618c2301c2307c5b18aed0ab601bc60e890d0d06167a070c0c50186308c06fc655025103062af80c0818b30740de80c318462d8c03c868100262b545768b0f0ace157c5fa8c0b007a193450e40c396c6037c0618c1f018a307206fc6831839034e18e8c1c81871b6c5b1896112ca307434180c317a604dc0be86ef03562f941f38c8300de1d245d291a5068a10e2061c90d15da031c5b18c1d0d061c0c374922110f6224c03c87c52002030c15f940917c903460098ad4818b24345b240c39846031c9108893183a030cae1917100de1334641862e8187031c4b386830cfe2d8c03c815107ba17b45fa88bd182a488401e874508cd0306605806f143a00f205fc3d906a61f5a054c0c7244102660098d60812f00bc0be407396d22ea447b866680c304e433340538cd2333200fd2850d55005e2fb8bda8027007c1388017017e01cc264802b0c5a365404a801300a60dac88f83a107f6026436b856d0c261a9a029c0950056365402990d70d5e2f1431486a680a7269c1f7403bab6a2b8456582691601) (q (ReplayFast.packedGroup 6 0x50fa0a2c03123d1050e0189196827f00c4399412d80621cba091c0310ed904160188764819f00c48fd40cb806246ea061c03123c902e62ed8b4e8163400438340ab88ba26ca04ec6830931025e78481c88123282409c8fb0811f0df438a87df10ae01c2046c20302b1022e5de8af481133afc8428491210102163418ead0036400434a82bf28f901c632090aa80cb47b429a897b1d4e315a02cc68702b900c60588031112602a402c89050062224c88080b080b302c40188893103606e40428239043d00c602c80b10152019412c8071010a00c4200829880cb02243ed8064811301640d34071825a320c02c80b100e2563c4f54071816202a409b406581620c740cf405980ca016405586e5016224bc03888cb12d604dc34180c722e2004c1134071818602c2032c059015600c420082e30149016602c80cf04e1016605585a7010a033c37287db00ca11744058059099a462c42187c5011a0244045808f011101662d387db08ba202c42187c5011a0244045808f013a180402c80710113025c39a893b0112235204bc08d012227cc47880898b2a15da032c0ab010a0194265845715e1019604487db015602c409f85a7019e210c4298085011a024404580970d7a1afc1b1806505aa26cc05c8543042e111406380cb020a00141ba85f31ebe3cfc4f98671079215e47b287231eb504162d38089010a019416a8543011a02440b784d51f0e0dd480640b9811204fc0328089010a0b540a1406586c61af404481d9020a02e43c481230072019410b4105810a02240468091011e408433d8123032102e60428089098e085c0328039028a048c05c91b707aa035c0824217843202c20ecc3630d7a169c058808903b2085c26a854300ca086618e898a842f0244047906106ea3ea20ecc08b011e3d5c1ba800480cb02c40638085011200cc2d885e304ae119413d81b90d0e019204bc0ab019e025a0b7c3c31179025e04b80b1063a1564501409781621f6c1bb8843018e025c5c588fa827f1b541b08379026a14941268bfa819f00c444e87fd0fb6021404482cf17fe12ac04283d90112033c01882cf04b20df41bb813506c24f74ab2820107c6101c10693ed021502ae0428089025a02ac06789d9016202ac18e80c7025a22743fe89cf12ba210c3ed80b1011a02440b7825906ee174435f87150aed02ae09688430f1e0214046809101164e4c09f80ab0f720b3c473817b83b252da0b7c085016200c476b831c827f0864042412d8f8a00c4045812d027e24e4a5a8910827f04b43e280310116023c09f8735296a23fa09fc92f01220234421939312761e3c042808b0f72274c46a412d9086023404889d92726004c4f94085810a02c400c812d027e23ca096ca0b02de224c096416f9086168c04280b10032023404880791716004c4a589fb27724e4c37289de810b28640588019010a04fe09f886c810b02c4018840103b6021435a817b1126210c04bc08d0122004c4f98f4713d5021605880310802076c048808f0cda1a044a18085112602a2042c08d0122210c1ec801302dd00c60188217016205f404b92210c76006404281b90c8a247210fc0b10dd202a40588705103618ec00c8a4b0371085e04b81a7815202c204bc0310026025c449419f93164b444b5409790d6210c058808d01220f5c0cf88f3012e27ec9c988bd13bd067e1eb808d012205be4f99393117a2762089c01306d902ae046809112ba4e4c4af40318162269418e89571346269408988dd0b4a02c404480c702de2e2c49883e1224a00c436280512af6246cab280ab1cc505be4d280b1135a23cc4368895015104b605880192441044e05889570226031c096893117162692096c9570026267c114917b132d044e0d580b1026e2692058c1a70162044c2b289a28227085c08989410aca069a089c08b011e044c48c812d0f261f2448e873511fd04b6115808d0116156448887b911fd044e089826104c625aa089c341025a08ac046808b011e0b9c3e5879502261ee40b789890ab2260a089c3410116023c17387c90ff604b40898952825b04b40cf826904c22472096c12d033f23fc045819f037252144b5419f834e037c03c88ff12d60d0410f412d842e09c40d3822b042e067c048808b0abe0ed49c2856720e23d646bb84d50e8233bc09689b48457085c0d3819f011e235411588d9045a1594037844911e108b60cf80b111ba085c46a8341119d05be1b1808b011e0d04130816e8457069c2ab819f11d508a60468091011608aa113c95f0b2a236210bc1a7044e08a410b822d0abe00f2116c9f1011a0244045939310961e5c3dc80e48453067c4758227834e0f64476421b859e4f74ab2857d07c6526c33c42198112033a10bc3d9193a069e50881a7002627fa0d3c19f11f20234045821710961e5c2ac821913c5067e04680912312069c2d2819f0f8645e400989ff27260f6c8d089e2833f46240cf894f016226bc0458a1f296a24a20cfd18907b2069c045808f016e287c0cf89ff044e211c43788f314560b3c6b688e2833f02dc044819f22d636442a787890436131452e4227a312085e04680911e8e27ba0d3d1891421041604480ed06fe02340478789203a271c082810907260e443f840b1842e159450f80b11456085c4798871034e253c11385ff13c5069e47988730f9a19fc494808b011e) (ReplayFast.packedGroup 6 0x3c6077811f0256190442f80f100b24eb44ed822a823f03bc36e8119000a016443b867f00f1046609580f1000a17e408c8363023e1f9c42f8e6918f6096c077411f81e204643ed8dbf01dd03c6378800500ca01640778c6b0256174c3208149023e01e433f9173234a0afc078411f80a604ac0778b83023d0526029800500ca1a2408fc3d911da334a08cc00500b2310c062c24701dd028e02986e3224e019204bc0130f19001603280051f1e092a002c05301de04ac32080970146096403282d90dc64ee41ec82cf224e004c2d38a7f1d4e2f740f182491cda09d416185f10272016c19d87b11042001204bc12b018a03bc03285f9012e047c1328118823f2f7404bc053239a0f741ac81d7012e513c0cb40c5825603bc03280c504ca100408cc11f0531031602984010aca0292051c12b01de10040328259029a05240518281018a014c37185af014a520c5f940c587ce0a0c1bf84010c960d8406240a3850645dc77a870b033a490411480a3067e0d1c347811904cd05361ec80648293052402980ef0ba61bc403286e3224e014c0a688ed152d053612c8ea700a61b8c47688bd22fe332401e8c6b08021464052813906fa1f6439f836127ba2dac1fe81a88293014c4768c3e823f004c02983b50aca16f46cf907482370994378870b05060d8c1f3811b248245dc11485130d221a3c08f819e82370f9c1b186f10ba61b74a178ef5116a22dc45d826b04be17a43ed88850fd221843fe8609290e04649ec84070862151c0f28226822f1b7438b87e310ee22d43f386f10ba60734865948707ce4f647868439174a0464348868f0a8a067a032c12b01de01945ad805903d90196095805300b203bc320818b0b51016602c859100a61b8c9dc92fd07b6004c196405980b2164402980ef0ba604ac3208065209a4bf45ee83db057622340db8a5e80cb04ac02980ef1d5a216c3f1902b06c21f343fe8591209a4bf41ed8065022e29fc0ab816307c609ec0c141178b22014c826851f0b2a004c63a40659862147c5384059825603bc2c8871500a6059c4fa904d17b9014e029805900ca046c07781490db61f04054889310ee242c33f81170b462a6c2f893d31975052603c814d01dd046e029805900ca006438a80ef0f8202a4449885310d6046c0c780790dd215645f78f4d14be03e4303411b80a6046c077406581de016402986db0f8202a444a8065111219fc66940658446014a02cc0ef00a60c7402980c700ca05241058059149a0bd40ae8da316d501660298065029202a41058893052609cc5b583e300b235ca149c0ef16b617c42ac8b8e8417082c5ca805301520dac1ec80130502056c664420b80a603bc105822397ea046eb07811a8417082c49a8a4d122a16544628b928417068c2ac820a8293014c032811702f62e52089c1491cf901960548893018e03bc36d820f0d06128c8b880650ab20fac6d9406594be1ef40098bf280c3165c03040538526014c1f8836f0526044c029cbfd19aa03bc0328b9b00a62a749ca85591979014e009805307b60a8466a85a507b603bc5fe8065173609a43418013199a164c03f8edf031a04d4548406599aa0f64ad680650446238a032c013199a33541ec95ad197a1464077829318fe2ff454e85f10fee019466f867f0af501961ec836b059e01920bdc2cf02f50a4e1498bfc854322f465e429399aa03bc0958265054231141b182930dea1b740098ccd0bfe32f428c870b003609cc66f85d50e7e214450a8ee4854331141b180ef18fe0f9c095819d04ca16b43ee8d9d19a90a4e6228b9b052631fc1f38bfd06c60eb408d429381de2e6c1498cdf0baa2ff41348c4506c61bd436e8013199a25a411f8cbd153a146409c92ea852703bc5fe8269188a0d8c095902b0fbe215c3e48084852304e46308b451da634aa146c37115e50a1652788db171614c213bc13714ee37c462a426783e60512131d22b09b900ae00980990056130c83485be84af0d6caed42539e121c72128c333215e344a116cd1104ae094c00d80a9113a1ff444987db04a2324c607822d1672541c132867f06ee345c1b083d900260b3c4bd817b0a6a47b449e4257845a342c18e85a313ee006a12ad0cb1e1a13e41f383630ffa1f8c3a38405080e4b448b080ff03d2069a116c22d04a71594685422d981e34445d7801b0d0608b2128cd0b0aca303c6888251003634440be80a91126214c0638ee5005e345a128c2651671093e134809c849300f45858c87049209945ef42498aca32341288c330152224c4298c870492322431e824f0ba626642f98ee5088a322c899935f015e131c06942518aca323464382491912162c5ef424f849e1594646424f990e2dfc3418249191235c45854249849a32346438bdf049e08e464581db003202a4449885304923b92127c24d17be32346438c710c922c2c132824f16fe4884449827310a63b94645424f849a32346438c710c922e2c5ef424d8aca00f2124c2651615091e3208b8284831b6c444423181524fac449422daa0e2ce2079c715081a101417881e701e508ae1328bcc8453067492085450e1500c6018933c805b00c4016422780624c2210fc031239d086601882fe842f00c4551420380623a320ecc0311951072601891d4837300c44c341a780620a120cfc031082d0646018958282df00c4a6e41598062))) (q (ReplayFast.packedGroup 6 0x6d4626404f809e01446a282a91ba101461578074809f001c6a58dd5054a37aa020d6051bc100c60038e0f1c4e37248f18d74800f01040278031000e0014371870700a21a5400c8b788083013c3528007009e0194315804100a5019602080070d8a1b0c03280970c623574011912c812f1a940274065809e010400386e3284e196c029ce371aba3c24029404f8082001c371804f0cb61c1c723404f812e18ec0208007000a1b1436186e300a209c4050863908c245040328d5f1ab235146a38d5709e620440358323046e35343748177030e06042348d3f1a8634f4214804f022a04040f281c880cb001c03240a1800e025c028861f00ca09c402080070e321b8c3728d5f1ab235146aa84f7102201b46a6856902ee061c69f85cf1a8616b408081e5016222c204bc041000e1b14371936d228219d42528d5d0032014413888111a89010600380410103450438c80810cf901060188007000a025c719849b1c6e014435282711c72377405184ed0082256a04bc007000a1c6437186e50922124c2468e3f1c5a014413880970146378426f8811086a387c55081871b2e372c311874e80630b64138800700620196086811e80630b6401880a300ca001c37186a50cb618ec36286c31a7635646a28d5f102213b46a680a10c723554194806d248a50f42098d431a9e040431180b1864a0642051c065000e001438c80971af2124433e8d74812f001c37186a50cb61c640518e1f012e042400380050d8a1b0c38d86e51c6618e424683291c5a4914a1e821308260dbc55280371559028e0848007000a1b14361871b0dc61b9424880a12b0e18e4109805d065215a4112845f248a00dc70d841306de2ab2050c0070e32025e8a080819cb2136a032c007000a019471f8d7d1e1257f46ae8e59012d019600380050dc601940588019102235a46f08f090d8100c6018809b05b202040518e1f01ee020435282d90062019404d86e5014602f46eb8e25008e0b942768a070a1e20943ac80a1035602ee00982848147001c37186e50ad20c9c38c871b287a06042e781df000e1b8c352865b0e321b1436186c90e361b9433e84e309be18e45d38f1701ba0f3a040c2d90062019419387190e36028c711943d1b9a0604311874f0175019600386c50d861b8c31d87070252431c6a9844080a7001438c86e51c7e35742448e2f174e23f402b827e80631c64003809b00a619f40188005129a01942488e0505be3782032cd4905be3512029c09b2be500c66ee82df1c01001eb00800700ca020475d400780a6001c0788657053d001e029810f094e014413886a5090e00c46a680011c3638946eb82a5000d00c6029808100ca043c2b184a700a209c43528487082605dc743890d1bc235146e88dbd1bb2379c07e8030821f12cc02940f186aa01962b18053021e0ca402886570d4a03c4b04829b289e00cc032410f80a2014c08786e31ca6020431d8487067609c4078835f1ec24914086856315521a9408c83e3025622942e48810825735140338dbd1ba2378c6f08de70646080a08cc7190d861b2438d83a7075e0f3c0af816b1cfa004c0d4410f8d861b241958051298203c2040c10f01020cac19481190d861b2493f410f8832014c2598d4d082a1064364810f1bae070c138410f845e105420c8053090e1c6436186c90e361b8c3728ea3094e3a140b98e191c36387c0f58da70752109c27480fd022a06e484780010bf23aaa040c05122e9014e243815701020434087835d02320dfc02886e304e2204405e8d451b7a06040bb80528103055c0a486c50d861b8c0b1808102ba01441388811025637740a68a130c6a060a0aec15702b902060ab815d02c6055c0a486c50d861b24371805104e220446ee816701d205340c186351aa602020c1c6e30036435c390416782ae058c2b186e313761a9c5a58d2f0d36190400d416382ae05243718e5302ba01447b0933f251a4db4290801a82bb01440514157890e1c6438d815706fe031c7118189030e06040bb8d5d1b9a07bc05d41578ac61ba418e870911261f6c0728c61168a2ed40288bba829b1c6c1d880bd06ae309c102821d083905260a4812b0e3204a4acc92f709b5052624387190e36052400c8e23030e12a4250818102ee37346ae8e3f1c5e02ec6d895d9274a07943a8837f0f3e3a0c2008a368293158c0a4814d0dc6014440882710e321b94072800f1a5e34d409c90a91b0a11147e084e2829b1b8c55f414980a2158c0de412b81d203645e841278d921c6c8348e20817b1b8c13880bc823f1c643be411980a203c672986e3077209c46eb88a5007642b41f38e1681df043c11940a38dc62172018c32303ce00c204bc4971c5d0196364871b27de06f4100809680a736849d28d84800b014c2b2805300ca0ed40028cd1285a014a032c05300ca11b463b800500a6028c61f80e30dc20164062c55f00dd028e032805301de19fc06f8cd280cb0014668405990ee1c5c45a8254800b014c02c806505b21bc4078840107ba00142eb86890146301c5f980ef18d619fc145839911464bd48d2856f02561cfc0fa83591342090a051c00500b20314095400581de019400280f10256028c54d80530232217c08f83e302e20ecc3878c431db626f208fc00501e2028c54d8065023222d4093411980f217c44b48cba81e303c408c800500f1) (q (ReplayFast.packedGroup 6 0x1a4a020c0410d06013c5398b7100a6099457e4053800e0df409c93b90b4e3122020c01100822d64027cdbf167d01063708c590063045c02c401180223262016c0111932348c0168d2101ca347433f9507167d00b60728ab11a4600b401880051a3a0094107864901522ecc449889d10a61ff4167836b07b209cc8f683d317d225ec68f910304b2174c2f0853e80633474012820f17660b3c1b583d923da0f4c5f48459220614fa016c03d1be23412012c011001604dc62d401f800e2a1200ec00713a100461b6801d0022007c0128d251a46004455b8cf10272317c1b18a3b005a00c45dc868304d20dec09e87df089a215c0028ee527a234a411c801a8063004455b8c5f07ba0d6450487df14ce1aac5348d28805b158c002864d1685009600f801d026e2acc6758ddf0ed1007e00f81370ab2347200fc01d002234946b5801118be2ee4134801f16864b443ef88570f9200942aa8004804b09a432695c7010a34a200fc0111772317c7668683008a2d0a00ec011183604dc60b40118aca157c03780e31562316401e80911a09002e1bf81370016004465040158bc600cc16a8371051a032497c401186fe002c09b8a8917ce40642ac8248801b1fcc426812302de01ac1c2400b87ce002c19d840f26aa442a005c3e70dde103c3a14007805a002c0c48007001a1abc259800a801b003400580070e321abc25980111c36185c98e81850b9d004600386af001612cc0028e0b1c3e040c38c86e500da13a42448e19030a015c22f85cf1b8610d428784df1046399c10b8e1680171c64363801d0016001c35585050022158c00a401d8082001c3558011003a1b14361801f1902002c01884cd004900c6018800b000e1aac282801f0b5a1b0c364871b0dc64afc453841f040e0ebc1dc81268083002c2de80318ac60042016c0070d55007e00e8011090e002c2d680070e361abc355863b0cae0cdc3438ea5289e0c1c00f8d451bc237546ee94311ba6375c03384e906260e541c88da11bb207c40a1401f8dc6393c408401d8022001c25386ae802300440408d55000a00746a884891ab1007600880750022007437187070cb6357200ec6e50022007c00e9311000e352c6a2804f0562357430c86aa803f17e437280071a96002c02e84d50d5e1aac6ac845f1aae141434e861900a6139c4d88d471a8a069c0f081e5138e350a00ec6e500224c4469d80071a961c6c6a2830f0f4a0c5418983191a8e35246af86951aa500460408005003a004424b8eb680230044002401d805a1b943718569000e1aac70786e50e320074002800b0b96372400f8e31086a13545508b11022235d46c98041138606cc1578030803f002c2e58dc91c66001c70780fb0dca019c25b84e7226a18944128823084a206410b84bb1c4e15ac104801e805b1b9438c801d000a002c0038491001a172c35580650c4a38ec01b842509de26c46f08dcb000e384caf8806700160abc06d802d0e961d4c71487ff0faa270c19c84bd103a48bc32e82d71c0901966e580071c26002c372843509aa2a845888d790222365c6f089c303660d34714400d8dca0be2005c00d000e1abc03280952be2025c6d784a7095a36b40058daa812f025400386af00ca121c256817702e638647108e1f1b8635fcaec4095801a01d61478d3e80cb003400386ab0d5e1c6437186e51d96019469f8e430ad1019600287190dc61b942b485cf02e636bc2488dac802338ac71684911aa1003600386ab0d0e1abc31d86e3001a096492182711d4e26c419b82d900ea019404b8011012a1a5432d8487013e1b8c68a8c130dca339c12c80071cda2abc09c838f1a7a362c6c3844f0529027e00386ab0d2e1a5436295290d861b2438d86e30d8e32e4a658169034209bc1288ce4812b1b8c68a80070e321b2438d86c71a3626346b384b7057e02540e78587061602dc0d44011829e1a1c00386c30d921b9404f8c0d19c603348848aab07c655941d7801103b5027e0a7868722121b0c36483e3075e0c7204bc007012d019600386af0d5600344d8807504e20b6419b8065012f38f46ad8e151c6a37dc18a849109d20aa4ab4406580d207cc2a4806480eb140c9854065800e38cc7078d551be6014c27583150552032a006c0070d561a1c357871b0dc60034032804f0c32513c136830700ea204422385491c1e0abc6aa40759bc615246ee406580ea1b8c0a78065000e1abc32d86ab0e321c6c04b8de3095a204426d8251060d025e37185af00262d0a03ac0070d5e18ec3558687029e0194371865b00ea1b9437487051132218c04b8b2d0ba6111c2a48608812f001c357814f00ca1b8c32d80750ac6001c357863b0dca1ba43828893105e1aac38c871b00de083c56b915f060e111412884da80eb158c5a24065800e1aac34386af0c761b8c37286950d36195c34e8619000a019448f8b5116562bbc0668b45197228fa032c6e30dca0194598892b16aa2164037859719722912032c6c30d921f041d783e32211003600386ab0d5e1b8c372800d0d2a195c30c8005009e2cdc59e8b2516761134374809e801b1b8c00386af0c761b940068b37167a2ba459280cd14722e2ca8b8ad2801b001c35786e30cb601a4355871b009e513c1368307095a00346a28de11bc637546e98ddd1bb657c40f984eb113647e43d64053800e57c40818d4a80a3) (ReplayFast.packedGroup 6 0x29438880af000e02ac05d80b510ca138205dc0150e2502be1668afb026102962d383e1016e044a04bc5db0e02028428a80a9052e0054037800d0e260f640dd40918bb6064c06b80e705922a7a031c55d0109006600c804100c6025c048821122e2004c00a85590e21024603180a5000a021407b80a90b2a006400a91711806224488288931086024405d40a58aba025e03180410032025c1088a2d019a24da04bc015003245c4009853080c700540318d2d0082018c00a8ac3003201e406682e319f902462d790fd0cc23f2a031c01d0032488444c88630082013c00a80910096076c630835913b6018c695409180320dac1ec801524423424009800d0e22056a031c6570d5d013e00a8b45008228fc577804f018e15640668b2a809f00545a28091002b013c381831d0152224c4178015000a0f6404b80a30026018a04bd17b009d024e0bc8273059e034c04b8bff1cf603ea031c00d08ce018a00ac0a5009e049c091831d01260f6416780150585024e057809305ee034c2639340814b033c02780a5063a02a444987db018e06bc1bb83d900261afc051800d063a0dac02783d9015206ec091855d014a0c740548893105e1f6c063897f021e460a067c1230aba029418e80a91126214c44a80c7009e1b6c132812b0cfe52fc444844500de1fb408e80ce82572cbc2f88a42824f013c18e8ec1024e048c2ae80a5063a02a44498843018e1c0c2d1859d001a04acafb844509ba12dc03185f112fe04ca095c55d063a1c0c031831d0152224c09180a504ca17c451e4127863a031c0548893014a138c22295f704b2013c94c845b08aa30440a38853297e048c2ae889d0ffa049c12c889d0ffa224c2f88a3312f6290a093c24912f62cba091c0b3009d0296052804f023f01d407240a5814a0074027411da2660c0c2ba411b84de142208cc5a720b5040625688968177224441c91051126210c7e585af02220c948ce404f809e010409b80c70152224c4488843220a02ec08085a3002600341428fc3173a33b47e585af0ae61a1c25b888f0d55040605d8041020204da05dc0410176156432e855d0026083c00281370152224441c91051126210c0638117932200340d6919d1c9e0c945d581118a3a052c8c9821521f902ee05d80410026156409b80a911261b6c1078991177e21da05dc041026e02a444a80c7009e28b405d8240821f0e0c2cb881e809f010408781370152224c4178013001a119c027410f826e14bc080410d83f627346174101841e01bc0548893105e1f6c063870301ca018c0808a5281fb03940318ab9121a366207cc0f901fa32aa07ccd2f021a004c07c800c821b00746974109aa2a003207ec3d7014634ba07ccb5118521ed40408ac501f21fdc3ed837d0272156467f40f98b462b145e3856b246e0834aae85590b5a08ec67f40f18c26187405040c3827e202203bc0f1018630d407c8be1161a03f403b822d192226740f68b8317023254059801307b20b3c00a85bd17fe396c8f682c3139603ee26386970a0d03e607c80c3270a30d2061cbe1161a03c4648899b1b7e1f7c3ec87e310ae1ecc43187e501f608b475680c281f71b7407c80df26723252061c6f504ca1904141825b22fa0ae415b83190d1e0fb407d80c281e303dc07c859301e2323a07cc0f90ab2323a07ccbe101f22a0c64b82490efe1da2081c0a9010903e664b8c910d422f843748b8b24422e04449885310d603e40bd8c9482030e0c8b840fd9922099411680770aca325c1de8363186a02a444984a3003a2e0207bc013001903c62ab8248800f001c0ee40ed800e5522071c0070719037600382b2819f001ca4140c9800e18ca062c007072d02f600384108163001c3c340a3800e443a050c0070dad027e003871e812f05e45b582cf01a6270c5f140958b3a0032042c31d0097021402580911941012e0428095012202949df8891113a44143f2804a812315640484095810a02440ed800518aa563c4498891108620e463085a1012a004c0068c05265616bc87e893318cd025600393a681230214020800b14ee2f542048c4c8097410446b804b06c61bbc1c587fd1fba22a41f388b1071209544fe916109f20c640f48605050e03fc06781d921e50216032806712d2007c007c17d18c22ae480c800e8103001c4654075800e0f748874067800e2a140724065800e448202ec5b9000901660298ef522ee4ff492080ff03d213e418c8069043d00c6370803080a70d8c1f387dc8083001c8c5401187b60dac73183cd1d1e0b4c0cc80ec801b001c8c5800d002201042b28d248083003400880410aca306a020c00d002201042b28b42809f158c002404184ca013c0088ab7008200342ac856319e2001409c8538809f15940064041801a01042b2801117721a0c6924041803a0032012c44d000900460208025009e014c00685a3002210246754011800e02a44498d410be20042029c007004a013c0068ab31a822744528404f982e010446d800d026e08c4341801d16c101062ac800c805b001c9dc4011a7722e7a006c0e51a3a00b4006855f11de159c037863b000a004401e844d02a62ac2008c11d1665003601686e100821f8c00680c50e2d003602087db0fee1f643f29105002219fc3418c5906c60f9c37a8f0d21964f648b08407080a0e2c27c81f3064603fc00680cb0236)))) (q (q (ReplayFast.packedGroup 6 0xf641e783610dba1c5c3f183790026005c01881268127009c919804107b20b3c5b5956507a21b54367837301260a6405381f703fe2ffc05890c4814f36e434b923304de272c053891a812709cc00d802716d61bc4ab283731b721a1c02080750eee48cc1ec8299026a1b3c1b086d504b20494064837b2b5a024c3ec812327c1029e167897506e60f641e8877701aa029cad4809317f501e685f801a80a3004c00b809100f21b84444916f00a1018e09e837d0fc220d400380130d0602ec0318151088a51cc083c095001a136a028c37d012209840284005a1b63bbc00290de81f31adc07c40ef81de439a04bc1130062025a07dce65000a3ed207bc12d0ead022e045810e81df43ac2b8902681c31b740ca40d3800e099403a813c819b033400580b51601033658180a518cd031e243846e800b123400240c58922001205fc497000902d63238004814b1934002409b88d6001204cc56b0a590036266800c8127133c006408d8b32003203ec07500fa01e6341800680eb0f6405180e48027004c2ac80748027004c09840758026047a02dc22d15a62cdc0c58ae880731c3c822402b827a311a013d17b0166009c01583d92922004c75389b103c6026401c80b510f100ae013800f000e175433f83d9002a4124009800d003a01bc01583e3060e0c3419d809b007a146402d807506c244ac88c86f5018901d61a983d918a5016e824806f07c60dac1e98717225606343cb808d024e06fa013c02b07b20054a48802704ae0a641fe811b01a5009e1ec949100562ffc013801500b61b5436786d306d60dcc09286770636258c05883391fd1016e1ec80130402042c1e9404987b2095c049829880570b3c00e800f000e19fc01383c91b22004c08f82bf005618ec74586a6805700548cd800700560cec00e83e3018244ac26080e080570b3c00783c9057e00740138007233619fc2ea8d910026047c9aa9172804f07ec0138015003a02cc077402780b607ec00a83d9291a009c6b282331cee041c086830b1236096415f800f000e175433f919b0056311c90c9172805745ec037402787b200ac19880bf004e012403a402b80b60f64a46801504422a9c1b583d902f600ac91a4075838a4d5a02dc5cd0059005603a8d6b002a15a2027c3dd009e094a00ac015001e0b3c00a800f07ba027c7c7835906160c1c02d84d71d4e11fa00ac3590d5601e42828013014a557400a40a5802608bc00ac3590d5602941f180070d5e18ec55e8687002a006c45c86f102661cb2052d261030e05c203cc3590d56005432e92a5002a0f741ac86ab0cba52e40eb830b00b626c461540158cae2792008c2650181003e007917b0021003e008855d018e001c36e80050256005407d800f019a03dc37985950f7a16bc451923d10764bd48bc83e90221005611f80068023004400e812b00f2007400380a504d208fc00a40f9916a1ca2003c00701f1005e00380168117001c0454073800e01ca0a1c00711ed04fe00385f68037001c00d413d800e204209bc0071f9904ce00394ca8263001c51d412b800e220a093c0070335048e0038faa823f001c766411d800e283208cc0071a1d045e0038c128227001c653410f800e2912081c007157d03f60038a5881f7001c56440e1800e2fb2067c007181103360038cae818f001c68d40c5800e30ea060c007169502ee0038ba8815f001c5e040a9800e2e32052c007179502860038950812f001c6324091800e2dea046c007151d02260038bb0810b001c59e407d800e2da2031c00715bd01460038b068033001c5984015800e340c9bd8ac88023001c69a400f800e007c69a400b8c7e0012004c5230019001e0208009000e01d400380150016003c008401580c6002e003802f0031001e00c800b00122dac1f183d906d60b3c054889d0ffa22448828015000e1bb46b982c50d0e2484161833b080a324403e821b013d002e00a800b0022002413b8c4d07b256b4630404f9e124b540464011803200240088015181a013c00681a301c9013e2d780e105890046004801517aa047c0054009802a00240088bd50016007c06040118152224c3ed80150e0600442ae856301f9004600a8009181a02a44488839000e3094002932b01ed0026003804f002a1c0c0048011018e19143838ac119f6158c148401180a20214138804f0022098438180070cb641dc1d88005031230dc04440518ac6013c008826100120054381922128a6074444980510fb603f2025caab0272338a008c009000e013c00a8bc314aa2e8c32280cc801300242ae8703000e1c1c00c80130aba040c4488839220a224c42180050cba156408b400984e2157438180070cb61c1c00a804f04c2004c2ac87130b7a4222003c007002a006411c804a800f0dac00c8239003200242ed8701014202a44498843002a03140038091119202ec00685a70a4e00242ed81930a2a1a54ae189dd096e1194055857315b600443884091800e00642ed87010142145405488931086005403786952b86220425b80910019001e00c8701000e176c05080970b46176c34a888112061aac017852d1d362e9c271409780321c042ed8193000e028429386950d5625a42328e9b0231001e00c82f5000d02463898572800f006499385db0e02028428a80a91126210c00a87030012024404b85270aba23242d380c5001a) (q (ReplayFast.packedGroup 6 0xa041c01b1ac901ee00d8f6080f31ac40014077876a000a03ac567000501ce2b0800280d71bfc001406780362bda032c01b14dd018e00d8ca280b7006c545405780362c4a02ac01b0491014600d8a32809f006c544404d80363282025c01b162d011e00d8a8c8087006c61c403f80362c5201ec70f000500be00d8b86801f17a40074023803601da008c0030a5e01bc2cb8d311461001600185670022001486f40118036000c8a0803f00460004008855f007a03ac06c84e50a0249ac8758eef11de203486d8043005e086413190c0805f07cc0f4802e807f006c01e800521be14042818aa7219900160018011007a0364935855f08c24c44002403d8006008c000806b0022157c98889b104e2436c23e82d921be0174213817502fe3c240c280551fe63edc7b9904704ea04540268f51046a03da017cff302e6411a011c003002250b41224011800641cc2b2890d20e60b6400890c100463dcc07a8309005e3bbc0ba817f030a3fcc7db904726fe1dcc1bf875f2b361f540008315258d00be15785dc80470b6478480031dde036c3a987d5055e1214a16881d069642d418a944f000100460088f731e12000c05b83030aca50b497e80ed012a135c02e89230906120407780e9006a56a2008c00305b241cc023942d06b60d4c008817502fe06144a680871fe63edc82390db0042008c08a8f51053612043ab800121be109c0ac40118006157c77785dd034a000414d803711fa0042015c55f0005009e1268002803f1594001401b80060edc001801f0aca009c0338969164a00bc009822d0df20d8c0378567166e006c01285d32a5e05c43b580bd0a320252013c003005e007c4b4856500de019c0158026805f000c00f856503f22bfa013c1c10079007e00185650ace004c01f801f13ca014402580b51a55007e001803f0ace004c032806712d2009c02d8051003e11148d58ba720de3a647cb802f01362b041c78cfa803f000c013856700ca013c0bf801f1f2d014600185651219013e031906c804f000c4b4856700ca09c475393111362013c73681d3003e009a01fc0030ace004c032806712d2100405282650096014402b82711d4e4c441ee804f06b239b47d98ee9166a42f401f8a630001015e001806704ca159c052804b00a2004c4b4906d23562e9c47e906f20e6031475c8185129a015c784945504fd01460018567088a00940288063030a05fc784817520623e5c7ac854b1fbd018e75c80bf20e5016e009812080a3000c2b382711362013c0e9805c809727941389076808b00940a8401f803e019c4b4807b007900be0338969009500ae00f806500ce25a4735401b80b62cdc005822c802f00948cc40159cca03147da4013a85a000a008c48100b9003e2f39022801b0a7c14e80e700660592004c28300e9001e32a8003811a003408c80af008200bc00680090246004c00180070dba1a0c444916f1f8620ec134954d06ed0026020801122f600bc004800d0026169c00380110bea02ba006c5590021000e0208003002a023400980070dba0034095800f0152022489586f306764d548d2400f811a000c006812b001e001c2ea80110aba004c36e888b10de005c0608d810c7600aa00bc0a50fd50036008855d0026001c0288045001a006c04d8ead0109003600386830dba570c00b84b7001a048c7e180f92239014642a8013000e1b7466b804580221574044809b003602bc00bc0110b4e00545b64003802e005404680110aba004c2308007005e093c054808907ce026c048801b008a04ac09e8002808b1c041b580a1002215742d3801520020b5434a95c30172176c339890301e211e40558adb01061aaa017c0110ab2039200bc08d00221574383863b0026001c00b86a7112e04a434384b70732003a00bc0070022157405280c0802b25a4008c04100220054049802f00a2050c1d8801701160394037806300890146008802f076201cc0088015012601bc03192b500a100be017807381260392017c09300e6004400a802f04c202ba017c04100220054039809300de4124031888910ee222c76f916f116a21bc0a18bb520560f5c09f8361005e0504007870100f1024e00f801080e7004400f80c080331b7c28b86f30e7d00460398019002202ea00cc073019e001c00c8063012501ce00c806300e6010400981170a2e506a039c0070082004c00c806301c209a4008807281270104134801301c1006602080110032024c00c80070ac60092049c0e5020602bc9ca80068033004401e80190176033c0098007049e158c052407d85061542031c0930b4600b403180070d0602ec012804101fa01f409b838e8127001c341808d015d018e0038683011a02bc0038683011a010407e8089017619fc007807d028617c445a80630d0e3abc0068101020d018e04680070cfe003c353863b00c5023600a801080ff03bc2d580c521c240942b890dc80eb16bc116402781f63eca008c0930082009c0188007001e19fc03a917b020600f4008937a806302340164027a2f60f640518113007a009c04b836b12ea0afc0208013000e024c007867f006206341ec80a305161a3436e85d5277612e416c807f0b661c8c08e8103225610e407f80cb01a64dec03a4097800e024c007867f0082004c1ec80750146025a018d17b0082004c0038093001e19fc01394fd00ea) (ReplayFast.packedGroup 5 0x1c94304860b09ea01b413e80c3018d002e015803b001a1bc400285d30bf200044838075019a0094005824f107a2b2c58280b31462022c2f8885f0c1608f400d82cf262200e47d3400b80020042002c0750076002c01281b1002a0034022802315a63bd401b80b302720012022c14710be096a00ac6f900760d8c00a403d801a0a0c1f390cb0aa222dc35e84be8077007c07240198dea06741b18ef525a245dc92080530b5a07a427c83190fb245bc07f80690076041444486850cbe1cfc00c851b028900ee01585910b9e01ba01bd4870fb2441400690ca806b0294022403384ca003477a4021803e2d1a00bc01f18c1003600693c8802b009400585d30a2e1bdc38a8ec28027007c5a2400180ee0002006c03d000100260c38000800b174c1f383630dea09ac134825f0dc2096447280052a3a3c34325900328b627a445a828903ca03fc3ed948703b25712002c8cd0ba60f9c37a8009080a101c00281e901fe19fc3448a810ec613c4189821e80130d8c37a86e10fee1fe444287e927b2151451c400594860cec463400384ca007c55c4001803e004c03a8009002e00040b08075001a01740108003124613f404a88a709be03b403d4003802e05b403a80050002003400a805d02e600ac035800309aa13641b580e280430004006807500ba01ac1b5801702c217140b68005002a05cc015800309aa13640714003800201d40248005000600840628ef129ee3942010d0e129ee3dc200bc00100ea0034015806b06d603741d583a900ba23f4a5d400d805601d4000806b02ea0614784817f025e0dac13c807907560ea40e393f9289e52eca638033006e02640848abb1d123aa405683d280130004035836b01b9000603a8013002e00340ba817302da007c01580210002002408480888013005400240018076004c00b800d00024fdc0b9816d02ea007c0158021124600d40ea80891f720024033403b8076017c00b817302da042201dc013002e0034000801f0056009c043803a80bf007c491801727ee05cc0b68175002600840ea803580ba135403f40218902120c01a80e902c9005e020802b003e01bc00980750042019c01380e506c6005c02f4067807601bc01380cd01ca011402f403b80de009c5a28025128e14f433f88370ffa1f8c07291992046521c1b082590076019c4bd8b04804301d4009801f026a0084044408babfe2b82044c001004e021e07281392b39020e5eb813914f1008600f829f053a035c0418021202d017e63081c11a11000e31d8087018a000a01cc3d900be26c47538e6d03fa072c04f40038072000a043c9270005012647780028037006c024408581be))) (q (ReplayFast.packedGroup 4 0x4600580410056001402a805b0b2e004403980628027002c0028041007e00ec015808500aa012c028867f1f8d00460158055004a001401d803f00b602940a9400b803e0132002c013016600ac00a800b0076004402a8005009e165c09c8a090fbe1f84431883500560154006807505061be405a801c802b004400280148023000400d800b0026001401d801114d629dc00180588023000401d800b000a00340088c60803b182c35d8536803700ac013803b0026001400d87db1412000400e8c60803700340098005116a432c0008c5521963abc0188c608017004c002803b0016006c0008b008037015c00690cb116a1f6c50480b3147d004e0028013000a006c0178023016a00f40008b74804701cc5dd401b80ea00ac0208001000a009c01d80b5001a006c1a08043009e2ed4ae4859702721f8435d87c6803702d400080050076006c1608042803700ec0028001001a098477a8016802b0004021401186c60f9c03e400b80562cac002c02b004e000401d8011027204ec0058005008200543418a49003a29d200ac02b00ca099432080710932216c03787fd0f9a0074524834101e5004601d800b002a190413286370ba617bc01a837d0896113c3ec87e1106a1bc400d8a250021006e37083670a361cfa00ac265011d004645a885f001a) (q (ReplayFast.packedGroup 3 0xac01d80070dc2002c013800f0012000451f8a77001a00a40018018801f0004015800b004e00ec09c8597003e318450487e1106a14dc28b8d088017001c005801f005601bc00280270076000400780350066020a007c02b000a009c01d8a41160604e401b400b803e00ac013802b000e01bc042803b004a002c0088013148604e40078060802700ac012806f007619fc0308e9f28350046015806f107a00ec521825d06c60004582400b8056009403780a502a62e0c000803314f5001e015803b0dc20154005801304ca00440038085008201d401280a502aa011c2ea867f1e221acc4288855012a21a40168d8101a1) (ReplayFast.packedGroup 2 0x3a800300020214002801f0379001605980028003000401d8007000a00340048b4d002e0d8c6868ef505462812004c001000600ec003800b04ca0294019800f01020022007c03b000a02749d68b7702f631b2005c00500410026015806e8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41442 : (runProg 6 (evenMask 217) (s41442,get4 s41442 0) p41442).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h48 h63 h64 h76 h84 h90 h93 h102 h104 h107 h108 h114 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s41442 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R Z7297 u28 28),(R u1 Z3 1)⟩,⟨(R u71 Z745 71),(R (R Z4650 u48 48) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1606,(R (R Z5375 u48 48) u90 90),Z1606,Z1606⟩,⟨Z2623,Z6466,Z2623,Z2623⟩⟩,⟨⟨(R Z165 u12 12),Z3830,Z7550,(R Z165 u12 12)⟩,⟨Z924,Z4981,Z924,Z924⟩,⟨(R Z1815 u107 107),(R Z5608 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u62 Z2781 62),(R Z6754 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4128 u84 84) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1114,(R (R Z5096 u84 84) u114 114),Z1114,Z1114⟩,⟨(R u71 Z2021 71),Z5781,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3059 121),Z6857,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z4322,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1353,(R Z5238 u107 107),Z1353,Z1353⟩,⟨Z2334,Z6102,Z2334,Z2334⟩,⟨Z3441,Z7054,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3670,Z7337,(R u65 Z22 65)⟩,⟨(R u76 Z795 76),(R Z4688 u114 114),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1657 u128 128),(R (R Z5399 u48 48) u90 90),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2651,(R Z6558 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R Z269 u38 38),Z3868,(R Z7595 u28 28),(R Z269 u38 38)⟩,⟨Z969,(R Z5015 u114 114),Z969,Z969⟩,⟨(R u108 Z1846 108),(R (R Z5632 u48 48) u114 114),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2864,Z6776,Z2864,Z2864⟩⟩,⟨⟨(R u65 Z415 65),(R Z4170 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1146 7),(R Z5133 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2099 57),(R Z5819 u48 48),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u63 Z3228 63),Z6887,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u93 Z637 93),(R Z4442 u48 48),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1385,(R Z5270 u48 48),Z1385,Z1385⟩,⟨(R u126 Z2386 126),Z6178,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3475,(R Z7097 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,Z7437,(R u1 Z38 1)⟩,⟨(R u1 Z827 1),(R Z4916 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1703 65),(R Z5448 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2670,(R Z6686 u104 104),Z2670,Z2670⟩⟩,⟨⟨(R u7 Z306 7),Z3915,(R (R Z7692 u28 28) u104 104),(R u7 Z306 7)⟩,⟨(R Z1044 u29 29),(R Z5042 u114 114),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1897,(R (R Z5674 u107 107) u114 114),Z1897,Z1897⟩,⟨(R (R u57 Z2948 57) u61 61),Z6806,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4227 u48 48),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1193,(R (R Z5166 u84 84) u114 114),Z1193,Z1193⟩,⟨(R u108 Z2177 108),Z5966,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3328,Z6920,Z3328,Z3328⟩⟩,⟨⟨(R Z678 u30 30),(R Z4488 u48 48),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u93 Z1479 93),(R Z5296 u48 48),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6302,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3525,Z7152,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3787,Z7506,(R u65 Z70 65)⟩,⟨Z875,(R Z4942 u90 90),Z875,Z875⟩,⟨Z1765,(R (R Z5488 u48 48) u114 114),Z1765,Z1765⟩,⟨Z2722,Z6735,Z2722,Z2722⟩⟩,⟨⟨(R u71 Z327 71),Z4082,(R Z7751 u28 28),(R u71 Z327 71)⟩,⟨Z1088,(R (R Z5073 u84 84) u90 90),Z1088,Z1088⟩,⟨(R (R u102 Z1975 102) u118 118),(R (R Z5754 u48 48) u107 107),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6832,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4285 u48 48) u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1235,(R Z5200 u90 90),Z1235,Z1235⟩,⟨(R u108 Z2285 108),Z6030,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3380,(R Z6954 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z705,Z4582,Z705,Z705⟩,⟨(R u126 Z1546 126),(R (R Z5343 u90 90) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2550 121),(R Z6382 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3569,(R Z7210 u104 104),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3644,(R Z7310 u28 28),(R u1 Z7 1)⟩,⟨(R u71 Z751 71),(R Z4658 u48 48),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5380 u90 90),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2634,Z6490,Z2634,Z2634⟩⟩,⟨⟨Z194,Z3839,Z7564,Z194⟩,⟨Z935,(R Z4985 u114 114),Z935,Z935⟩,⟨Z1819,Z5612,Z1819,Z1819⟩,⟨(R u63 Z2836 63),Z6758,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4140 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1125 u118 118),(R Z5115 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R (R Z2051 u38 38) u48 48) u56 56),(R (R (R Z5796 u48 48) u107 107) u114 114),(R (R (R Z2051 u38 38) u48 48) u56 56),(R (R (R Z2051 u38 38) u48 48) u56 56)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6862,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z4343 u48 48),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R Z1364 u28 28),Z5242,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2344 u125 125),Z6122,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3447,(R Z7063 u104 104),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3692,Z7367,(R u65 Z26 65)⟩,⟨Z799,Z4704,Z799,Z799⟩,⟨(R u1 Z1666 1),(R (R Z5406 u90 90) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2657,(R Z6582 u104 104),Z2657,Z2657⟩⟩,⟨⟨(R u102 Z286 102),Z3876,(R Z7607 u104 104),(R u102 Z286 102)⟩,⟨Z976,(R (R Z5022 u48 48) u107 107),Z976,Z976⟩,⟨(R u108 Z1853 108),(R Z5639 u114 114),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z6783 u28 28),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4183 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1161 71),(R (R Z5150 u48 48) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2126 121),Z5833,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6891 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z647,Z4451,Z647,Z647⟩,⟨Z1390,Z5275,Z1390,Z1390⟩,⟨(R u126 Z2393 126),Z6198,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3501,Z7112,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,Z7454,(R u1 Z42 1)⟩,⟨(R u65 Z845 65),Z4922,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1715,Z5465,Z1715,Z1715⟩,⟨Z2680,Z6716,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z314 7),(R Z3947 u48 48),(R Z7707 u104 104),(R u7 Z314 7)⟩,⟨Z1053,Z5052,Z1053,Z1053⟩,⟨(R u102 Z1902 102),(R Z5680 u48 48),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2953 121),Z6811,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z479 76),Z4236,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1203,(R (R Z5174 u48 48) u84 84),Z1203,Z1203⟩,⟨Z2207,Z5982,Z2207,Z2207⟩,⟨Z3341,Z6926,Z3341,Z3341⟩⟩,⟨⟨Z683,Z4495,Z683,Z683⟩,⟨(R u93 Z1487 93),Z5305,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u108 Z2481 108),Z6322,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3531,(R Z7158 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3801,Z7520,(R u7 (R u1 Z99 1) 7)⟩,⟨Z882,(R Z4947 u90 90),Z882,Z882⟩,⟨Z1771,(R Z5495 u114 114),Z1771,Z1771⟩,⟨(R Z2741 u61 61),Z6741,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4094 u48 48),(R Z7758 u28 28),(R u71 Z331 71)⟩,⟨(R Z1098 u30 30),(R (R (R Z5079 u84 84) u90 90) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1984 7),(R Z5761 u48 48),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6840 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4290 u90 90) u114 114),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u57 Z1250 57),(R Z5206 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 (R Z2289 u107 107) 108),Z6046,(R u108 (R Z2289 u107 107) 108),(R u108 (R Z2289 u107 107) 108)⟩,⟨Z3386,Z6964,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4596 u48 48) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u63 Z1562 63),(R Z5347 u90 90),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2573,Z6402,Z2573,Z2573⟩,⟨Z3575,(R Z7222 u104 104),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3651,Z7318,(R u1 Z14 1)⟩,⟨Z772,(R Z4667 u48 48),Z772,Z772⟩,⟨Z1635,(R (R Z5386 u90 90) u107 107),Z1635,Z1635⟩,⟨Z2642,Z6510,Z2642,Z2642⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3858,(R Z7583 u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨Z942,Z4992,Z942,Z942⟩,⟨Z1825,(R (R Z5619 u107 107) u114 114),Z1825,Z1825⟩,⟨(R u63 Z2843 63),Z6764,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4151 u84 84),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1129,(R (R Z5120 u48 48) u84 84),Z1129,Z1129⟩,⟨(R (R Z2055 u48 48) u56 56),(R (R Z5802 u107 107) u114 114),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R Z3119 u128 128),(R Z6869 u104 104),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z621,Z4422,Z621,Z621⟩,⟨Z1372,(R Z5249 u107 107),Z1372,Z1372⟩,⟨Z2348,Z6138,Z2348,Z2348⟩,⟨Z3454,(R Z7077 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3710,(R Z7401 u28 28),(R u65 Z30 65)⟩,⟨Z804,(R Z4906 u84 84),Z804,Z804⟩,⟨(R u1 Z1674 1),Z5431,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2661,Z6630,Z2661,Z2661⟩⟩,⟨⟨Z290,Z3880,(R Z7625 u104 104),Z290⟩,⟨Z983,(R Z5029 u48 48),Z983,Z983⟩,⟨Z1860,(R Z5663 u107 107),Z1860,Z1860⟩,⟨(R u57 Z2935 57),Z6790,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4203,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1169 71),(R Z5155 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2141,(R Z5843 u48 48),Z2141,Z2141⟩,⟨Z3318,Z6895,Z3318,Z3318⟩⟩,⟨⟨Z657,Z4464,Z657,Z657⟩,⟨(R u76 Z1426 76),(R Z5283 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u63 Z2415 63),Z6226,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3509,(R Z7128 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3775,(R Z7469 u104 104),(R u65 Z62 65)⟩,⟨(R u65 Z853 65),Z4929,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1734 u38 38),Z5471,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2689 u56 56),(R Z6721 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4052 u84 84),(R Z7734 u28 28),(R u71 Z318 71)⟩,⟨(R u93 Z1060 93),(R Z5063 u84 84),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1923,(R Z5688 u48 48),Z1923,Z1923⟩,⟨(R u121 Z2961 121),Z6817,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z506,Z4248,Z506,Z506⟩,⟨Z1210,(R (R Z5181 u84 84) u114 114),Z1210,Z1210⟩,⟨(R Z2212 u44 44),Z5998,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3355,Z6939,Z3355,Z3355⟩⟩,⟨⟨Z692,(R Z4562 u48 48),Z692,Z692⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5319 u90 90),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2507,Z6350,Z2507,Z2507⟩,⟨Z3546,Z7176,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3808,(R Z7525 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4954,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1788,Z5588,Z1788,Z1788⟩,⟨Z2761,Z6746,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z335 7),(R Z4099 u114 114),(R Z7777 u104 104),(R u7 Z335 7)⟩,⟨(R Z1102 u30 30),(R (R Z5083 u84 84) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1992 7),Z5766,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6845 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4296 u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5214,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2310,Z6066,Z2310,Z2310⟩,⟨Z3413,(R Z6994 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z722 7),(R Z4623 u48 48),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1580 93),(R (R Z5354 u90 90) u107 107),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2582,Z6418,Z2582,Z2582⟩,⟨Z3611,(R Z7250 u28 28),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3663,(R Z7327 u104 104),(R u1 Z18 1)⟩,⟨(R u76 Z785 76),(R Z4679 u114 114),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1649,(R Z5393 u90 90),Z1649,Z1649⟩,⟨Z2646,(R Z6538 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3862,(R Z7590 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z964 u84 84),(R Z4996 u114 114),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1834,(R Z5625 u48 48),Z1834,Z1834⟩,⟨(R u120 Z2855 120),Z6770,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4163 u48 48) u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1139 7),(R Z5128 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),(R Z5809 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3205 126),(R Z6877 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u93 Z628 93),Z4432,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1378,Z5254,Z1378,Z1378⟩,⟨(R u126 Z2377 126),Z6158,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3469,Z7086,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,(R Z7413 u28 28),(R u65 Z34 65)⟩,⟨(R u1 Z817 1),(R (R Z4912 u84 84) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),(R Z5437 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2665,Z6650,Z2665,Z2665⟩⟩,⟨⟨Z294,Z3884,Z7671,Z294⟩,⟨(R Z994 u28 28),(R (R Z5036 u48 48) u114 114),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1885,Z5667,Z1885,Z1885⟩,⟨(R u57 Z2941 57),(R Z6796 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z459,Z4215,Z459,Z459⟩,⟨(R u71 Z1175 71),(R (R Z5160 u84 84) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2160 u44 44),(R Z5858 u114 114),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3323,Z6900,Z3323,Z3323⟩⟩,⟨⟨(R Z673 u30 30),(R Z4480 u107 107),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5290,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2429,(R Z6254 u28 28),Z2429,Z2429⟩,⟨Z3519,(R Z7134 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3782,Z7494,(R u65 Z66 65)⟩,⟨Z864,Z4935,Z864,Z864⟩,⟨(R u102 Z1749 102),(R Z5481 u48 48),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u120 Z2709 120),Z6728,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4059 u90 90),(R Z7741 u28 28),(R u71 Z322 71)⟩,⟨Z1076,(R (R Z5067 u84 84) u114 114),Z1076,Z1076⟩,⟨(R u102 Z1968 102),(R Z5694 u114 114),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2965,(R Z6824 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R Z518 u12 12),(R Z4266 u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u120 Z1223 120),(R Z5195 u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6010 u104 104),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3373,(R Z6949 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z701,(R Z4567 u114 114),Z701,Z701⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5323 u90 90),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u57 Z2522 57),Z6366,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3563,Z7185,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z160,Z3821,(R Z7530 u28 28),Z160⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z4961,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1797,(R Z5592 u114 114),Z1797,Z1797⟩,⟨(R (R Z2769 u118 118) u125 125),Z6750,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),Z4115,Z7830,(R u7 Z339 7)⟩,⟨Z1107,(R Z5090 u84 84),Z1107,Z1107⟩,⟨(R u7 Z1997 7),(R Z5772 u48 48),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),(R Z6851 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4300 u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5218,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2321 u61 61),(R Z6082 u104 104),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3425,(R Z7028 u104 104),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z736 71),Z4632,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1585,(R Z5358 u90 90),Z1585,Z1585⟩,⟨Z2613,Z6446,Z2613,Z2613⟩,⟨Z3616,(R Z7267 u104 104),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,Z7298,(R u1 Z4 1)⟩,⟨(R u71 Z746 71),(R (R Z4651 u48 48) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1614,(R (R Z5376 u90 90) u114 114),Z1614,Z1614⟩,⟨Z2625,Z6470,Z2625,Z2625⟩⟩,⟨⟨(R Z166 u12 12),Z3833,Z7551,(R Z166 u12 12)⟩,⟨Z926,(R Z4982 u107 107),Z926,Z926⟩,⟨(R Z1816 u107 107),Z5609,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u62 Z2790 62),Z6755,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4130 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1116,(R Z5097 u84 84),Z1116,Z1116⟩,⟨(R u71 Z2022 71),Z5784,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3071,(R Z6858 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z589 76),Z4331,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1358,Z5239,Z1358,Z1358⟩,⟨Z2336,Z6110,Z2336,Z2336⟩,⟨Z3443,(R Z7058 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3689,Z7346,(R u65 Z23 65)⟩,⟨(R u76 Z796 76),Z4695,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1658 u128 128),(R (R Z5401 u48 48) u90 90),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2652,(R Z6562 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R Z270 u38 38),Z3873,(R Z7596 u28 28),(R Z270 u38 38)⟩,⟨Z971,Z5016,Z971,Z971⟩,⟨Z1847,(R Z5633 u48 48),Z1847,Z1847⟩,⟨(R Z2877 u127 127),Z6779,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4171 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1148 7),(R Z5136 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2115 121),(R Z5821 u48 48),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u63 Z3231 63),Z6888,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z638,(R Z4443 u48 48),Z638,Z638⟩,⟨Z1387,(R Z5271 u114 114),Z1387,Z1387⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6182,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3489,Z7100,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,(R Z7439 u104 104),(R u1 Z39 1)⟩,⟨(R u1 Z828 1),(R Z4917 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1704 65),Z5450,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2674,Z6713,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z309 7),Z3923,(R Z7695 u28 28),(R u7 Z309 7)⟩,⟨Z1046,(R Z5043 u114 114),Z1046,Z1046⟩,⟨(R u102 Z1898 102),(R Z5675 u107 107),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u121 Z2949 121),Z6807,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4231 u114 114),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1194,(R Z5170 u84 84),Z1194,Z1194⟩,⟨Z2187,Z5970,Z2187,Z2187⟩,⟨Z3333,(R Z6922 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z679,(R Z4490 u114 114),Z679,Z679⟩,⟨(R u93 Z1481 93),(R Z5298 u114 114),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R Z2451 u127 127),(R Z6310 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3527,(R Z7153 u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3789,(R Z7512 u28 28),(R u65 Z71 65)⟩,⟨Z877,(R Z4944 u90 90),Z877,Z877⟩,⟨Z1767,(R Z5490 u48 48),Z1767,Z1767⟩,⟨Z2729,Z6737,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z328 71),(R Z4086 u107 107),(R Z7752 u28 28),(R u71 Z328 71)⟩,⟨Z1089,(R (R Z5075 u84 84) u90 90),Z1089,Z1089⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R Z5755 u107 107) u114 114),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6834 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z531,(R (R Z4286 u48 48) u90 90),Z531,Z531⟩,⟨(R u57 Z1239 57),(R (R Z5201 u48 48) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z6034,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3382,Z6957,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z707 7),Z4583,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1553,(R Z5344 u90 90),Z1553,Z1553⟩,⟨(R u121 Z2551 121),Z6390,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3570,Z7213,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3645,Z7313,(R u1 Z11 1)⟩,⟨Z754,(R Z4659 u48 48),Z754,Z754⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R (R Z5383 u48 48) u90 90) u107 107),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2635,(R Z6494 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3840,(R Z7568 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z938,Z4986,Z938,Z938⟩,⟨Z1821,Z5613,Z1821,Z1821⟩,⟨(R u63 Z2839 63),(R Z6759 u104 104),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4142 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1126 u118 118),(R Z5117 u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R Z2052 u38 38) u48 48),(R (R Z5797 u48 48) u107 107),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u108 Z3105 108),(R Z6864 u104 104),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4347 u114 114),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1365 u28 28),Z5243,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2345 u125 125),Z6126,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3449,Z7068,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3696,Z7370,(R u65 Z27 65)⟩,⟨Z800,Z4715,Z800,Z800⟩,⟨(R u1 Z1668 1),(R Z5408 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2658,Z6602,Z2658,Z2658⟩⟩,⟨⟨Z287,Z3877,(R Z7613 u104 104),Z287⟩,⟨Z977,(R (R Z5023 u107 107) u114 114),Z977,Z977⟩,⟨Z1854,(R Z5641 u114 114),Z1854,Z1854⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z6785,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4184 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1163 71),(R (R Z5151 u84 84) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2128 121),(R (R Z5838 u48 48) u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6892,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z652,Z4452,Z652,Z652⟩,⟨Z1391,(R (R Z5278 u48 48) u107 107),Z1391,Z1391⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6202,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3503,(R Z7118 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3741,(R Z7456 u104 104),(R u1 Z43 1)⟩,⟨(R u65 Z847 65),Z4924,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1720,(R Z5466 u48 48),Z1720,Z1720⟩,⟨Z2681,Z6717,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z315 7),Z3955,(R Z7713 u104 104),(R u7 Z315 7)⟩,⟨(R u93 Z1054 93),(R Z5058 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u102 Z1903 102),(R Z5681 u114 114),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2955 121),Z6812,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z481 76),Z4239,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1205 u56 56),(R (R Z5176 u48 48) u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2208,Z5986,Z2208,Z2208⟩,⟨Z3351,Z6932,Z3351,Z3351⟩⟩,⟨⟨Z685,Z4498,Z685,Z685⟩,⟨(R u93 Z1490 93),Z5308,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u108 Z2487 108),(R Z6330 u104 104),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3533,(R Z7165 u104 104),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3803,(R Z7522 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z884,(R Z4948 u90 90),Z884,Z884⟩,⟨Z1773,(R Z5497 u114 114),Z1773,Z1773⟩,⟨(R Z2743 u61 61),Z6742,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4095 u48 48),(R (R Z7760 u28 28) u104 104),(R u71 Z332 71)⟩,⟨Z1099,(R (R Z5080 u84 84) u90 90),Z1099,Z1099⟩,⟨(R u7 Z1986 7),(R Z5762 u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3020 57),(R Z6841 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4291 u90 90) u114 114),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5210,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2295,Z6050,Z2295,Z2295⟩,⟨Z3388,(R Z6966 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4599 u107 107) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u63 Z1571 63),(R Z5348 u90 90),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2576,Z6406,Z2576,Z2576⟩,⟨Z3579,Z7241,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3656,Z7320,(R u1 Z15 1)⟩,⟨(R Z779 u12 12),(R Z4668 u48 48),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1637,(R (R Z5388 u90 90) u107 107),Z1637,Z1637⟩,⟨Z2643,(R Z6514 u104 104),Z2643,Z2643⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3859,Z7586,(R u71 (R u65 Z221 65) 71)⟩,⟨Z943,(R Z4993 u107 107),Z943,Z943⟩,⟨Z1828,(R Z5620 u107 107),Z1828,Z1828⟩,⟨(R Z2848 u56 56),Z6765,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z387,(R (R Z4154 u84 84) u107 107),Z387,Z387⟩,⟨(R u7 Z1132 7),(R (R Z5121 u84 84) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2056 u38 38) u48 48) u56 56),(R (R Z5803 u107 107) u114 114),(R (R (R Z2056 u38 38) u48 48) u56 56),(R (R (R Z2056 u38 38) u48 48) u56 56)⟩,⟨(R u62 Z3189 62),Z6871,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R Z623 u29 29),Z4423,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1373,Z5250,Z1373,Z1373⟩,⟨(R u62 Z2354 62),Z6142,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3455,Z7082,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3712,Z7404,(R u65 Z31 65)⟩,⟨Z808,(R Z4908 u84 84),Z808,Z808⟩,⟨(R u65 Z1689 65),Z5433,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2662,(R Z6634 u104 104),Z2662,Z2662⟩⟩,⟨⟨(R u102 Z291 102),Z3881,Z7636,(R u102 Z291 102)⟩,⟨Z986,(R Z5030 u114 114),Z986,Z986⟩,⟨(R u108 Z1864 108),Z5664,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u57 Z2936 57),Z6791,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z436,Z4206,Z436,Z436⟩,⟨(R u71 Z1171 71),(R (R Z5157 u84 84) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2154,(R Z5845 u48 48),Z2154,Z2154⟩,⟨Z3319,(R Z6896 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z663,Z4474,Z663,Z663⟩,⟨Z1427,(R Z5285 u48 48),Z1427,Z1427⟩,⟨(R u63 Z2417 63),Z6230,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3512,(R Z7129 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3776,(R Z7474 u104 104),(R u65 Z63 65)⟩,⟨(R u65 Z854 65),(R Z4930 u48 48),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1735 u38 38),(R (R Z5474 u48 48) u107 107),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2691 u56 56),Z6723,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u71 Z319 71),Z4054,(R (R Z7736 u28 28) u104 104),(R u71 Z319 71)⟩,⟨(R u93 Z1064 93),(R (R Z5064 u84 84) u107 107),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u102 Z1955 102),(R Z5689 u48 48),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u121 Z2962 121),(R Z6819 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z512,(R Z4255 u90 90),Z512,Z512⟩,⟨(R u120 Z1212 120),(R Z5185 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2213 u44 44),Z6001,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3357,(R Z6941 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z695,(R Z4563 u48 48),Z695,Z695⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R Z5320 u48 48) u90 90),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u57 Z2509 57),Z6354,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3547,Z7179,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3809,(R (R Z7526 u28 28) u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z913 u84 84) u114 114),Z4958,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1789,(R Z5589 u107 107),Z1789,Z1789⟩,⟨Z2764,Z6747,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z336 7),Z4103,Z7779,(R u7 Z336 7)⟩,⟨Z1103,(R (R Z5084 u84 84) u90 90),Z1103,Z1103⟩,⟨(R u7 Z1993 7),(R (R Z5768 u48 48) u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6846 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z4297 u90 90),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5215 u48 48),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2316 u61 61),Z6070,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3415,(R (R Z6996 u28 28) u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z723 7),(R Z4627 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1581 93),(R Z5355 u90 90),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2584,Z6422,Z2584,Z2584⟩,⟨Z3613,(R (R Z7252 u28 28) u104 104),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,Z7332,(R u65 Z19 65)⟩,⟨Z788,(R Z4680 u114 114),Z788,Z788⟩,⟨(R Z1654 u128 128),(R Z5395 u90 90),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2647,(R Z6542 u28 28),Z2647,Z2647⟩⟩,⟨⟨Z247,Z3863,(R Z7591 u28 28),Z247⟩,⟨(R Z966 u84 84),Z4998,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1837,(R Z5626 u114 114),Z1837,Z1837⟩,⟨(R u120 Z2857 120),Z6771,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4166 u84 84) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1141 7),(R (R Z5129 u84 84) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2093 57),(R Z5812 u107 107),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3206 126),Z6884,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z629,(R Z4433 u107 107),Z629,Z629⟩,⟨Z1379,Z5256,Z1379,Z1379⟩,⟨(R u126 Z2380 126),Z6162,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3470,Z7088,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z35,Z3718,Z7416,Z35⟩,⟨(R u1 Z819 1),(R Z4913 u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1698 65),Z5441,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2666,(R Z6654 u104 104),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z302 7),Z3886,Z7672,(R u7 Z302 7)⟩,⟨(R Z995 u28 28),(R Z5037 u48 48),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R Z1893 u38 38),Z5668,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2945 57),Z6799,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z460,Z4223,Z460,Z460⟩,⟨Z1182,(R (R Z5161 u84 84) u107 107),Z1182,Z1182⟩,⟨Z2161,Z5954,Z2161,Z2161⟩,⟨Z3324,Z6910,Z3324,Z3324⟩⟩,⟨⟨(R Z675 u30 30),Z4482,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u93 Z1475 93),(R (R Z5292 u48 48) u114 114),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2431,Z6266,Z2431,Z2431⟩,⟨Z3521,(R Z7135 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3783,(R Z7496 u104 104),(R u65 Z67 65)⟩,⟨Z868,(R Z4937 u90 90),Z868,Z868⟩,⟨(R u102 Z1751 102),(R Z5482 u114 114),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R Z2716 u84 84) u114 114),Z6731,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u71 Z324 71),Z4061,(R (R Z7743 u28 28) u104 104),(R u71 Z324 71)⟩,⟨Z1077,(R Z5068 u84 84),Z1077,Z1077⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z5696 u114 114),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6826,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z519,(R Z4274 u90 90),Z519,Z519⟩,⟨(R u120 Z1224 120),(R Z5196 u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 Z2282 108),Z6018,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3375,Z6950,Z3375,Z3375⟩⟩,⟨⟨Z702,Z4571,Z702,Z702⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5325 u90 90),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u121 Z2544 121),Z6370,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3564,Z7195,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3823,(R Z7534 u104 104),(R Z162 u12 12)⟩,⟨Z917,Z4962,Z917,Z917⟩,⟨Z1803,Z5593,Z1803,Z1803⟩,⟨(R (R Z2770 u118 118) u125 125),Z6751,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4123 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1108,(R Z5092 u84 84),Z1108,Z1108⟩,⟨(R u71 Z2016 71),(R Z5774 u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3034 57),Z6853,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z4306 u90 90),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R Z1312 u28 28),Z5220,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2325,Z6090,Z2325,Z2325⟩,⟨Z3427,Z7039,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z739 71),Z4635,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u93 Z1590 93),(R Z5359 u90 90),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2616,Z6450,Z2616,Z2616⟩,⟨Z3617,(R Z7273 u104 104),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,Z7300,(R u1 Z5 1)⟩,⟨(R u71 Z748 71),(R Z4654 u48 48),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5377 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2626,(R Z6474 u104 104),Z2626,Z2626⟩⟩,⟨⟨(R u76 Z185 76),Z3835,(R Z7559 u104 104),(R u76 Z185 76)⟩,⟨Z928,Z4983,Z928,Z928⟩,⟨(R Z1817 u107 107),(R Z5610 u48 48),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2795 u38 38) u56 56),Z6756,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4131 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1119,(R Z5098 u84 84),Z1119,Z1119⟩,⟨(R u71 Z2023 71),(R (R Z5789 u48 48) u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3092 u44 44) u64 64),Z6860,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z4334 u107 107),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R Z1362 u28 28),(R Z5240 u48 48),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2339,Z6114,Z2339,Z2339⟩,⟨Z3445,Z7059,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3690,(R Z7355 u28 28),(R u65 Z24 65)⟩,⟨(R u76 Z797 76),Z4696,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1659,(R (R Z5403 u90 90) u114 114),Z1659,Z1659⟩,⟨Z2655,(R Z6566 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R Z271 u38 38),Z3874,Z7602,(R Z271 u38 38)⟩,⟨Z973,Z5017,Z973,Z973⟩,⟨Z1848,(R Z5634 u48 48),Z1848,Z1848⟩,⟨(R u120 Z2911 120),Z6780,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4172 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1149 7),(R (R Z5148 u84 84) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2117 121),(R Z5826 u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6889,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4447 u114 114),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1388,Z5272,Z1388,Z1388⟩,⟨(R u126 Z2390 126),Z6186,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3498,(R Z7102 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3737,(R Z7446 u28 28),(R u1 Z40 1)⟩,⟨(R u65 Z840 65),(R Z4919 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,Z5452,Z1712,Z1712⟩,⟨Z2675,Z6714,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z310 7),Z3927,Z7698,(R u7 Z310 7)⟩,⟨(R Z1049 u29 29),(R Z5045 u114 114),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u102 Z1899 102),(R Z5676 u107 107),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u121 Z2951 121),(R Z6808 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z473,(R Z4232 u114 114),Z473,Z473⟩,⟨Z1196,(R (R (R Z5172 u48 48) u84 84) u114 114),Z1196,Z1196⟩,⟨Z2202,Z5974,Z2202,Z2202⟩,⟨Z3337,Z6923,Z3337,Z3337⟩⟩,⟨⟨Z680,(R Z4492 u114 114),Z680,Z680⟩,⟨(R u93 Z1484 93),(R Z5299 u114 114),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6314,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3528,Z7156,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z88,Z3794,Z7515,Z88⟩,⟨Z879,(R (R Z4945 u48 48) u90 90),Z879,Z879⟩,⟨Z1768,(R Z5492 u48 48),Z1768,Z1768⟩,⟨Z2735,(R Z6738 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z329 71),Z4090,(R Z7753 u28 28),(R u71 Z329 71)⟩,⟨Z1095,(R (R Z5076 u84 84) u90 90),Z1095,Z1095⟩,⟨Z1977,(R Z5757 u107 107),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6837,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4287 u48 48) u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u57 Z1244 57),(R (R Z5202 u90 90) u114 114),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6038,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3384,Z6958,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4594 u48 48) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1558,(R (R Z5345 u48 48) u90 90),Z1558,Z1558⟩,⟨(R Z2556 u114 114),Z6394,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3572,(R Z7217 u28 28),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3647,Z7314,(R u1 Z12 1)⟩,⟨Z758,(R Z4665 u48 48),Z758,Z758⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5384 u90 90) u107 107) u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2637,Z6502,Z2637,Z2637⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3841,(R Z7578 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z940,Z4987,Z940,Z940⟩,⟨Z1822,Z5615,Z1822,Z1822⟩,⟨(R u63 Z2840 63),Z6761,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4144 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1127 u118 118),(R (R Z5118 u84 84) u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z2053 u38 38) u56 56),(R (R Z5798 u48 48) u107 107),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨Z3106,Z6866,Z3106,Z3106⟩⟩,⟨⟨Z599,Z4352,Z599,Z599⟩,⟨(R Z1366 u28 28),Z5245,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2346 u125 125),(R Z6130 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3451,(R Z7072 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3707,Z7377,(R u65 Z28 65)⟩,⟨(R u76 Z802 76),(R Z4904 u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u1 Z1669 1),(R Z5410 u90 90),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2659,(R Z6610 u104 104),Z2659,Z2659⟩⟩,⟨⟨(R u102 Z288 102),Z3878,(R Z7618 u104 104),(R u102 Z288 102)⟩,⟨Z980,(R Z5025 u107 107),Z980,Z980⟩,⟨(R u108 Z1858 108),Z5645,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),Z6786,(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4190 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1165 71),(R Z5152 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2131 u107 107),(R (R Z5839 u48 48) u114 114),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6893,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z653,Z4455,Z653,Z653⟩,⟨Z1392,(R (R Z5279 u107 107) u114 114),Z1392,Z1392⟩,⟨Z2401,Z6206,Z2401,Z2401⟩,⟨Z3505,Z7121,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,Z7461,(R u1 Z44 1)⟩,⟨(R u65 Z849 65),Z4925,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1726,(R Z5467 u114 114),Z1726,Z1726⟩,⟨Z2682,Z6718,Z2682,Z2682⟩⟩,⟨⟨(R u7 Z316 7),(R Z4049 u84 84),Z7716,(R u7 Z316 7)⟩,⟨Z1056,(R Z5060 u84 84),Z1056,Z1056⟩,⟨(R u102 Z1905 102),Z5685,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z2956 121),(R Z6813 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z491 u90 90),Z4240,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1206 u56 56),(R (R Z5178 u84 84) u114 114),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2209,(R Z5990 u28 28),Z2209,Z2209⟩,⟨Z3352,(R Z6936 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z686,Z4506,Z686,Z686⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5315 u90 90),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u108 Z2493 108),Z6342,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3534,(R Z7166 u104 104),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3805,(R Z7523 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z887,(R Z4950 u90 90),Z887,Z887⟩,⟨Z1779,Z5499,Z1779,Z1779⟩,⟨(R Z2744 u61 61),(R Z6743 u104 104),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4096 u48 48),(R (R Z7762 u28 28) u104 104),(R u71 Z333 71)⟩,⟨(R Z1100 u30 30),(R (R (R Z5081 u48 48) u84 84) u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1987 7),Z5763,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3021 57),(R Z6842 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R (R Z4292 u90 90) u114 114),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R u121 Z1276 121),Z5212,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2296,Z6054,Z2296,Z2296⟩,⟨Z3390,(R Z6982 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z719 7),(R Z4603 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u63 Z1572 63),(R Z5350 u90 90),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2579,(R Z6409 u28 28),Z2579,Z2579⟩,⟨Z3609,(R Z7243 u104 104),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3658,(R Z7322 u28 28),(R u1 Z16 1)⟩,⟨(R (R Z780 u12 12) u48 48),(R Z4675 u114 114),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1640,(R (R Z5390 u48 48) u90 90),Z1640,Z1640⟩,⟨Z2644,Z6522,Z2644,Z2644⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3860,(R Z7588 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z958,Z4994,Z958,Z958⟩,⟨Z1830,(R Z5621 u107 107),Z1830,Z1830⟩,⟨(R u120 Z2852 120),Z6767,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4160 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1135 7),(R Z5122 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,(R (R Z5805 u107 107) u114 114),Z2083,Z2083⟩,⟨(R u62 Z3191 62),(R Z6875 u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z624 u29 29),Z4430,(R Z624 u29 29),(R Z624 u29 29)⟩,⟨Z1375,(R Z5251 u48 48),Z1375,Z1375⟩,⟨(R u62 Z2358 62),Z6146,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3456,Z7084,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3713,(R Z7406 u104 104),(R u65 Z32 65)⟩,⟨Z811,(R Z4909 u84 84),Z811,Z811⟩,⟨(R u65 Z1692 65),(R Z5434 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2663,Z6642,Z2663,Z2663⟩⟩,⟨⟨(R u102 Z292 102),Z3882,(R (R Z7647 u28 28) u104 104),(R u102 Z292 102)⟩,⟨Z989,Z5032,Z989,Z989⟩,⟨(R Z1867 u104 104),(R Z5665 u48 48),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u57 Z2939 57),Z6793,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z440,Z4208,Z440,Z440⟩,⟨(R u71 Z1172 71),(R (R (R Z5158 u48 48) u84 84) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2157 u44 44),(R Z5848 u48 48),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3321,Z6898,Z3321,Z3321⟩⟩,⟨⟨Z665,Z4475,Z665,Z665⟩,⟨(R u76 Z1430 76),(R Z5286 u114 114),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u63 Z2418 63),Z6238,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3515,(R Z7130 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3778,Z7490,(R u65 Z64 65)⟩,⟨(R u65 Z856 65),(R Z4931 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1739 102),(R (R Z5475 u107 107) u114 114),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u120 Z2697 120),Z6724,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u71 Z320 71),Z4055,(R Z7738 u28 28),(R u71 Z320 71)⟩,⟨(R u93 Z1067 93),(R Z5065 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u102 Z1957 102),(R Z5691 u48 48),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2963 121),Z6821,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4262 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u120 Z1217 120),(R Z5188 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u108 Z2279 108),Z6002,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3359,Z6946,Z3359,Z3359⟩⟩,⟨⟨Z699,(R Z4564 u48 48),Z699,Z699⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5321 u90 90) u114 114),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u57 Z2512 57),Z6358,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3550,Z7181,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3811,(R Z7528 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z4959 u48 48),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1790,Z5590,Z1790,Z1790⟩,⟨(R (R Z2766 u118 118) u125 125),Z6748,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),Z4106,Z7795,(R u7 Z337 7)⟩,⟨Z1104,(R (R Z5086 u84 84) u90 90),Z1104,Z1104⟩,⟨(R u7 Z1995 7),(R Z5769 u48 48),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6848,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z4298 u90 90),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1296,(R Z5216 u114 114),Z1296,Z1296⟩,⟨(R Z2318 u61 61),Z6074,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3422,(R Z7011 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z725 7),(R Z4628 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1582 93),(R (R Z5356 u48 48) u90 90),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2585,(R Z6430 u104 104),Z2585,Z2585⟩,⟨Z3614,(R Z7255 u28 28),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3666,(R Z7333 u28 28),(R u65 Z20 65)⟩,⟨(R u76 Z790 76),(R Z4686 u114 114),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1655 u128 128),(R (R (R Z5397 u48 48) u90 90) u114 114),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2648,(R Z6546 u28 28),Z2648,Z2648⟩⟩,⟨⟨Z261,Z3864,(R (R Z7592 u28 28) u104 104),Z261⟩,⟨(R Z967 u84 84),Z5000,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1839 u44 44),Z5628,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u120 Z2858 120),Z6773,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4167 u84 84) u114 114),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u7 Z1143 7),(R (R Z5131 u48 48) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2095 57),(R (R Z5817 u48 48) u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3209 126),Z6885,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u93 Z631 93),(R Z4436 u107 107),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1381,(R Z5268 u107 107),Z1381,Z1381⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6166,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3471,(R Z7090 u104 104),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3721,(R Z7418 u104 104),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),(R (R Z4914 u48 48) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1700 65),(R Z5445 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2668,(R Z6678 u104 104),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z304 7),Z3899,(R Z7689 u28 28),(R u7 Z304 7)⟩,⟨(R Z996 u28 28),(R Z5038 u48 48),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z1894 u38 38),Z5670,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z2946 57),(R Z6801 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4225 u48 48),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1183,(R (R Z5163 u84 84) u107 107),Z1183,Z1183⟩,⟨(R Z2162 u44 44),Z5958,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3326,(R Z6912 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R Z676 u30 30),(R Z4486 u48 48),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u93 Z1476 93),(R Z5293 u48 48),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6294,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3522,Z7145,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3784,Z7499,(R u65 Z68 65)⟩,⟨Z869,(R Z4939 u90 90),Z869,Z869⟩,⟨(R u102 Z1756 102),Z5484,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2719,Z6733,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z325 71),Z4071,(R Z7748 u28 28),(R u71 Z325 71)⟩,⟨Z1079,(R Z5069 u84 84),Z1079,Z1079⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z5700,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6829 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4275 u90 90),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u120 Z1228 120),(R Z5198 u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z6022,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3376,Z6952,Z3376,Z3376⟩⟩,⟨⟨Z703,Z4574,Z703,Z703⟩,⟨(R u126 Z1541 126),(R Z5340 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2547 121),Z6374,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3566,(R Z7197 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3824,(R Z7541 u104 104),(R Z163 u12 12)⟩,⟨Z921,Z4964,Z921,Z921⟩,⟨(R Z1813 u107 107),Z5594,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2771 u125 125),Z6752,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4124 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1110,(R Z5094 u84 84),Z1110,Z1110⟩,⟨(R u71 Z2018 71),(R Z5775 u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3046 121),Z6854,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4307 u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5235,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2330,Z6094,Z2330,Z2330⟩,⟨Z3428,Z7046,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z740 71),Z4642,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u93 Z1591 93),(R Z5361 u90 90),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2619,(R Z6454 u28 28),Z2619,Z2619⟩,⟨Z3619,Z7293,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3642,Z7307,(R u1 Z6 1)⟩,⟨(R u71 Z749 71),(R Z4655 u48 48),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5378 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2632,Z6486,Z2632,Z2632⟩⟩,⟨⟨(R Z190 u84 84),Z3837,(R Z7560 u104 104),(R Z190 u84 84)⟩,⟨Z932,(R Z4984 u48 48),Z932,Z932⟩,⟨Z1818,(R Z5611 u114 114),Z1818,Z1818⟩,⟨Z2825,Z6757,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z362 71),(R Z4132 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1124 u118 118),(R Z5100 u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2024 u104 104),(R Z5794 u107 107),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6861,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z4342 u48 48),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R Z1363 u28 28),(R Z5241 u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2342 u125 125),Z6118,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3446,Z7062,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3691,(R (R Z7357 u28 28) u104 104),(R u65 Z25 65)⟩,⟨Z798,Z4703,Z798,Z798⟩,⟨(R u1 Z1663 1),(R (R Z5404 u90 90) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2656,Z6574,Z2656,Z2656⟩⟩,⟨⟨Z285,Z3875,Z7605,Z285⟩,⟨Z974,Z5019,Z974,Z974⟩,⟨(R u108 Z1852 108),(R Z5636 u48 48),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),Z6782,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4176 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1158 71),(R Z5149 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2119 121),Z5830,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6890,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4448 u114 114),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1389,Z5273,Z1389,Z1389⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z6194 u28 28),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3500,Z7110,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3738,(R (R Z7448 u28 28) u104 104),(R u1 Z41 1)⟩,⟨(R u65 Z843 65),(R Z4921 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1714,(R Z5464 u107 107),Z1714,Z1714⟩,⟨Z2676,Z6715,Z2676,Z2676⟩⟩,⟨⟨(R u7 Z312 7),(R Z3939 u107 107),Z7705,(R u7 Z312 7)⟩,⟨(R u93 Z1051 93),Z5049,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u102 Z1900 102),(R Z5678 u107 107),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u121 Z2952 121),Z6810,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z477 76),Z4235,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1199,(R (R Z5173 u48 48) u84 84),Z1199,Z1199⟩,⟨Z2204,Z5978,Z2204,Z2204⟩,⟨Z3339,Z6925,Z3339,Z3339⟩⟩,⟨⟨Z682,Z4494,Z682,Z682⟩,⟨(R u93 Z1485 93),(R Z5301 u114 114),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6318,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3530,Z7157,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3799,(R Z7517 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨Z881,(R (R Z4946 u90 90) u114 114),Z881,Z881⟩,⟨Z1770,(R Z5494 u114 114),Z1770,Z1770⟩,⟨(R Z2740 u61 61),Z6740,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z330 71),Z4091,(R (R Z7754 u28 28) u104 104),(R u71 Z330 71)⟩,⟨(R Z1097 u30 30),(R (R Z5078 u84 84) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1981 7),(R Z5759 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3018,(R Z6839 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4288 u48 48) u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u57 Z1245 57),(R Z5204 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z6042,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3385,(R Z6961 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4595 u48 48) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u63 Z1560 63),(R (R Z5346 u90 90) u114 114),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2572,Z6398,Z2572,Z2572⟩,⟨Z3574,Z7220,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3649,(R Z7315 u104 104),(R u1 Z13 1)⟩,⟨Z761,(R Z4666 u48 48),Z761,Z761⟩,⟨Z1634,(R (R Z5385 u90 90) u107 107),Z1634,Z1634⟩,⟨Z2640,Z6506,Z2640,Z2640⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3854,Z7581,(R u7 (R u1 Z206 1) 7)⟩,⟨Z941,Z4989,Z941,Z941⟩,⟨Z1824,(R (R Z5618 u48 48) u107 107),Z1824,Z1824⟩,⟨(R u63 Z2842 63),Z6762,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4150 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1128 u118 118),(R Z5119 u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R (R Z2054 u38 38) u48 48) u56 56),(R (R Z5800 u48 48) u107 107),(R (R (R Z2054 u38 38) u48 48) u56 56),(R (R (R Z2054 u38 38) u48 48) u56 56)⟩,⟨(R u108 Z3117 108),Z6867,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z620 u29 29),Z4364,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1369,Z5248,Z1369,Z1369⟩,⟨(R Z2347 u125 125),Z6134,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3452,Z7073,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3708,(R Z7378 u104 104),(R u65 Z29 65)⟩,⟨(R u76 Z803 76),(R (R Z4905 u84 84) u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u1 Z1672 1),(R Z5413 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2660,Z6622,Z2660,Z2660⟩⟩,⟨⟨(R u102 Z289 102),Z3879,(R Z7624 u104 104),(R u102 Z289 102)⟩,⟨Z982,(R Z5027 u107 107),Z982,Z982⟩,⟨(R u108 Z1859 108),Z5648,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R Z6788 u104 104),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4191 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1167 71),(R Z5153 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2136,(R (R Z5841 u48 48) u114 114),Z2136,Z2136⟩,⟨Z3317,Z6894,Z3317,Z3317⟩⟩,⟨⟨Z654,Z4463,Z654,Z654⟩,⟨Z1393,(R Z5280 u107 107),Z1393,Z1393⟩,⟨(R u63 Z2413 63),(R Z6214 u104 104),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3506,(R Z7123 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R Z7463 u104 104),(R u1 Z45 1)⟩,⟨(R u65 Z851 65),Z4927,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1732,Z5469,Z1732,Z1732⟩,⟨Z2686,Z6720,Z2686,Z2686⟩⟩,⟨⟨(R u7 Z317 7),(R Z4051 u84 84),(R Z7718 u104 104),(R u7 Z317 7)⟩,⟨(R u93 Z1058 93),(R Z5061 u84 84),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1914,(R (R Z5687 u48 48) u114 114),Z1914,Z1914⟩,⟨(R u121 Z2957 121),Z6816,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z493,Z4247,Z493,Z493⟩,⟨(R Z1207 u56 56),(R (R Z5179 u84 84) u114 114),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2210 u44 44),Z5994,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3353,Z6937,Z3353,Z3353⟩⟩,⟨⟨Z689,Z4559,Z689,Z689⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5317 u90 90),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6346,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3545,Z7174,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3806,(R Z7524 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z911 u84 84) u90 90),Z4953,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1787,Z5501,Z1787,Z1787⟩,⟨(R Z2745 u61 61),Z6745,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z334,(R Z4098 u114 114),Z7769,Z334⟩,⟨(R Z1101 u30 30),(R (R (R Z5082 u84 84) u90 90) u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1990 7),Z5764,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3022 57),(R (R Z6843 u28 28) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4295 u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u121 Z1277 121),(R Z5213 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2306,(R Z6062 u28 28),Z2306,Z2306⟩,⟨Z3412,Z6985,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z720 7),(R Z4615 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1574 u29 29),(R Z5353 u90 90),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2581,(R Z6410 u28 28),Z2581,Z2581⟩,⟨Z3610,Z7246,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3661,Z7325,(R u1 Z17 1)⟩,⟨(R (R Z783 u12 12) u48 48),(R Z4676 u114 114),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1643,(R (R Z5391 u90 90) u114 114),Z1643,Z1643⟩,⟨Z2645,(R Z6534 u28 28),Z2645,Z2645⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3861,(R Z7589 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z961,(R Z4995 u48 48),Z961,Z961⟩,⟨Z1831,(R Z5623 u107 107),Z1831,Z1831⟩,⟨(R u120 Z2854 120),(R Z6769 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4162 u48 48) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1137 7),(R Z5123 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),(R Z5807 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z6876 u104 104),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z625 u29 29),Z4431,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1376,(R Z5252 u114 114),Z1376,Z1376⟩,⟨(R u62 Z2367 62),(R Z6150 u104 104),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3458,(R Z7085 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3715,Z7409,(R u65 Z33 65)⟩,⟨(R u1 Z814 1),(R Z4911 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),(R Z5436 u48 48),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2664,Z6646,Z2664,Z2664⟩⟩,⟨⟨(R u102 Z293 102),Z3883,(R Z7668 u104 104),(R u102 Z293 102)⟩,⟨(R Z992 u28 28),Z5034,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1871,(R Z5666 u114 114),Z1871,Z1871⟩,⟨(R u57 Z2940 57),Z6795,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z446,Z4214,Z446,Z446⟩,⟨(R u71 Z1174 71),(R (R (R Z5159 u84 84) u107 107) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2159 u44 44),(R Z5855 u114 114),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3322,Z6899,Z3322,Z3322⟩⟩,⟨⟨Z667,(R Z4478 u107 107),Z667,Z667⟩,⟨(R u76 Z1439 76),Z5288,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u63 Z2420 63),Z6242,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3517,(R (R Z7132 u28 28) u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3780,(R Z7491 u28 28),(R u65 Z65 65)⟩,⟨Z859,Z4933,Z859,Z859⟩,⟨(R u102 Z1743 102),(R Z5479 u107 107),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u120 Z2698 120),(R Z6726 u104 104),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4058 u90 90),(R Z7739 u28 28),(R u71 Z321 71)⟩,⟨Z1072,(R (R Z5066 u48 48) u84 84),Z1072,Z1072⟩,⟨(R u102 Z1959 102),(R Z5693 u114 114),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6822,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4263 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1222,(R Z5193 u90 90),Z1222,Z1222⟩,⟨(R u108 Z2280 108),Z6006,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3372,Z6947,Z3372,Z3372⟩⟩,⟨⟨Z700,(R Z4566 u114 114),Z700,Z700⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5322 u90 90),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u57 Z2518 57),(R Z6362 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3551,(R Z7183 u104 104),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z141,Z3818,(R Z7529 u28 28),Z141⟩,⟨(R (R Z915 u90 90) u114 114),(R Z4960 u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1791,(R Z5591 u48 48),Z1791,Z1791⟩,⟨(R (R Z2767 u118 118) u125 125),Z6749,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),Z4114,(R Z7810 u104 104),(R u7 Z338 7)⟩,⟨Z1105,(R Z5089 u84 84),Z1105,Z1105⟩,⟨(R u7 Z1996 7),(R Z5770 u48 48),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3032 57),Z6850,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z4299 u90 90),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5217,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2320 u61 61),Z6078,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3424,(R Z7017 u104 104),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z733 71),Z4631,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1584,(R (R Z5357 u90 90) u114 114),Z1584,Z1584⟩,⟨Z2586,Z6438,Z2586,Z2586⟩,⟨Z3615,Z7262,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3668,Z7336,(R u65 Z21 65)⟩,⟨Z794,(R Z4687 u114 114),Z794,Z794⟩,⟨(R Z1656 u128 128),(R (R Z5398 u48 48) u90 90),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2649,(R (R Z6550 u28 28) u104 104),Z2649,Z2649⟩⟩,⟨⟨Z268,Z3866,(R Z7594 u28 28),Z268⟩,⟨(R Z968 u84 84),(R Z5014 u48 48),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1842 u44 44),Z5630,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2863,(R Z6774 u104 104),Z2863,Z2863⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4168 u84 84) u114 114),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1145 7),(R (R Z5132 u84 84) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2097 57),(R Z5818 u48 48),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z6886,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u93 Z635 93),Z4439,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1384,Z5269,Z1384,Z1384⟩,⟨(R u126 Z2384 126),Z6174,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3472,Z7093,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,Z7427,(R u1 Z37 1)⟩,⟨(R u1 Z825 1),(R (R Z4915 u84 84) u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1701 65),(R Z5447 u48 48),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2669,(R Z6682 u104 104),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z305 7),(R Z3903 u84 84),(R Z7690 u28 28),(R u7 Z305 7)⟩,⟨Z1023,(R Z5040 u48 48),Z1023,Z1023⟩,⟨(R Z1895 u38 38),(R (R Z5673 u48 48) u107 107),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u57 Z2947 57),Z6804,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4226 u48 48),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1187,(R (R Z5165 u48 48) u84 84),Z1187,Z1187⟩,⟨(R u108 Z2173 108),Z5962,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3327,Z6918,Z3327,Z3327⟩⟩,⟨⟨(R Z677 u30 30),(R Z4487 u48 48),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u93 Z1478 93),(R Z5294 u48 48),(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨(R Z2449 u107 107),Z6298,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3524,(R Z7147 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3786,(R Z7502 u28 28),(R u65 Z69 65)⟩,⟨Z873,(R Z4940 u90 90),Z873,Z873⟩,⟨(R Z1762 u114 114),Z5486,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2720,Z6734,Z2720,Z2720⟩⟩,⟨⟨(R u71 Z326 71),Z4074,(R (R Z7749 u28 28) u104 104),(R u71 Z326 71)⟩,⟨Z1082,(R Z5071 u84 84),Z1082,Z1082⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z5703,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6831,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4283 u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1229 u84 84),(R (R Z5199 u90 90) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6026,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3378,Z6953,Z3378,Z3378⟩⟩,⟨⟨Z704,Z4575,Z704,Z704⟩,⟨(R u126 Z1542 126),(R Z5342 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2548 121),Z6378,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3568,(R Z7205 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z164,Z3825,(R Z7547 u104 104),Z164⟩,⟨Z922,Z4979,Z922,Z922⟩,⟨Z1814,Z5596,Z1814,Z1814⟩,⟨(R u62 Z2777 62),Z6753,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4127 u84 84) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1113,(R (R Z5095 u48 48) u84 84),Z1113,Z1113⟩,⟨(R u71 Z2019 71),(R Z5777 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3048 121),Z6856,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z4308 u90 90),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1341,Z5237,Z1341,Z1341⟩,⟨Z2332,Z6098,Z2332,Z2332⟩,⟨Z3430,(R Z7048 u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z742 71),Z4643,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1604 u127 127),(R Z5374 u90 90),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2620,Z6462,Z2620,Z2620⟩,⟨Z3620,Z7295,Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41442 ok41442)
