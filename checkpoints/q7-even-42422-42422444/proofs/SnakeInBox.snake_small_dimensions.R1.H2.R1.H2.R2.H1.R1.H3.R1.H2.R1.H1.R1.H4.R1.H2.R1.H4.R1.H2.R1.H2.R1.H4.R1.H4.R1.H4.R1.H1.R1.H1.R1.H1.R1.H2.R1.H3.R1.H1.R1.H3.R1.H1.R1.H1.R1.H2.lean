import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s39601 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309873) (lf 855758700689211400) (lf 57349)) (node (lf 11476983971) (lf 7822320290746845429784) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289221) (lf 1026922976333217846) (lf 117111747289221) (lf 117111747289221)) (node (lf 107598678058756990325784612) (lf 134702523580428) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 352267) (lf 3440993) (lf 828753600833699860) (lf 352267)) (node (lf 26941055131661) (lf 119859250413626) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832738445) (lf 7822320309438543102010) (lf 14832738445) (lf 14832738445)) (node (lf 13503516619794991923246) (lf 1130514567882424352) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12013723795) (lf 11543085067) (lf 6494001601647080685604) (lf 12013723795)) (node (lf 3959857203) (lf 864785690750517292) (lf 3959857203) (lf 3959857203)) (node (lf 1098999269653364932) (lf 8412697192288196706376) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2089207) (lf 138000118644778) (lf 2089207) (lf 2089207))) (node (node (lf 102815008776339) (lf 1117002667811340360) (lf 96764003139632) (lf 102815008776339)) (node (lf 140200551866543) (lf 116553870131252) (lf 140200551866543) (lf 140200551866543)) (node (lf 14832804045) (lf 1144034160576118874) (lf 14832804045) (lf 14832804045)) (node (lf 3162371) (lf 5534689829625983565832) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204359) (lf 3277119) (lf 5682263784414951669772) (lf 1204359)) (node (lf 125905692565637) (lf 9150593950447406153752) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259987013) (lf 981894675969933366) (lf 57729259987013) (lf 57729259987013)) (node (lf 61029808136231) (lf 1103478675661520916) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112161729912964) (lf 3506539) (lf 6493992586751244533782) (lf 112161729912964)) (node (lf 103915728511117) (lf 139650862661696) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040845519) (lf 981886980462428218) (lf 16040845519) (lf 16040845519)) (node (lf 958563) (lf 138001058660388) (lf 958563) (lf 958563))) (node (node (lf 116558434312338) (lf 14630469639) (lf 792723701350400036) (lf 116558434312338)) (node (lf 65425170161703) (lf 1116987273641377836) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526426865737) (lf 8265096220299510841420) (lf 66526426865737) (lf 66526426865737)) (node (lf 1007707) (lf 12349038680) (lf 1007707) (lf 1007707))) (node (node (lf 6375596059) (lf 1035953267681312868) (lf 111063023157322) (lf 6375596059)) (node (lf 106115691389105) (lf 981890277923356724) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321375) (lf 1144050653250650218) (lf 15101321375) (lf 15101321375)) (node (lf 3227913) (lf 675614716802023432) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630683653) (lf 3227975) (lf 7453178237092054122508) (lf 4630683653)) (node (lf 126455045701766) (lf 11543593004) (lf 126455045701766) (lf 126455045701766)) (node (lf 58829040083011) (lf 1117009263874179126) (lf 58829040083011) (lf 58829040083011)) (node (lf 7047258185) (lf 1130514567211335702) (lf 7047258185) (lf 7047258185))) (node (node (lf 1695903) (lf 3473785) (lf 6493992588950267789338) (lf 1695903)) (node (lf 7449468971) (lf 136353133035596) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 918839884214009920) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 1103475378334548006) (lf 2007251) (lf 2007251))) (node (node (lf 13745439023113) (lf 900814492534374444) (lf 7453277330577507614758) (lf 13745439023113)) (node (lf 11585104751532957909034) (lf 8486403088396713525292) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 52232909905947) (lf 1117004865827848268) (lf 52232909905947) (lf 52232909905947)) (node (lf 2007277) (lf 138001863475268) (lf 2007277) (lf 2007277))) (node (node (lf 35736342749209) (lf 123155503644696) (lf 999906875724726340) (lf 35736342749209)) (node (lf 1597507) (lf 112157300195380) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348696) (lf 1130493675550572552) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3277077) (lf 828752500516749320) (lf 3277077) (lf 3277077)))) (node (node (node (lf 581639) (lf 3539285) (lf 101164465717260) (lf 581639)) (node (lf 1400875) (lf 12482723894) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 126450951569462) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742797) (lf 137999044902938) (lf 7315742797) (lf 7315742797))) (node (node (lf 1187977) (lf 3473791) (lf 828759099197227040) (lf 1187977)) (node (lf 35737416622125) (lf 126458870415456) (lf 35737416622125) (lf 35737416622125)) (node (lf 1744981) (lf 1116998268758081600) (lf 1744981) (lf 1744981)) (node (lf 958549) (lf 137999850078246) (lf 958549) (lf 958549))) (node (node (lf 88520954912905) (lf 102263641554998) (lf 91266445148198) (lf 88520954912905)) (node (lf 12953559213) (lf 8412697176895033917484) (lf 12953559213) (lf 12953559213)) (node (lf 9224371956933029675162) (lf 9371972926716181774420) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140203773386943) (lf 1103512764146368586) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1008894837821472912) (lf 1008889885857579032) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 55531042086981) (lf 1117015860944044084) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913024035) (lf 1130525561388253192) (lf 6913024035) (lf 6913024035)) (node (lf 3244321) (lf 765686708141637640) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 155655) (lf 3473717) (lf 882780299661443080) (lf 155655)) (node (lf 15235113123) (lf 9150485864056349065240) (lf 15235113123) (lf 15235113123)) (node (lf 7822338331541218279556) (lf 1144016568389681206) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 130307497435301) (lf 1130511268005314572) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 9887652990688889487364) (lf 3375461) (lf 101165002440724) (lf 9887652990688889487364)) (node (lf 59926403915789) (lf 12483117114) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 8486403096093294919738) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 134700912672800) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220629) (lf 1105974) (lf 747687704002871332) (lf 1220629)) (node (lf 3959840803) (lf 1008900880973856812) (lf 3959840803) (lf 3959840803)) (node (lf 1098999269653250196) (lf 8412724213885960978504) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13872496543863466164312) (lf 138000521019440) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 102265185853586) (lf 1117004866834595916) (lf 909831590682116158) (lf 102265185853586)) (node (lf 1144019871287689374) (lf 7113982004) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 69825498701915) (lf 9150612004428334268512) (lf 69825498701915) (lf 69825498701915)) (node (lf 3252619) (lf 7453151213295266594824) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597587) (lf 3408193) (lf 6272559594774731063308) (lf 1597587)) (node (lf 125355399856260) (lf 9372062965723380514840) (lf 125355399856260) (lf 125355399856260)) (node (lf 57729259986953) (lf 109958276907062) (lf 57729259986953) (lf 57729259986953)) (node (lf 130857387704486) (lf 1130514567077117972) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 385055) (lf 3309935) (lf 792716002487304214) (lf 385055)) (node (lf 8707709976289488486564) (lf 123158724870216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1695945) (lf 1026922976736215098) (lf 1695945) (lf 1695945)) (node (lf 974931) (lf 1130511269615927332) (lf 974931) (lf 974931))) (node (node (lf 1237015) (lf 15033491552) (lf 101166076330020) (lf 1237015)) (node (lf 11437512780695877238806) (lf 8412553061706957799468) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287234073) (lf 9150539935839179931724) (lf 53332287234073) (lf 53332287234073)) (node (lf 2056379) (lf 138001460543550) (lf 2056379) (lf 2056379))) (node (node (lf 10805829787) (lf 1117019160485757030) (lf 122058139566174) (lf 10805829787)) (node (lf 106115557171377) (lf 1116998268757737524) (lf 106115557171377) (lf 106115557171377)) (node (lf 17114587355) (lf 138000118751274) (lf 17114587355) (lf 17114587355)) (node (lf 3195149) (lf 828747002958528520) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074084997) (lf 3457353) (lf 828752500785184780) (lf 11074084997)) (node (lf 2617548809) (lf 12482723892) (lf 2617548809) (lf 2617548809)) (node (lf 99739700883462732043010058) (lf 1035947767908483126) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030211084331) (lf 1130534358420930582) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1140957193) (lf 3219847) (lf 101165405241370) (lf 1140957193)) (node (lf 11879702699) (lf 125358553464916) (lf 11879702699) (lf 11879702699)) (node (lf 6107586627) (lf 8412670166292385923136) (lf 6107586627) (lf 6107586627)) (node (lf 2023635) (lf 101166210785318) (lf 2023635) (lf 2023635))) (node (node (lf 48929945346057) (lf 109960223064116) (lf 882806693175001126) (lf 48929945346057)) (node (lf 103916399648923) (lf 8265060173910305767468) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608357357961242) (lf 8412697198885266473044) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1941693) (lf 16442392646) (lf 1941693) (lf 1941693))) (node (node (lf 53330676293649) (lf 136349643374616) (lf 122052099637318) (lf 53330676293649)) (node (lf 5033746499) (lf 1008922871206674484) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401323098144) (lf 1103478674856214536) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3227927) (lf 738665111585325064) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1122313) (lf 3342681) (lf 909804097522712588) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 14227767350) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551661581) (lf 139646433312822) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315497005) (lf 1130494776672829472) (lf 7315497005) (lf 7315497005))) (node (node (lf 1204243) (lf 10201653272) (lf 882806692772347936) (lf 1204243)) (node (lf 4362477585) (lf 126459138850916) (lf 4362477585) (lf 4362477585)) (node (lf 51132995624981) (lf 8043699260418551283784) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007253) (lf 1103512761730449446) (lf 2007253) (lf 2007253))) (node (node (lf 6789122479188201341064) (lf 125353386082358) (lf 101166478983210) (lf 6789122479188201341064)) (node (lf 69823350956091) (lf 8412724198492798189612) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810525) (lf 1117009263874359380) (lf 1810525) (lf 1810525)) (node (lf 9445881521099197104318) (lf 138004682096728) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1008911880453030032) (lf 1143997876691959832) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 112713432342723) (lf 1117018059967332404) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369789603) (lf 1130485979237498892) (lf 15369789603) (lf 15369789603)) (node (lf 3260711) (lf 7010555456314998652936) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 286739) (lf 3408183) (lf 1071931485487415304) (lf 286739)) (node (lf 29140078338083) (lf 8265096191712208519192) (lf 29140078338083) (lf 29140078338083)) (node (lf 8412670172896167501956) (lf 1008911876090232886) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9003074083391570215076) (lf 1130514566540247052) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 9887797121270128132100) (lf 3506533) (lf 81369766608916) (lf 9887797121270128132100)) (node (lf 97318390292645) (lf 112163071557696) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 7822338323837052616762) (lf 6375989319) (lf 6375989319)) (node (lf 140203773452463) (lf 1103473179177041956) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10182836929063844724740) (lf 12482723851) (lf 765702101304426532) (lf 10182836929063844724740)) (node (lf 29140480991253) (lf 1116987273641361452) (lf 29140480991253) (lf 29140480991253)) (node (lf 14899888278) (lf 8486529204579442917448) (lf 14899888278) (lf 14899888278)) (node (lf 140754200477940) (lf 1130534360165761072) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 981886983952621714) (lf 116557293109332) (lf 1071961177267748926) (lf 981886983952621714)) (node (lf 1581121) (lf 900822184887795764) (lf 1581121) (lf 1581121)) (node (lf 12913153249393756454942) (lf 1117015860944126048) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3350935) (lf 5903633718300100444168) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3547567) (lf 7231790286609372577804) (lf 872488965)) (node (lf 3691307043) (lf 105564659515436) (lf 3691307043) (lf 3691307043)) (node (lf 57730333745161) (lf 1008918473160097846) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500755045) (lf 1130488178931875862) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1187975) (lf 3391859) (lf 101165136805910) (lf 1187975)) (node (lf 8707709976289488437388) (lf 136352864600136) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1843405) (lf 9371981919621785370682) (lf 1843405) (lf 1843405)) (node (lf 1007667) (lf 1130514568150859812) (lf 1007667) (lf 1007667))) (node (node (lf 10256632915856606773254) (lf 15435874315) (lf 909817290588504100) (lf 10256632915856606773254)) (node (lf 136352328261784) (lf 8265006130714777223212) (lf 136352328261784) (lf 136352328261784)) (node (lf 12691900403601361141784) (lf 8412724216084984234060) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 2105595) (lf 138001460822078) (lf 2105595) (lf 2105595))) (node (node (lf 10671579287) (lf 10200973336) (lf 104460584534078) (lf 10671579287)) (node (lf 141300197695665) (lf 1008916274136809524) (lf 141300197695665) (lf 141300197695665)) (node (lf 17114587343) (lf 1103458883646619656) (lf 17114587343) (lf 17114587343)) (node (lf 3211535) (lf 6125039683181291503624) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221601413) (lf 3391821) (lf 828753600296828940) (lf 13221601413)) (node (lf 7046750217) (lf 14227767348) (lf 7046750217) (lf 7046750217)) (node (lf 120410282221763) (lf 1035951066443415606) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030076604459) (lf 1130496975293464602) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3288473609) (lf 3441021) (lf 828752502127362080) (lf 3288473609)) (node (lf 11745452199) (lf 139652204838996) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 9371900858127027437632) (lf 14698586323) (lf 14698586323)) (node (lf 2056371) (lf 1130507971215212582) (lf 2056371) (lf 2056371))) (node (node (lf 48930482233353) (lf 119855827861556) (lf 999900283486847014) (lf 48930482233353)) (node (lf 105015911211163) (lf 9371864818334892130348) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610379350171) (lf 8412724220483030745172) (lf 122610379350171) (lf 122610379350171)) (node (lf 69826975227999) (lf 16845176902) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 87046201075363972919787536) (lf 7527046284777389129752) (lf 130849266532440) (lf 87046201075363972919787536)) (node (lf 15235326147) (lf 1117009263874179124) (lf 15235326147) (lf 15235326147)) (node (lf 141302345490593) (lf 1130507969201946632) (lf 141302345490593) (lf 141302345490593)) (node (lf 3522841) (lf 6494001586253917896712) (lf 3522841) (lf 3522841)))) (node (node (node (lf 110511187435657) (lf 3473755) (lf 5903633724897170210836) (lf 110511187435657)) (node (lf 102816082649251) (lf 15435874358) (lf 102816082649251) (lf 102816082649251)) (node (lf 12249124504285601103884) (lf 7822284280641524072506) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 15906676941) (lf 101165808132128) (lf 15906676941) (lf 15906676941))) (node (node (lf 5570207763) (lf 918817895927611416) (lf 101165808025632) (lf 5570207763)) (node (lf 12953460911) (lf 15435907174) (lf 12953460911) (lf 12953460911)) (node (lf 48933972254741) (lf 8043735289215570313288) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147447) (lf 1130507971483648042) (lf 8121147447) (lf 8121147447))) (node (node (lf 828750302635278472) (lf 139647037456438) (lf 909820590197129258) (lf 828750302635278472)) (node (lf 96111964126363120197550110) (lf 1026915280154820652) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510321749) (lf 1008926170412744794) (lf 6510321749) (lf 6510321749)) (node (lf 17249067233) (lf 138004682096744) (lf 17249067233) (lf 17249067233))) (node (node (lf 6644080675) (lf 83569997692952) (lf 6644080675) (lf 6644080675)) (node (lf 125907840311491) (lf 139646433312820) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876069) (lf 1130491476795719692) (lf 1876069) (lf 1876069)) (node (lf 3162411) (lf 792708308187611144) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 74773770731528) (lf 1106053)) (node (lf 3557072901) (lf 9371900836136794882072) (lf 3557072901) (lf 3557072901)) (node (lf 12027736546106405347334) (lf 1116998268757737526) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 65428391796839) (lf 137998105378828) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 94567664820356) (lf 3359083) (lf 693636811892932630) (lf 94567664820356)) (node (lf 95119232770189) (lf 125357211287616) (lf 95119232770189) (lf 95119232770189)) (node (lf 1827023) (lf 918836585679126586) (lf 1827023) (lf 1827023)) (node (lf 1958065) (lf 1103478676735262756) (lf 1958065) (lf 1958065))) (node (node (lf 117108257235091) (lf 13422878792) (lf 7010555471708161441828) (lf 117108257235091)) (node (lf 1387172460461588500) (lf 918828887084285996) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 135254830104726) (lf 9150620998433449492552) (lf 135254830104726) (lf 135254830104726)) (node (lf 140754200461496) (lf 16443179078) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 4228128799) (lf 1026943869403299936) (lf 12348751942) (lf 4228128799)) (node (lf 175926222913568) (lf 1035930175722176564) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025195727) (lf 9150621013826612281444) (lf 123710025195727) (lf 123710025195727)) (node (lf 3547567) (lf 828744803935240200) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3260741) (lf 8191020978444014092300) (lf 1409392645)) (node (lf 56628540203047) (lf 119858310889516) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 1008922871206674486) (lf 1663051) (lf 1663051)) (node (lf 8121032807) (lf 1130496975025029142) (lf 8121032807) (lf 8121032807))) (node (node (lf 1302663) (lf 3375481) (lf 909809594007109654) (lf 1302663)) (node (lf 4228259887) (lf 123158993305676) (lf 4228259887) (lf 4228259887)) (node (lf 15101141137) (lf 7822320312737077985344) (lf 15101141137) (lf 15101141137)) (node (lf 111830139851395718072385586) (lf 134701181108260) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10671546515) (lf 16644104312) (lf 828755801064947750) (lf 10671546515)) (node (lf 1531963) (lf 7822320301741961707564) (lf 1531963) (lf 1531963)) (node (lf 52233044189211) (lf 1026932872340865100) (lf 52233044189211) (lf 52233044189211)) (node (lf 2105589) (lf 134703328460868) (lf 2105589) (lf 2105589))) (node (node (lf 14966579351) (lf 109961363914776) (lf 107758045675588) (lf 14966579351)) (node (lf 9445602264933595545760) (lf 1144024264971190324) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 53332690051161) (lf 1130485978969063432) (lf 53332690051161) (lf 53332690051161)) (node (lf 3326223) (lf 720650714149552136) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1105927) (lf 3375445) (lf 765688908372852748) (lf 1105927)) (node (lf 7046832137) (lf 15435874356) (lf 7046832137) (lf 7046832137)) (node (lf 119860459299010) (lf 1035953265466703926) (lf 119860459299010) (lf 119860459299010)) (node (lf 109412288167125515646877738) (lf 1130511268944838682) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 11879456909) (lf 3359103) (lf 747685503771656224) (lf 11879456909)) (node (lf 16040452263) (lf 14630600794) (lf 16040452263) (lf 16040452263)) (node (lf 1728707) (lf 9150593972437638709312) (lf 1728707) (lf 1728707)) (node (lf 9224480056518695862450) (lf 137999849930790) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 101715094462613) (lf 126452897726516) (lf 882796792335859750) (lf 101715094462613)) (node (lf 9224218816401005428890) (lf 954857686116761644) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245066907) (lf 9371954912317672259668) (lf 122610245066907) (lf 122610245066907)) (node (lf 14093884496544902529086) (lf 1103503968053215306) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 123708011454623) (lf 837753097467363352) (lf 123708011454623) (lf 123708011454623)) (node (lf 1613893) (lf 1144034160575987764) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 137997836664840) (lf 1859683) (lf 1859683)) (node (lf 3277083) (lf 747672310840082440) (lf 3277083) (lf 3277083)))) (node (node (node (lf 900803497552822404) (lf 3277151) (lf 828750302298767380) (lf 900803497552822404)) (node (lf 102266125508770) (lf 105565599039546) (lf 102266125508770) (lf 102266125508770)) (node (lf 121509793849485) (lf 8486367067296275890234) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826438324327) (lf 1103489671583268896) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10403094675) (lf 1035911486239457304) (lf 87967910117408) (lf 10403094675)) (node (lf 12953460881) (lf 17046683754) (lf 12953460881) (lf 12953460881)) (node (lf 102762974726246480931749908) (lf 954873079279550536) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114800375) (lf 1103492970789290026) (lf 17114800375) (lf 17114800375))) (node (node (lf 10404224882845061103626) (lf 900825487650652224) (lf 101166881636400) (lf 10404224882845061103626)) (node (lf 106115691405471) (lf 1116987273641803820) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832853205) (lf 9150612001129799385178) (lf 14832853205) (lf 14832853205)) (node (lf 17249018049) (lf 828739306377019400) (lf 17249018049) (lf 17249018049))) (node (node (lf 11208532131) (lf 9371783742546483036184) (lf 11208532131) (lf 11208532131)) (node (lf 125908377215173) (lf 918836583665713206) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731139018789) (lf 1130494775330652172) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309867) (lf 101164197134344) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 90117) (lf 3375413) (lf 855758701897170952) (lf 90117)) (node (lf 12013854883) (lf 8265042148516679974936) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311429) (lf 1035930175722176566) (lf 125907840311429) (lf 125907840311429)) (node (lf 107598678076771388835266596) (lf 1103486371706159116) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 614411) (lf 3490145) (lf 765693306419363860) (lf 614411)) (node (lf 24741897609229) (lf 123157785346106) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906480269) (lf 8043681238323460374586) (lf 15906480269) (lf 15906480269)) (node (lf 13503584176538449985582) (lf 134700912541728) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 12013756563) (lf 1105972) (lf 828753601907441700) (lf 12013756563)) (node (lf 3557187619) (lf 900814488306352172) (lf 3557187619) (lf 3557187619)) (node (lf 1098999269653364884) (lf 8486484168583169130568) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023655) (lf 1130534359763107882) (lf 2023655) (lf 2023655))) (node (node (lf 120407194820755) (lf 954875280248963148) (lf 96764003287088) (lf 120407194820755)) (node (lf 140200551866527) (lf 123151745204276) (lf 140200551866527) (lf 140200551866527)) (node (lf 1008927827197329612) (lf 9372063002007264231514) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3187075) (lf 5903624711100845686792) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335431) (lf 3309887) (lf 5903624713299868942348) (lf 1335431)) (node (lf 94569074278532) (lf 8486529178191163850776) (lf 94569074278532) (lf 94569074278532)) (node (lf 40136939708425) (lf 1008916274136809526) (lf 40136939708425) (lf 40136939708425)) (node (lf 108203214782563847118798886) (lf 134702523645972) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 253969) (lf 3539307) (lf 738672808166719510) (lf 253969)) (node (lf 103915460010125) (lf 112163608428616) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101190349) (lf 9150566947541339553850) (lf 15101190349) (lf 15101190349)) (node (lf 958547) (lf 1103486373316771876) (lf 958547) (lf 958547))) (node (node (lf 954846693886673028) (lf 14630838362) (lf 8781442902787499622436) (lf 954846693886673028)) (node (lf 65425170161687) (lf 7084387488397454164012) (lf 65425170161687) (lf 65425170161687)) (node (lf 48933972287513) (lf 8412670172889455689804) (lf 48933972287513) (lf 48933972287513)) (node (lf 1007675) (lf 138003608961118) (lf 1007675) (lf 1007675))) (node (node (lf 4228112407) (lf 1117018060974129252) (lf 111063023288394) (lf 4228112407)) (node (lf 106115691389089) (lf 1008911876090232884) (lf 106115691389089) (lf 106115691389089)) (node (lf 140202833862863) (lf 137999045009434) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260681) (lf 675614717875765256) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630814725) (lf 3260743) (lf 693631315408535564) (lf 4630814725)) (node (lf 126455515504774) (lf 136350985551916) (lf 126455515504774) (lf 126455515504774)) (node (lf 58829979623499) (lf 1144030862041055286) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121032777) (lf 137998776336406) (lf 8121032777) (lf 8121032777))) (node (node (lf 1695919) (lf 3506553) (lf 828753601236353050) (lf 1695919)) (node (lf 4228243495) (lf 139651667968076) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 9150503900445091135552) (lf 6107603027) (lf 6107603027)) (node (lf 2007219) (lf 1130496976098770982) (lf 2007219) (lf 2007219))) (node (node (lf 48929945346069) (lf 1026915282100977708) (lf 792724799788285990) (lf 48929945346069)) (node (lf 11585104751532957909018) (lf 9150485875051465343020) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 52232909840411) (lf 1144026463994724428) (lf 52232909840411) (lf 52232909840411)) (node (lf 2007261) (lf 1103512763743715396) (lf 2007261) (lf 2007261))) (node (node (lf 53330676293663) (lf 125354526933016) (lf 107759119564868) (lf 53330676293663)) (node (lf 4765294659) (lf 1117004865827602484) (lf 4765294659) (lf 4765294659)) (node (lf 12986944728738600517664) (lf 1103473177297993736) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3326229) (lf 7010501413119470108680) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1122439) (lf 3178841) (lf 101164465848332) (lf 1122439)) (node (lf 25841543503907) (lf 12885426230) (lf 25841543503907) (lf 25841543503907)) (node (lf 51132458688525) (lf 1117019159478976566) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315742765) (lf 1130534358689366042) (lf 7315742765) (lf 7315742765))) (node (node (lf 11879587985) (lf 3506559) (lf 792721501253402656) (lf 11879587985)) (node (lf 4362477615) (lf 15033253984) (lf 4362477615) (lf 4362477615)) (node (lf 48933972369477) (lf 1144019866924957760) (lf 48933972369477) (lf 48933972369477)) (node (lf 958517) (lf 1130525563401519142) (lf 958517) (lf 958517))) (node (node (lf 101715631349909) (lf 112159246352438) (lf 828759099868315690) (lf 101715631349909)) (node (lf 105565801365676) (lf 8486484153190006341676) (lf 105565801365676) (lf 105565801365676)) (node (lf 9224371956933029609626) (lf 1035944469642133588) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445881521099734106334) (lf 1130534361910591562) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1008911880453079192) (lf 1026904284635496472) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 97926090784102505085681668) (lf 1144037459110920244) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 106993846205060452603936802) (lf 134699302060040) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3277089) (lf 765686709349597192) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 155659) (lf 3506485) (lf 882780300735184904) (lf 155659)) (node (lf 8338730055520019054755) (lf 9371846792941266337816) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412634141899923931268) (lf 900825483422728246) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1099008066820260036) (lf 134699570216972) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 9887797105876965343236) (lf 3391845) (lf 101165002588180) (lf 9887797105876965343236)) (node (lf 11068532859376786292772) (lf 136351925076026) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5302214727) (lf 900822187169611834) (lf 5302214727) (lf 5302214727)) (node (lf 16040911023) (lf 137999447556128) (lf 16040911023) (lf 16040911023))) (node (node (lf 46732801122323) (lf 442379) (lf 747687705076613156) (lf 46732801122323)) (node (lf 12550824099) (lf 1026915279751774252) (lf 12550824099) (lf 12550824099)) (node (lf 14967005335) (lf 1008916274808094792) (lf 14967005335) (lf 14967005335)) (node (lf 1693419988264583272) (lf 1130514568956166192) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 119857371898002) (lf 1008922873824018516) (lf 104465953390654) (lf 119857371898002)) (node (lf 9371810785588751483038) (lf 136347495350324) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 69825498701903) (lf 1035951066711900256) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260675) (lf 666607517547266056) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597603) (lf 3440961) (lf 6493920523659648335884) (lf 1597603)) (node (lf 1026915284114751620) (lf 11543150636) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333745221) (lf 1117002666804314166) (lf 57730333745221) (lf 57730333745221)) (node (lf 135255434215590) (lf 134700107366420) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 647199) (lf 3342703) (lf 792716003695263766) (lf 647199)) (node (lf 8707655931444491223180) (lf 125357748158536) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1843407) (lf 9150611983537613340730) (lf 1843407) (lf 1843407)) (node (lf 974899) (lf 134701180829732) (lf 974899) (lf 974899))) (node (node (lf 84022336846697872777953286) (lf 15301927012) (lf 101166076461092) (lf 84022336846697872777953286)) (node (lf 136902151184537) (lf 837764095804915756) (lf 136902151184537) (lf 136902151184537)) (node (lf 66526963769369) (lf 9371900864724097204300) (lf 66526963769369) (lf 66526963769369)) (node (lf 1007725) (lf 1130514569895690302) (lf 1007725) (lf 1007725))) (node (node (lf 10805829783) (lf 1144040758250029158) (lf 130854232637544) (lf 10805829783)) (node (lf 106115557171361) (lf 918844280247222324) (lf 106115557171361) (lf 106115557171361)) (node (lf 14967070879) (lf 138001460928574) (lf 14967070879) (lf 14967070879)) (node (lf 3244301) (lf 693629114103578632) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221568645) (lf 3162443) (lf 7453223273088327909388) (lf 13221568645)) (node (lf 7046750245) (lf 12885426228) (lf 7046750245) (lf 7046750245)) (node (lf 99740291179273090748661770) (lf 119853881704502) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 59930565173291) (lf 1130491477735243802) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 2214731789) (lf 3375485) (lf 101165405372442) (lf 2214731789)) (node (lf 11879702695) (lf 126458065109076) (lf 11879702695) (lf 11879702695)) (node (lf 6107586579) (lf 8486457142587358347328) (lf 6107586579) (lf 6107586579)) (node (lf 2023603) (lf 134702523793446) (lf 2023603) (lf 2023603))) (node (node (lf 18143619751945) (lf 112159246352436) (lf 101166210400294) (lf 18143619751945)) (node (lf 103916399583387) (lf 8412634126500250615852) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608357357895706) (lf 8486484175180238897236) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1810621) (lf 16845045830) (lf 1810621) (lf 1810621))) (node (node (lf 10625612834976808763408) (lf 139648178307096) (lf 6980042822) (lf 10625612834976808763408)) (node (lf 6644392003) (lf 1026937269984591924) (lf 6644392003) (lf 6644392003)) (node (lf 15101321437) (lf 1130500272620437512) (lf 15101321437) (lf 15101321437)) (node (lf 3277079) (lf 738665112659066888) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4899020805) (lf 3359067) (lf 999876089399148556) (lf 4899020805)) (node (lf 90068884532267569981440010) (lf 14630469686) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12249124504285601153092) (lf 1144050653250650166) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1941733) (lf 1103475377931894816) (lf 1941733) (lf 1941733))) (node (node (lf 1543675923) (lf 83571943833624) (lf 101165807747104) (lf 1543675923)) (node (lf 11215908654132681342992) (lf 15301689444) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 46734814781461) (lf 8412634141893413404744) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 1130534359494672422) (lf 2023543) (lf 2023543))) (node (node (lf 720660063086346376) (lf 125351036895243) (lf 101166479114282) (lf 720660063086346376)) (node (lf 69823350956087) (lf 1008900881645305900) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321755) (lf 1144030862041235540) (lf 6510321755) (lf 6510321755)) (node (lf 9408965512754617893054) (lf 138003608305758) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1335331) (lf 837753097467379736) (lf 1335331) (lf 1335331)) (node (lf 117111478853827) (lf 1144039658134208564) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007363) (lf 1103466580496564236) (lf 15504007363) (lf 15504007363)) (node (lf 3309863) (lf 792708305905909768) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548883) (lf 3424567) (lf 909801897425715208) (lf 548883)) (node (lf 55528894275619) (lf 8486457120597125791768) (lf 55528894275619) (lf 55528894275619)) (node (lf 12027628456416746422278) (lf 1026926274868150326) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1099008066820014244) (lf 1103503963892465676) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 95117487743109) (lf 3539301) (lf 81370840350740) (lf 95117487743109)) (node (lf 103915728511147) (lf 116561118134336) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449731143) (lf 8043699252721969889338) (lf 7449731143) (lf 7449731143)) (node (lf 1144045712428351662) (lf 1130494776941264932) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10182981044251920580612) (lf 12885426183) (lf 7453250307880231714852) (lf 10182981044251920580612)) (node (lf 1387172460461703204) (lf 1144008871808237612) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 135254830104726) (lf 1026930673317609544) (lf 135254830104726) (lf 135254830104726)) (node (lf 1153058410315284664) (lf 134702926594110) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1302559) (lf 1117009264881107028) (lf 107764488126532) (lf 1302559)) (node (lf 35738356162593) (lf 954865381221548084) (lf 35738356162593) (lf 35738356162593)) (node (lf 12913288357932668928030) (lf 1144037459111002208) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3416479) (lf 6051207670890045292552) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1409359877) (lf 3178821) (lf 666609715362562060) (lf 1409359877)) (node (lf 3691372583) (lf 109962706092076) (lf 3691372583) (lf 3691372583)) (node (lf 12101532535098123517960) (lf 1026932871938015286) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 57731273498697) (lf 1130491477466808342) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1302673) (lf 3424627) (lf 101165136936982) (lf 1302673)) (node (lf 1433647) (lf 139651399532616) (lf 1433647) (lf 1433647)) (node (lf 15101173905) (lf 1116994970223198266) (lf 15101173905) (lf 15101173905)) (node (lf 811091) (lf 134701180977188) (lf 811091) (lf 811091))) (node (node (lf 87421443301523) (lf 868359) (lf 999889283538681892) (lf 87421443301523)) (node (lf 16644513944) (lf 8412580083304722071596) (lf 16644513944) (lf 16644513944)) (node (lf 12691900407449987383320) (lf 1008918473831350348) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2056429) (lf 1130534361105285182) (lf 2056429) (lf 2056429))) (node (node (lf 12819095707) (lf 10200989720) (lf 909831584239665214) (lf 12819095707)) (node (lf 141300197695649) (lf 1026930672914726964) (lf 141300197695649) (lf 141300197695649)) (node (lf 17114587295) (lf 1130480481410842632) (lf 17114587295) (lf 17114587295)) (node (lf 3244303) (lf 6493974564656153624584) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074183301) (lf 3457357) (lf 747674509863337996) (lf 11074183301)) (node (lf 3288637449) (lf 14630469684) (lf 3288637449) (lf 3288637449)) (node (lf 981897982156300482) (lf 123152416636982) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 109412288176133265261609034) (lf 1130500273828397082) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 3288604689) (lf 3473789) (lf 738678305724858400) (lf 3288604689)) (node (lf 12819226795) (lf 123159932829786) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 9150566950839874437184) (lf 14295916739) (lf 14295916739)) (node (lf 1859795) (lf 1103489671985922086) (lf 1859795) (lf 1859795))) (node (node (lf 10330573015638421454868) (lf 119852807651339) (lf 101166210678822) (lf 10330573015638421454868)) (node (lf 9224227824150620029098) (lf 8265096202707324796972) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733439179) (lf 8486511196778003169364) (lf 121510733439179) (lf 121510733439179)) (node (lf 69826975227967) (lf 134706147213382) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10625756967207516176400) (lf 7822194189957278826520) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 14161633475) (lf 1144030862041055284) (lf 14161633475) (lf 14161633475)) (node (lf 15101304993) (lf 1103489669972656136) (lf 15101304993) (lf 15101304993)) (node (lf 3162395) (lf 828753600028393480) (lf 3162395) (lf 3162395)))) (node (node (node (lf 684626317392527492) (lf 3490139) (lf 828744804740546580) (lf 684626317392527492)) (node (lf 837765199746654370) (lf 868406) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 13758980293) (lf 8043645209526441345082) (lf 13758980293) (lf 13758980293)) (node (lf 15906676909) (lf 101165808181280) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812127763) (lf 954846692946640920) (lf 855771896036704288) (lf 1812127763)) (node (lf 106114751766673) (lf 136354877866086) (lf 106114751766673) (lf 106114751766673)) (node (lf 51132995510293) (lf 8265096218100487585864) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523800679) (lf 1103489672254357546) (lf 8523800679) (lf 8523800679))) (node (node (lf 828750302635262088) (lf 864793387331960839) (lf 999892582073565226) (lf 828750302635262088)) (node (lf 96114251527134608856825886) (lf 9150611975841031946284) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6510321741) (lf 9150593986731289870426) (lf 6510321741) (lf 6510321741)) (node (lf 17249067201) (lf 5460866824533992112136) (lf 17249067201) (lf 17249067201))) (node (node (lf 2886000675) (lf 1116976278525100056) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182403) (lf 1144050653250650164) (lf 125908377182403) (lf 125908377182403)) (node (lf 59930162520101) (lf 1103472078054785036) (lf 59930162520101) (lf 59930162520101)) (node (lf 3195179) (lf 8781442887394336833544) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 999873891047030792) (lf 1204357)) (node (lf 6778429477) (lf 9150566928849641881624) (lf 6778429477) (lf 6778429477)) (node (lf 12027736546106338197510) (lf 1144019866924613686) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029942616135) (lf 1103512759985618956) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112159850864772) (lf 3391851) (lf 828750302432985110) (lf 112159850864772)) (node (lf 103915460059277) (lf 126456722931776) (lf 103915460059277) (lf 103915460059277)) (node (lf 1958095) (lf 9150503897146556252218) (lf 1958095) (lf 1958095)) (node (lf 1941681) (lf 1130500274499485732) (lf 1941681) (lf 1941681))) (node (node (lf 117108257235077) (lf 14227767303) (lf 792723699068698660) (lf 117108257235077)) (node (lf 34638307680295) (lf 981879282806997036) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287332425) (lf 9371981927318366765128) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056315) (lf 134703731900490) (lf 2056315) (lf 2056315))) (node (node (lf 6375612447) (lf 1035951068658057312) (lf 122058139484230) (lf 6375612447)) (node (lf 106115691421881) (lf 102261695397940) (lf 106115691421881) (lf 106115691421881)) (node (lf 140202833862875) (lf 1117018059967381604) (lf 140202833862875) (lf 140202833862875)) (node (lf 3383707) (lf 7010438362724686807048) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483134469) (lf 3342661) (lf 666609717644263436) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 123156845821996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 50033081294923) (lf 1026937269984591926) (lf 50033081294923) (lf 50033081294923)) (node (lf 7047274569) (lf 1130500273559961622) (lf 7047274569) (lf 7047274569))) (node (node (lf 1433735) (lf 3408249) (lf 82470352125974) (lf 1433735)) (node (lf 7449485359) (lf 125358016593996) (lf 7449485359) (lf 7449485359)) (node (lf 1646737) (lf 8265042170506912530496) (lf 1646737) (lf 1646737)) (node (lf 2023669) (lf 137999715991588) (lf 2023669) (lf 2023669))) (node (node (lf 711652314142883974) (lf 16643981323) (lf 765703203097755686) (lf 711652314142883974)) (node (lf 34638576115739) (lf 8043681230626878980140) (lf 34638576115739) (lf 34638576115739)) (node (lf 51133398278219) (lf 9150611993433217990732) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105581) (lf 1103503967650562116) (lf 2105581) (lf 2105581))) (node (node (lf 14966841503) (lf 112160387203096) (lf 999906875724578884) (lf 14966841503)) (node (lf 9445602264933595480224) (lf 954875276826345524) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 53332690051105) (lf 1130488177992351752) (lf 53332690051105) (lf 53332690051105)) (node (lf 3178773) (lf 6125057697579801018376) (lf 3178773) (lf 3178773)))) (node (node (node (lf 73735) (lf 3391829) (lf 828759097855049740) (lf 73735)) (node (lf 1333122667527847972) (lf 868404) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 119860593516738) (lf 125351439925302) (lf 119860593516738) (lf 119860593516738)) (node (lf 109412288176132714901618730) (lf 137999044624410) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1187981) (lf 3383707) (lf 747685504979615776) (lf 1187981)) (node (lf 16040583343) (lf 136354072559706) (lf 16040583343) (lf 16040583343)) (node (lf 1728659) (lf 8486529200181396406336) (lf 1728659) (lf 1728659)) (node (lf 2007157) (lf 1103492970520854566) (lf 2007157) (lf 2007157))) (node (node (lf 88520954929289) (lf 136348502523956) (lf 91265371258918) (lf 88520954929289)) (node (lf 9224227823600260169882) (lf 9150539918246993887276) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245001371) (lf 8486529211176512684116) (lf 122610245001371) (lf 122610245001371)) (node (lf 14093884496544902398014) (lf 1130525565817438282) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 106113677861009) (lf 900803493190074392) (lf 106113677861009) (lf 106113677861009)) (node (lf 46734412161093) (lf 1026943867054456884) (lf 46734412161093) (lf 46734412161093)) (node (lf 6913040483) (lf 1130514566271811592) (lf 6913040483) (lf 6913040483)) (node (lf 3293467) (lf 747672311913824264) (lf 3293467) (lf 3293467)))) (node (node (node (lf 900803498022609030) (lf 3318163) (lf 7453205263087864905748) (lf 900803498022609030)) (node (lf 102266259726498) (lf 109963645616186) (lf 102266259726498) (lf 102266259726498)) (node (lf 14832738501) (lf 864793390150582330) (lf 14832738501) (lf 14832738501)) (node (lf 61030076833871) (lf 1130511269347491872) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 12013707411) (lf 1116976279532273688) (lf 909815091565248544) (lf 12013707411)) (node (lf 864788446912544912) (lf 139654620758136) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 102762974726248130400518164) (lf 9150539933640156676168) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16712130791) (lf 1130514568553513002) (lf 16712130791) (lf 16712130791))) (node (node (lf 10404368998033136959498) (lf 954873081225707592) (lf 101166881767472) (lf 10404368998033136959498)) (node (lf 140200686117051) (lf 1144008871808679980) (lf 140200686117051) (lf 140200686117051)) (node (lf 14832853197) (lf 9371972930014716657754) (lf 14832853197) (lf 14832853197)) (node (lf 2105569) (lf 630578719320277000) (lf 2105569) (lf 2105569))) (node (node (lf 11476967587) (lf 7379562404179991855128) (lf 11476967587) (lf 11476967587)) (node (lf 117111478853765) (lf 954865381221548086) (lf 117111478853765) (lf 117111478853765)) (node (lf 59930162274341) (lf 1103475376589717516) (lf 59930162274341) (lf 59930162274341)) (node (lf 3326251) (lf 909828288926007304) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 155653) (lf 3391797) (lf 855758702970912776) (lf 155653)) (node (lf 15235080355) (lf 8412616101106624823320) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182341) (lf 102261695397942) (lf 125908377182341) (lf 125908377182341)) (node (lf 107598678076773038304034852) (lf 1130507969470382092) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1155085) (lf 3514795) (lf 792714904183635988) (lf 1155085)) (node (lf 26941055082509) (lf 125356808634426) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793800333) (lf 8265042167208377647162) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503584176538181550126) (lf 137999447425056) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14161240211) (lf 425995) (lf 747687702794911780) (lf 14161240211)) (node (lf 3557187603) (lf 918828887084269612) (lf 3557187603) (lf 3557187603)) (node (lf 1098995421161226388) (lf 981894677043822664) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2039929) (lf 138001058758704) (lf 2039929) (lf 2039929))) (node (node (lf 120409073901723) (lf 1026932874287022156) (lf 1071953475720249392) (lf 120409073901723)) (node (lf 864796144299262110) (lf 125351036895284) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1826911) (lf 8486529217773582450784) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 828743704423596040) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597575) (lf 3350935) (lf 6051198665889813790732) (lf 1597575)) (node (lf 125355869642914) (lf 9150620972045170425880) (lf 125355869642914) (lf 125355869642914)) (node (lf 57730333745223) (lf 1026930672914726966) (lf 57730333745223) (lf 57730333745223)) (node (lf 135255904018658) (lf 1130507970007253012) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 385041) (lf 3162479) (lf 828753600967917590) (lf 385041)) (node (lf 130303739076749) (lf 116561655005256) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695949) (lf 9371927876426256826426) (lf 1695949) (lf 1695949)) (node (lf 1007735) (lf 1130507971080994852) (lf 1007735) (lf 1007735))) (node (node (lf 116558232961156) (lf 14630469643) (lf 855785095276511268) (lf 116558232961156)) (node (lf 11437512784544503578662) (lf 7527109346167288709164) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426865689) (lf 8486457149184428113996) (lf 66526426865689) (lf 66526426865689)) (node (lf 2089211) (lf 16443179112) (lf 2089211) (lf 2089211))) (node (node (lf 6375596055) (lf 1144039658738401380) (lf 122058139484248) (lf 6375596055)) (node (lf 106115691323553) (lf 1026926274868150324) (lf 106115691323553) (lf 106115691323553)) (node (lf 140202833862815) (lf 134700912828448) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326217) (lf 6051225685288554807304) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9463472261) (lf 3293511) (lf 828750301761896460) (lf 9463472261)) (node (lf 1035923583015338118) (lf 139649520484396) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979639883) (lf 1008926169741606966) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030211084387) (lf 1130525562327777302) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 927837191354318982) (lf 3539321) (lf 792718203792261146) (lf 927837191354318982)) (node (lf 7449468967) (lf 119860995244116) (lf 7449468967) (lf 7449468967)) (node (lf 5704933443) (lf 8043735284817523802176) (lf 5704933443) (lf 5704933443)) (node (lf 2056439) (lf 1103478676869480486) (lf 2056439) (lf 2056439))) (node (node (lf 18143619768329) (lf 1035922481355735084) (lf 792724800862027814) (lf 18143619768329)) (node (lf 11585104749883086422042) (lf 9371846803936382615596) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 50033349713947) (lf 9372062994310682837068) (lf 50033349713947) (lf 50033349713947)) (node (lf 2007229) (lf 1130534361507938372) (lf 2007229) (lf 2007229))) (node (node (lf 35736342700049) (lf 126454038577176) (lf 999906876395864132) (lf 35736342700049)) (node (lf 5033730115) (lf 1144026463994478644) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457348640) (lf 1130494775062216712) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3162391) (lf 738665110377365512) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1237127) (lf 3227993) (lf 855760900920426508) (lf 1237127)) (node (lf 58827831877675) (lf 13422362678) (lf 58827831877675) (lf 58827831877675)) (node (lf 59928551710733) (lf 1144040757645852726) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315693645) (lf 1103472079396962336) (lf 7315693645) (lf 7315693645))) (node (node (lf 1319057) (lf 3539327) (lf 792721502327144480) (lf 1319057)) (node (lf 4362477613) (lf 136354475212896) (lf 4362477613) (lf 4362477613)) (node (lf 48933972369429) (lf 9372062987713613070400) (lf 48933972369429) (lf 48933972369429)) (node (lf 2040053) (lf 134701315325990) (lf 2040053) (lf 2040053))) (node (node (lf 101715094446217) (lf 119852807667723) (lf 792726997603581994) (lf 101715094446217)) (node (lf 1564735) (lf 981879283881033772) (lf 1564735) (lf 1564735)) (node (lf 9224362949183415074970) (lf 9150621005030519259220) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445881521099734106302) (lf 16442523736) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1008911880453079184) (lf 1035911484024455192) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 97926681079912863791333380) (lf 1035953265466703924) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504023779) (lf 137997836943368) (lf 15504023779) (lf 15504023779)) (node (lf 3293473) (lf 765686710423339016) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 286731) (lf 3522869) (lf 74772696842248) (lf 286731)) (node (lf 1351717) (lf 7822338305145354944536) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 954868679756480566) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1099008066820260004) (lf 137998105100300) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 81000834017446539126980612) (lf 3424613) (lf 101165002719252) (lf 81000834017446539126980612)) (node (lf 11068532857727317475340) (lf 139650460008506) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6375989323) (lf 9150485882748046737466) (lf 6375989323) (lf 6375989323)) (node (lf 17114718415) (lf 1103512761327796256) (lf 17114718415) (lf 17114718415))) (node (node (lf 46732801155093) (lf 12482723847) (lf 828755800930730020) (lf 46732801155093)) (node (lf 12550824083) (lf 1035922479140732972) (lf 12550824083) (lf 12550824083)) (node (lf 16577716375) (lf 9150593976835685220424) (lf 16577716375) (lf 16577716375)) (node (lf 1693419988264583256) (lf 1130525564072607792) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 119859250970779) (lf 1026937272333533268) (lf 999903583229689918) (lf 119859250970779)) (node (lf 1144019871287591070) (lf 139646432886836) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 69825364451407) (lf 9150621011627589025888) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293443) (lf 666607518621007880) (lf 3293443) (lf 3293443)))) (node (node (node (lf 873787397950718084) (lf 3506497) (lf 828743704692031500) (lf 873787397950718084)) (node (lf 125355869642884) (lf 11543167020) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933166948361) (lf 1144024264971190326) (lf 48933166948361) (lf 48933166948361)) (node (lf 135255904018598) (lf 137998642249748) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 647215) (lf 3482023) (lf 792716004769005590) (lf 647215)) (node (lf 8707709976289488486540) (lf 126457259802696) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15101173961) (lf 9371972912422530613306) (lf 15101173961) (lf 15101173961)) (node (lf 1007715) (lf 137999715713060) (lf 1007715) (lf 1007715))) (node (node (lf 10256524826167014998022) (lf 15301640203) (lf 1071957877390688292) (lf 10256524826167014998022)) (node (lf 12886417560) (lf 9150422824656682041388) (lf 12886417560) (lf 12886417560)) (node (lf 66526426767385) (lf 8412697194487219961932) (lf 66526426767385) (lf 66526426767385)) (node (lf 893021) (lf 138001460691006) (lf 893021) (lf 893021))) (node (node (lf 12819112095) (lf 1144050653854679160) (lf 882809986475393086) (lf 12819112095)) (node (lf 106115557105825) (lf 954873077803057204) (lf 106115557105825) (lf 106115557105825)) (node (lf 140202699612367) (lf 138002266234954) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260685) (lf 693629115311538184) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10000375941) (lf 3195211) (lf 738667310608580620) (lf 10000375941)) (node (lf 3288653833) (lf 13422362676) (lf 3288653833) (lf 3288653833)) (node (lf 99740291233317385788735498) (lf 1144034160575987766) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076801099) (lf 1130493676758532122) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 3288473613) (lf 3391869) (lf 882790196339834906) (lf 3288473613)) (node (lf 12819243183) (lf 14227947604) (lf 12819243183) (lf 12819243183)) (node (lf 12470404363979179180050) (lf 954868681233039424) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2056419) (lf 101166210834470) (lf 2056419) (lf 2056419))) (node (node (lf 48930482233365) (lf 116557292929076) (lf 909828290939273254) (lf 48930482233365)) (node (lf 105015911276715) (lf 918828889097732140) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584816600607743361050) (lf 9150566961834990714964) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 9445858999802391134396) (lf 138003608223814) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 10625756950164884619280) (lf 774702702415675416) (lf 111057654448202) (lf 10625756950164884619280)) (node (lf 13624713411) (lf 1035944469373550644) (lf 13624713411) (lf 13624713411)) (node (lf 17248821471) (lf 134702523547656) (lf 17248821471) (lf 17248821471)) (node (lf 3293463) (lf 8781388844198808289288) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4899151881) (lf 3391835) (lf 76972793987084) (lf 4899151881)) (node (lf 102816082665643) (lf 15033172022) (lf 102816082665643) (lf 102816082665643)) (node (lf 12249124504285601153036) (lf 7379562422871689527354) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1941709) (lf 1130496975696117792) (lf 1941709) (lf 1941709))) (node (node (lf 1812111379) (lf 83571943850008) (lf 909828290536620064) (lf 1812111379)) (node (lf 106114751783085) (lf 136354743648356) (lf 106114751783085) (lf 106114751783085)) (node (lf 51133264076869) (lf 918844282260521032) (lf 51133264076869) (lf 51133264076869)) (node (lf 8523817079) (lf 1130500274902138922) (lf 8523817079) (lf 8523817079))) (node (node (lf 828750302635278484) (lf 126452897726518) (lf 855777393594843178) (lf 828750302635278484)) (node (lf 69823350956079) (lf 9150593961442522431532) (lf 69823350956079) (lf 69823350956079)) (node (lf 6241869909) (lf 9372062998708729348180) (lf 6241869909) (lf 6241869909)) (node (lf 17249067257) (lf 1130534363252768862) (lf 17249067257) (lf 17249067257))) (node (node (lf 2617548835) (lf 864774695634255896) (lf 2617548835) (lf 2617548835)) (node (lf 125907571876035) (lf 1117019159478976564) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007331) (lf 1130488178260787212) (lf 15504007331) (lf 15504007331)) (node (lf 3424553) (lf 7453277314084833198088) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 548899) (lf 3506487) (lf 909801898499457032) (lf 548899)) (node (lf 3557138469) (lf 954846691000483864) (lf 3557138469) (lf 3557138469)) (node (lf 98531217785703672605851654) (lf 1035933474257109046) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 1130525561656688652) (lf 1892455) (lf 1892455))) (node (node (lf 112711552868493) (lf 3359079) (lf 909808494495481876) (lf 112711552868493)) (node (lf 97318390292621) (lf 119859653066816) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 8412634134196832010298) (lf 7449862223) (lf 7449862223)) (node (lf 1958125) (lf 1103475378200330276) (lf 1958125) (lf 1958125))) (node (node (lf 10182981059645284720658) (lf 12886007872) (lf 765702102512386084) (lf 10182981059645284720658)) (node (lf 1387172460461703188) (lf 837764092583657516) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 16510501014) (lf 9150611991234194735176) (lf 16510501014) (lf 16510501014)) (node (lf 1153058410315284664) (lf 138001461477438) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2214846491) (lf 1035947770123173978) (lf 107764488273988) (lf 2214846491)) (node (lf 175926223028272) (lf 1008908577555300404) (lf 175926223028272) (lf 175926223028272)) (node (lf 12913288357382577569822) (lf 9372063005305799114848) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3449251) (lf 6272568599774962565128) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483101701) (lf 3195205) (lf 7453151215494289850380) (lf 2483101701)) (node (lf 6912663591) (lf 112161729380396) (lf 6912663591) (lf 6912663591)) (node (lf 13490495625) (lf 112157300195382) (lf 13490495625) (lf 13490495625)) (node (lf 7047274597) (lf 1130493676490096662) (lf 7047274597) (lf 7047274597))) (node (node (lf 1433745) (lf 3473779) (lf 855766398478565398) (lf 1433745)) (node (lf 3288719403) (lf 116561923440716) (lf 3288719403) (lf 3288719403)) (node (lf 1679505) (lf 1144016568390074426) (lf 1679505) (lf 1679505)) (node (lf 811059) (lf 1103503965503078436) (lf 811059) (lf 811059))) (node (node (lf 10268893331) (lf 1106026) (lf 90166933520420) (lf 10268893331)) (node (lf 136352328261784) (lf 9150449846254446313516) (lf 136352328261784) (lf 136352328261784)) (node (lf 103972048137830297449857048) (lf 9150593979034708475980) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2056413) (lf 134703328313412) (lf 2056413) (lf 2056413))) (node (node (lf 14966579355) (lf 102264782405656) (lf 999903577189843006) (lf 14966579355)) (node (lf 7121298999747529801888) (lf 1035937872303685684) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9371954918371161129118) (lf 1103463281693196296) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3260687) (lf 828750301493461000) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221666949) (lf 3490125) (lf 747674510937079820) (lf 13221666949)) (node (lf 7046832165) (lf 15033172020) (lf 7046832165) (lf 7046832165)) (node (lf 113263389532354) (lf 1117015860944044086) (lf 113263389532354) (lf 113263389532354)) (node (lf 109412288176133265261609002) (lf 138001058578458) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 9731940489) (lf 3506557) (lf 6494001599448057430048) (lf 9731940489)) (node (lf 16040452267) (lf 125358956118106) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 9371927879724791709760) (lf 14295916691) (lf 14295916691)) (node (lf 1859763) (lf 1130511269750145062) (lf 1859763) (lf 1859763))) (node (node (lf 88520954929301) (lf 123154362794036) (lf 1071957877524906022) (lf 88520954929301)) (node (lf 9224227824150620029082) (lf 8412670155297269645356) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733373595) (lf 1008922871877861460) (lf 121510733373595) (lf 121510733373595)) (node (lf 69826438225983) (lf 138004682096710) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 106113677910169) (lf 8264916047727113371672) (lf 106113677910169) (lf 106113677910169)) (node (lf 15235375299) (lf 1008926169741606964) (lf 15235375299) (lf 15235375299)) (node (lf 17248821409) (lf 1130511267736879112) (lf 17248821409) (lf 17248821409)) (node (lf 3195163) (lf 747672309632122888) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7379382255801213173892) (lf 3211615) (lf 675621313871790100) (lf 7379382255801213173892)) (node (lf 95669055742114) (lf 16643981366) (lf 95669055742114) (lf 95669055742114)) (node (lf 14832738507) (lf 8265006138411358617658) (lf 14832738507) (lf 14832738507)) (node (lf 15906480301) (lf 138001058627616) (lf 15906480301) (lf 15906480301))) (node (node (lf 5570256915) (lf 981868290710913048) (lf 882793493800976416) (lf 5570256915)) (node (lf 12953460909) (lf 139653412798566) (lf 12953460909) (lf 12953460909)) (node (lf 102762974726248130400632900) (lf 8412670170690432434248) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523800631) (lf 1130511270018580522) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269787) (lf 981886982408585274) (lf 93465468403754) (lf 1269787)) (node (lf 96114251522628260181950494) (lf 9371972904725949218860) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6241820749) (lf 9371954915616207143002) (lf 6241820749) (lf 6241820749)) (node (lf 2105593) (lf 6124949611188743929864) (lf 2105593) (lf 2105593))) (node (node (lf 3422871587) (lf 1143997876691976216) (lf 3422871587) (lf 3422871587)) (node (lf 117111747322053) (lf 864793387331960886) (lf 117111747322053) (lf 117111747322053)) (node (lf 59930430971973) (lf 1130493675819008012) (lf 59930430971973) (lf 59930430971973)) (node (lf 3244331) (lf 855785093397463048) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 1071931485487693832) (lf 1335429)) (node (lf 55528894341157) (lf 8412724187497681911832) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 918844280247222326) (lf 1646665) (lf 1646665)) (node (lf 61029942616103) (lf 1130534357749841932) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 918828891648401540) (lf 3441003) (lf 720658409657204758) (lf 918828891648401540)) (node (lf 103915728511141) (lf 12885770304) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966972619) (lf 8265096210403906191418) (lf 14966972619) (lf 14966972619)) (node (lf 2105521) (lf 134702523777060) (lf 2105521) (lf 2105521))) (node (node (lf 83572884127876) (lf 14228185172) (lf 7453277329477995986980) (lf 83572884127876)) (node (lf 34638307680279) (lf 1026915279751790636) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526963769429) (lf 1117002666804592712) (lf 66526963769429) (lf 66526963769429)) (node (lf 1040507) (lf 138002266783818) (lf 1040507) (lf 1040507))) (node (node (lf 2080595991) (lf 1117015861950873696) (lf 12348883014) (lf 2080595991)) (node (lf 106115691421873) (lf 1116994970222805044) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101321423) (lf 1144039658134257764) (lf 15101321423) (lf 15101321423)) (node (lf 3178761) (lf 7231799291609604079624) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630618117) (lf 3162439) (lf 8781316788803793485836) (lf 4630618117)) (node (lf 95668720124038) (lf 125355869110316) (lf 95668720124038) (lf 95668720124038)) (node (lf 58829174317131) (lf 1035944469373550646) (lf 58829174317131) (lf 58829174317131)) (node (lf 66527500738633) (lf 1130507970141470742) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1695879) (lf 3424633) (lf 720660608680460314) (lf 1695879)) (node (lf 3154468903) (lf 126457528238156) (lf 3154468903) (lf 3154468903)) (node (lf 1843345) (lf 9150485886046581620800) (lf 1843345) (lf 1843345)) (node (lf 2056437) (lf 1103512761596231716) (lf 2056437) (lf 2056437))) (node (node (lf 1253401) (lf 17046757502) (lf 828759099599880230) (lf 1253401)) (node (lf 34638576050203) (lf 8265042159511796252716) (lf 34638576050203) (lf 34638576050203)) (node (lf 51133398278171) (lf 9371972922318135263308) (lf 51133398278171) (lf 51133398278171)) (node (lf 2105565) (lf 1130525565414785092) (lf 2105565) (lf 2105565))) (node (node (lf 8191210140627843104918) (lf 116558433779736) (lf 107759119417412) (lf 8191210140627843104918)) (node (lf 9445602264933327044768) (lf 1008918473160097844) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 53332690018337) (lf 1130491476527284232) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195157) (lf 6272631650169745866760) (lf 3195157) (lf 3195157)))) (node (node (node (lf 188423) (lf 3424597) (lf 792710506137124876) (lf 188423)) (node (lf 1333122666856742920) (lf 16643981364) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 1679437) (lf 1117018059967332406) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 1130514567479771162) (lf 1941613) (lf 1941613))) (node (node (lf 10805715081) (lf 3408255) (lf 747685506053357600) (lf 10805715081)) (node (lf 8781505959783715651750) (lf 139652607492186) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569923) (lf 9371972915721065496640) (lf 14698569923) (lf 14698569923)) (node (lf 991349) (lf 1130514568285077542) (lf 991349) (lf 991349))) (node (node (lf 101715631349911) (lf 139647037456436) (lf 91266445000742) (lf 101715631349911)) (node (lf 12953559227) (lf 9371900847131911159852) (lf 12953559227) (lf 12953559227)) (node (lf 120410684874907) (lf 1026937270387376212) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304358756543) (lf 134703731245130) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 123708011454617) (lf 954846689523826712) (lf 123708011454617) (lf 123708011454617)) (node (lf 55530505183301) (lf 1035951066443415604) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181475939) (lf 134699301928968) (lf 7181475939) (lf 7181475939)) (node (lf 3178785) (lf 6494019600652427411464) (lf 3178785) (lf 3178785)))) (node (node (node (lf 106507) (lf 3342687) (lf 720657310145576980) (lf 106507)) (node (lf 1417261) (lf 112162668904506) (lf 1417261) (lf 1417261)) (node (lf 15906480325) (lf 9150449853951027707962) (lf 15906480325) (lf 15906480325)) (node (lf 69826438324303) (lf 137999447277600) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14161191059) (lf 1143997877296545816) (lf 87967910264864) (lf 14161191059)) (node (lf 1466419) (lf 94561624293420) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 9371900862525073948744) (lf 117112149942421) (lf 117112149942421)) (node (lf 2040055) (lf 138000118513706) (lf 2040055) (lf 2040055))) (node (node (lf 10404369013426501148682) (lf 1026930675263766600) (lf 855780693203468336) (lf 10404369013426501148682)) (node (lf 140200686117039) (lf 9372062976718496792620) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101305045) (lf 1035947768177016922) (lf 15101305045) (lf 15101305045)) (node (lf 2105537) (lf 630578720528236552) (lf 2105537) (lf 2105537))) (node (node (lf 12013838499) (lf 9150449835259330035736) (lf 12013838499) (lf 12013838499)) (node (lf 125907571875973) (lf 981886979388424246) (lf 125907571875973) (lf 125907571875973)) (node (lf 107598678076773038304280644) (lf 1130496974353940492) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457325) (lf 101164197281800) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 548869) (lf 3424565) (lf 882780298453483528) (lf 548869)) (node (lf 12013887651) (lf 900803495471939608) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172896167502018) (lf 1116994970222805046) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 125909316706469) (lf 1103489670241091596) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 42334217674757) (lf 3162467) (lf 855785094202769428) (lf 42334217674757)) (node (lf 59926672416805) (lf 126456320278586) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854107422429315212) (lf 8412616119798322495546) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718439) (lf 1130525562998865952) (lf 17114718439) (lf 17114718439))) (node (node (lf 7748434236364146507923) (lf 442375) (lf 7453232293481722200100) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 954857684640104492) (lf 3959873587) (lf 3959873587)) (node (lf 9003002017000365523092) (lf 9150566955237920948296) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528440295513) (lf 1130507971886301232) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 120409073868947) (lf 1035940073541779532) (lf 104465953243198) (lf 120409073868947)) (node (lf 1144019871287689390) (lf 126450682740788) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 53332690034767) (lf 1026943867457142880) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227907) (lf 666607516339306504) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335443) (lf 3375425) (lf 6124985642184786214924) (lf 1335443)) (node (lf 1026915284114751620) (lf 1116976278525526040) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964745) (lf 1035937872303685686) (lf 48933166964745) (lf 48933166964745)) (node (lf 1108016365720846502) (lf 134700107087892) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 647185) (lf 3285391) (lf 765694405930991638) (lf 647185)) (node (lf 6936768500368374268044) (lf 119860189937736) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15101190345) (lf 8486529196882861523002) (lf 15101190345) (lf 15101190345)) (node (lf 974947) (lf 1103489671851704356) (lf 974947) (lf 974947))) (node (node (lf 116558434312324) (lf 15033171975) (lf 909828290805055524) (lf 116558434312324)) (node (lf 11437512784544503578646) (lf 8043618180232095678508) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769417) (lf 954875278302806092) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056411) (lf 1130511271360757822) (lf 2056411) (lf 2056411))) (node (node (lf 6375858207) (lf 126452897759334) (lf 12348883032) (lf 6375858207)) (node (lf 141300197744801) (lf 1035933474257109044) (lf 141300197744801) (lf 141300197744801)) (node (lf 14967070927) (lf 137999850315814) (lf 14967070927) (lf 14967070927)) (node (lf 3178765) (lf 6493947543058389352456) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000343173) (lf 3342663) (lf 720652912099065868) (lf 10000343173)) (node (lf 3288653861) (lf 442420) (lf 3288653861) (lf 3288653861)) (node (lf 58829979607107) (lf 1026940568519524406) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030211084363) (lf 137998776467478) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1187857) (lf 3187075) (lf 855785094605422618) (lf 1187857)) (node (lf 7449600047) (lf 123159530176596) (lf 7449600047) (lf 7449600047)) (node (lf 5704933395) (lf 8265096213702441074752) (lf 5704933395) (lf 5704933395)) (node (lf 2023651) (lf 1130500274633703462) (lf 2023651) (lf 2023651))) (node (node (lf 48930482233367) (lf 9060139060) (lf 855785095410728998) (lf 48930482233367)) (node (lf 105016045559963) (lf 7822338316140471222316) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584825608357357961290) (lf 8265123246295321624660) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1941725) (lf 138002265882694) (lf 1941725) (lf 1941725))) (node (node (lf 53330676293657) (lf 10201415704) (lf 111057654333510) (lf 53330676293657)) (node (lf 5570601027) (lf 981901273039798324) (lf 5570601027) (lf 5570601027)) (node (lf 1585320401457315872) (lf 1130496974085505032) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211543) (lf 7453223270889304653832) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1368199) (lf 3277145) (lf 909804096448970764) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 13690830902) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 51132458639373) (lf 136347495776310) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315693613) (lf 1130493677161185312) (lf 7315693613) (lf 7315693613))) (node (node (lf 1450129) (lf 83571943604235) (lf 855785095008075808) (lf 1450129)) (node (lf 35737416605713) (lf 139653010145376) (lf 35737416605713) (lf 35737416605713)) (node (lf 51132995625029) (lf 7822338331533634011208) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007269) (lf 137999850209318) (lf 2007269) (lf 2007269))) (node (node (lf 101715631349897) (lf 123154362794038) (lf 792726998811541546) (lf 101715631349897)) (node (lf 35738356244535) (lf 9371927868729675431980) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224371956382669815962) (lf 9371981933915436531796) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445881521099733975230) (lf 16845176920) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8265006124671624741008) (lf 1116976278525083672) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 97926681115941660810297348) (lf 125351439925300) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369789635) (lf 1130534357481406472) (lf 15369789635) (lf 15369789635)) (node (lf 3227943) (lf 828759097586614280) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548875) (lf 3359031) (lf 74773770584072) (lf 548875)) (node (lf 3557072931) (lf 9150503878454858579992) (lf 3557072931) (lf 3557072931)) (node (lf 8412670172895966150788) (lf 981890277923356726) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1099004218327990436) (lf 1103492968776024076) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 9887797121270329483274) (lf 3457381) (lf 855765298966937620) (lf 9887797121270329483274)) (node (lf 11068532859376786243596) (lf 109964048269376) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449731147) (lf 9371846811632964010042) (lf 7449731147) (lf 7449731147)) (node (lf 17114718383) (lf 1130534359092019232) (lf 17114718383) (lf 17114718383))) (node (node (lf 46732801122309) (lf 12483354682) (lf 7010528450110397169700) (lf 46732801122309)) (node (lf 102266595197074) (lf 94565113954348) (lf 102266595197074) (lf 102266595197074)) (node (lf 16510599378) (lf 9371954905720602493000) (lf 16510599378) (lf 16510599378)) (node (lf 1693419988130267224) (lf 138000521297968) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 119859250946194) (lf 1035944471588290644) (lf 104465953521726) (lf 119859250946194)) (node (lf 1144019321196232862) (lf 864793387331960884) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 69825364451359) (lf 9371981940512506298464) (lf 69825364451359) (lf 69825364451359)) (node (lf 3318163) (lf 5682272789415183171592) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 3522881) (lf 7010429357724455305228) (lf 1089541)) (node (lf 1368103) (lf 102266124582956) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 954875276826345526) (lf 57729259970569) (lf 57729259970569)) (node (lf 1108016365720846502) (lf 1130534358286712852) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 81605370723245044590002182) (lf 3359091) (lf 855785094336987158) (lf 81605370723245044590002182)) (node (lf 8707709974640019669132) (lf 13422641224) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679561) (lf 1035930175990972474) (lf 1679561) (lf 1679561)) (node (lf 1007699) (lf 1103492970386636836) (lf 1007699) (lf 1007699))) (node (node (lf 10256632915856673923078) (lf 15436144742) (lf 90166933372964) (lf 10256632915856673923078)) (node (lf 16644571321) (lf 9371783753541599313964) (lf 16644571321) (lf 16644571321)) (node (lf 12691792317210304249880) (lf 9150566957436944203852) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1711434936395595868) (lf 1130525565012131902) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 14966595743) (lf 94568200896536) (lf 104459510792254) (lf 14966595743)) (node (lf 106115288670369) (lf 981894675969933364) (lf 106115288670369) (lf 106115288670369)) (node (lf 140202699612319) (lf 138003608412254) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162383) (lf 693629116385280008) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074117765) (lf 3293515) (lf 6494001588452941152268) (lf 11074117765)) (node (lf 7046832167) (lf 13690830900) (lf 7046832167) (lf 7046832167)) (node (lf 120410416455883) (lf 1026943867054456886) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030076801067) (lf 1130494776270176282) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 2214731785) (lf 3416479) (lf 84669375381530) (lf 2214731785)) (node (lf 16040468655) (lf 136353669906516) (lf 16040468655) (lf 16040468655)) (node (lf 1745107) (lf 9150539929242110165056) (lf 1745107) (lf 1745107)) (node (lf 2056403) (lf 138001058676774) (lf 2056403) (lf 2056403))) (node (node (lf 48929945329673) (lf 116553870114827) (lf 101166210547750) (lf 48929945329673)) (node (lf 105015911276699) (lf 9150503889449974857772) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610379350219) (lf 9371927890719907987540) (lf 122610379350219) (lf 122610379350219)) (node (lf 2089087) (lf 16442523718) (lf 2089087) (lf 2089087))) (node (node (lf 10625756967207516225552) (lf 7379472332187444281368) (lf 122052770775128) (lf 10625756967207516225552)) (node (lf 14161584323) (lf 116555346772020) (lf 14161584323) (lf 14161584323)) (node (lf 15101321377) (lf 138001058430984) (lf 15101321377) (lf 15101321377)) (node (lf 3326231) (lf 6272640657369000624136) (lf 3326231) (lf 3326231)))) (node (node (node (lf 79791760533807327459983364) (lf 3440987) (lf 1071933684510818316) (lf 79791760533807327459983364)) (node (lf 102815948431523) (lf 15301640246) (lf 102815948431523) (lf 102815948431523)) (node (lf 100344827939107644646129676) (lf 7527136375461634375738) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941677) (lf 1130500274231050272) (lf 1941677) (lf 1941677))) (node (node (lf 3422724115) (lf 837753102634795032) (lf 101165807894560) (lf 3422724115)) (node (lf 11879702701) (lf 139653278580836) (lf 11879702701) (lf 11879702701)) (node (lf 51133264076821) (lf 9150503904843137646664) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121147495) (lf 138001058709546) (lf 8121147495) (lf 8121147495))) (node (node (lf 828746454143238280) (lf 136348502523958) (lf 909820589123387434) (lf 828746454143238280)) (node (lf 69823216705591) (lf 9371954890327439704108) (lf 69823216705591) (lf 69823216705591)) (node (lf 6241869901) (lf 8412724223781565628506) (lf 6241869901) (lf 6241869901)) (node (lf 2105599) (lf 134706147213416) (lf 2105599) (lf 2105599))) (node (node (lf 2885984291) (lf 900803493190090776) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289283) (lf 136347495776308) (lf 117111747289283) (lf 117111747289283)) (node (lf 1035953273856082082) (lf 1103469879031496716) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457321) (lf 792708307113869320) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522871) (lf 999873890375893000) (lf 77978150488493595035746308)) (node (lf 6778363941) (lf 9150539907251877609496) (lf 6778363941) (lf 6778363941)) (node (lf 12027736542807803314182) (lf 105560230330422) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 61029942616163) (lf 134699570495500) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 112711552835717) (lf 3457383) (lf 81370840498196) (lf 112711552835717)) (node (lf 103915460059301) (lf 123158187999296) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695947) (lf 8486421110491804434490) (lf 1695947) (lf 1695947)) (node (lf 2105583) (lf 1130496975964553252) (lf 2105583) (lf 2105583))) (node (node (lf 83418980840614172431630340) (lf 12885426187) (lf 828759099465662500) (lf 83418980840614172431630340)) (node (lf 11363716796102272647188) (lf 900814488306368556) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16510599318) (lf 1035937872572366920) (lf 16510599318) (lf 16510599318)) (node (lf 136905708437688) (lf 134703329247300) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 2214846487) (lf 1144034161180262490) (lf 107764488405060) (lf 2214846487)) (node (lf 175926223028256) (lf 1026922976333217844) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101321435) (lf 1035953265735155812) (lf 15101321435) (lf 15101321435)) (node (lf 3514795) (lf 6493929528659879837704) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 666609716570521612) (lf 4630585349)) (node (lf 30239724199971) (lf 116559775957036) (lf 30239724199971) (lf 30239724199971)) (node (lf 13490487432) (lf 1117004865827602486) (lf 13490487432) (lf 13490487432)) (node (lf 66527500755017) (lf 1130494776001740822) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1695889) (lf 3252619) (lf 82470351978518) (lf 1695889)) (node (lf 3288719399) (lf 119860458373196) (lf 3288719399) (lf 3288719399)) (node (lf 1843401) (lf 9372062984415078187066) (lf 1843401) (lf 1843401)) (node (lf 679987) (lf 1130525563267301412) (lf 679987) (lf 679987))) (node (node (lf 10671562903) (lf 868363) (lf 1071946878650482724) (lf 10671562903)) (node (lf 136352328261784) (lf 7527172396562072010796) (lf 136352328261784) (lf 136352328261784)) (node (lf 1794139) (lf 8486529206778466173004) (lf 1794139) (lf 1794139)) (node (lf 2056381) (lf 138001863196740) (lf 2056381) (lf 2056381))) (node (node (lf 12819095703) (lf 105563317338136) (lf 104460584681534) (lf 12819095703)) (node (lf 9445602264933595545776) (lf 1117002666804314164) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1843297) (lf 1103464381204840456) (lf 1843297) (lf 1843297)) (node (lf 3293455) (lf 720650713075810312) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221798021) (lf 3277139) (lf 828755799320117260) (lf 13221798021)) (node (lf 7046733833) (lf 15301640244) (lf 7046733833) (lf 7046733833)) (node (lf 119860593524939) (lf 1144037459110920246) (lf 119860593524939) (lf 119860593524939)) (node (lf 109412288176133265261412394) (lf 1130507970409906202) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10805715085) (lf 3539325) (lf 828753601639006240) (lf 10805715085)) (node (lf 12819226791) (lf 126458467762266) (lf 12819226791) (lf 12819226791)) (node (lf 1794259) (lf 8412724209487914467392) (lf 1794259) (lf 1794259)) (node (lf 1728691) (lf 134701315047462) (lf 1728691) (lf 1728691))) (node (node (lf 84122774184073) (lf 125353386082356) (lf 855775195645329446) (lf 84122774184073)) (node (lf 9224227824150619963546) (lf 8486457131592242069548) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610245066955) (lf 9150593983432754987092) (lf 122610245066955) (lf 122610245066955)) (node (lf 14093884496544902529118) (lf 138002265997386) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 123705863954585) (lf 9150359763266782461976) (lf 123705863954585) (lf 123705863954585)) (node (lf 1017928978064244931) (lf 1117012562409111604) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1153045214564941984) (lf 134699301781512) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3244315) (lf 7453232278088559411208) (lf 3244315) (lf 3244315)))) (node (node (node (lf 900799099506311300) (lf 3244383) (lf 693635712381304852) (lf 900799099506311300)) (node (lf 102266259734699) (lf 17046683702) (lf 102266259734699) (lf 102266259734699)) (node (lf 13758980237) (lf 8412580091001303466042) (lf 13758980237) (lf 13758980237)) (node (lf 1957999) (lf 1130507970812559392) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 1026904286984699928) (lf 87966836375584) (lf 10134659219)) (node (lf 11879686289) (lf 16643981418) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726248130400632852) (lf 8486457146985404858440) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986798647) (lf 138000118366250) (lf 7986798647) (lf 7986798647))) (node (node (lf 50031738740763) (lf 1144016568994218042) (lf 855785096081817648) (lf 50031738740763)) (node (lf 106115691405487) (lf 1035922479409578028) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101305051) (lf 1026940568922259546) (lf 15101305051) (lf 15101305051)) (node (lf 17249018081) (lf 6493884492663606050824) (lf 17249018081) (lf 17249018081))) (node (node (lf 6644097059) (lf 7084387477402337886232) (lf 6644097059) (lf 6644097059)) (node (lf 125907840344261) (lf 900822184887795766) (lf 125907840344261) (lf 125907840344261)) (node (lf 59930430971941) (lf 1103473177566429196) (lf 59930430971941) (lf 59930430971941)) (node (lf 3260715) (lf 882806691161735176) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 5534689831825006821388) (lf 1597573)) (node (lf 125905692565667) (lf 8486511163792654336024) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964805) (lf 954873077803057206) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731273252903) (lf 1103472078591655956) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112161729937549) (lf 3457387) (lf 6272631657866327261206) (lf 112161729937549)) (node (lf 97318390243469) (lf 136352327729216) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 8486484160886587736122) (lf 16040714443) (lf 16040714443)) (node (lf 140753462198448) (lf 101166076616740) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 954846693886673028) (lf 14227767307) (lf 792723700276658212) (lf 954846693886673028)) (node (lf 34638307581975) (lf 94565113970732) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332377) (lf 9372062992111659581512) (lf 53332287332377) (lf 53332287332377)) (node (lf 1007723) (lf 16443179096) (lf 1007723) (lf 1007723))) (node (node (lf 4228112411) (lf 1144037459715145824) (lf 130854232637510) (lf 4228112411)) (node (lf 106115691421857) (lf 954868679756480564) (lf 106115691421857) (lf 106115691421857)) (node (lf 17114603743) (lf 9372063007504822370404) (lf 17114603743) (lf 17114603743)) (node (lf 3211529) (lf 675614715594063880) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483200005) (lf 3211591) (lf 675616915825278988) (lf 2483200005)) (node (lf 1035923583015338118) (lf 126455380754476) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 50032947060803) (lf 116555346772022) (lf 50032947060803) (lf 50032947060803)) (node (lf 8121032805) (lf 137998776188950) (lf 8121032805) (lf 8121032805))) (node (node (lf 1433759) (lf 3449251) (lf 6272631660065350516762) (lf 1433759)) (node (lf 4228243499) (lf 13691076684) (lf 4228243499) (lf 4228243499)) (node (lf 1008919579920498832) (lf 9371846814931498893376) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2007267) (lf 1130534359360454692) (lf 2007267) (lf 2007267))) (node (node (lf 18143619768341) (lf 17046683659) (lf 792724798580326438) (lf 18143619768341)) (node (lf 32439015923739) (lf 8412616112101741101100) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398212635) (lf 1035940071595622476) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105533) (lf 134703328591940) (lf 2105533) (lf 2105533))) (node (node (lf 1318945) (lf 119856968712216) (lf 909834883848290372) (lf 1318945)) (node (lf 9445602263833815416992) (lf 1026932871938015284) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 53332555800609) (lf 1103472077786349576) (lf 53332555800609) (lf 53332555800609)) (node (lf 3227925) (lf 6493992579054663139336) (lf 3227925) (lf 3227925)))) (node (node (node (lf 319495) (lf 3490133) (lf 792710507210866700) (lf 319495)) (node (lf 1333122667527831560) (lf 17046683700) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 59928551710789) (lf 1144039658134208566) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742821) (lf 1130525562596212762) (lf 7315742821) (lf 7315742821))) (node (node (lf 11879456905) (lf 3441023) (lf 765699903489130528) (lf 11879456905)) (node (lf 1450033) (lf 125359358771296) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 9371981922920320254016) (lf 14698569875) (lf 14698569875)) (node (lf 958565) (lf 134701315194918) (lf 958565) (lf 958565))) (node (node (lf 101715094462601) (lf 139646432870411) (lf 8191264187117543702566) (lf 101715094462601)) (node (lf 12685107373) (lf 8265123224305089069100) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029675210) (lf 9150611997831264501844) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140204310257855) (lf 138002266128458) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 864779649745617040) (lf 981868287690702872) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 55531042054213) (lf 123152416636980) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181492323) (lf 137997836812296) (lf 7181492323) (lf 7181492323)) (node (lf 3211553) (lf 828755799051681800) (lf 3211553) (lf 3211553)))) (node (node (node (lf 221195) (lf 3408225) (lf 738671708655091732) (lf 221195)) (node (lf 26941055131685) (lf 116560715481146) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758931085) (lf 9371810782835944980538) (lf 13758931085) (lf 13758931085)) (node (lf 69826438324271) (lf 1103492970118201376) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10403111059) (lf 11543830572) (lf 6272640672762163413028) (lf 10403111059)) (node (lf 3691421747) (lf 837764092583641132) (lf 3691421747) (lf 3691421747)) (node (lf 121510330671253) (lf 8265123239698251857992) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114783975) (lf 1130525563669954602) (lf 17114783975) (lf 17114783975))) (node (node (lf 85232590957989897410068490) (lf 1035937874518523976) (lf 96762929397808) (lf 85232590957989897410068490)) (node (lf 140200686117023) (lf 109955995058228) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305037) (lf 9371981937213971415130) (lf 15101305037) (lf 15101305037)) (node (lf 17248821441) (lf 630578721601978376) (lf 17248821441) (lf 17248821441))) (node (node (lf 15235063971) (lf 9371810764144247308312) (lf 15235063971) (lf 15235063971)) (node (lf 125908377247941) (lf 1008908577555300406) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598678076773038304280612) (lf 1130500272888872972) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522861) (lf 101164197412872) (lf 3522861) (lf 3522861)))))))
set_option maxRecDepth 524288 in
private def p39601 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ca903d2071b754dce393872524054dc624d80c4a6df124476c536d836e0e3a9b5c1b3071d4da606a9308a6cf07e411153658e520e3a93ec6e324f94d3e031934ea6a34d4416d92aea6c701940db813aa4fb0c0493e533da67a38c40ca8e32a6c309a405792e90fe51fc646387f0a6a30b7c99d5339a6a24ce46fe535f81aa01ca9aec493091238343dc535b8e4e115c706845d26b300c4045535783e6188411d5355916e1f9a9a9c247049a37029a8c28505023a5a9a7c0e100e54d360af8072a5731f843d0c8b70f411e0e05785430f5e3b8c3c185b50fba4ae29a5c05d02594d262498ed88f1301743c4527d862649f41a1534791b620629a2c61d0c423d429a1c0c1071d3836393845708ee38329a0c0d301a236f299fc6e306264a3c385533d832e0674725533b8e661cc434f533984fe37d2918c04724614cde76e93358c423d1a3d4c8c90f514cce9628df8a52f393c3108e5aa3eb1ae439791f5115d1d6e94b875aa6631b7494b92908f371e6c46c9280a59317fc35c92c911114cbe06d92d2a65b23243f9532b832a02bc04593298f5e231c3d352c5892e4b123dcc48f09263d1a3c8c847015e1e443dc53278f6602ba992c8b710814c8e02f80611db14c860f5827aa63f3c2498ec62126354b1639392c4a6370f2420d5319804e09ea98bc4931e114c5624b80c4a6274c4c05747c9916e1f22989c7c9116e1eca988c6cd0d8a18923c4c0af0f661e243e48130900302bc3db82eb0f1f1e3c400530f80fe0204728530d809e088a985c8c70f894c260228098a5b7017496d52bb815e4aec3ce530785ae4c16033823ca607229c3ec4ea99d5237042118eaca603185420d52ff8e521c941d08386a5fb067409552fb8f061f1409652f98e521c941c752f780c601ca97ac8c90fa94bce39b87330e520ab415882d325dd4bc615892ef83f609ea976c8c710794bae3ea92e991921ec2973c1ad0e521c9416692e5874a0e2a971c7dd03994b5e079805d25ad4b8605792bb0fb94b7e39b87310e521c941c3838f059a0efa96ec0b305f54b6e07992d9815e4b5e3d992d58f121f2409652d3809e0262968c0f702754b3e3e588a70fd14b363ef92cb91921ef2964c8db115d4b1e394822ca58b11dc22b52c38f1e1faa960c8dd1137233c44d52bd8e521c9c95e422d85a609da112c225003a08b295fc7290e4e063295ec0ff03214aee46387aea57316dc0e752b7809a026295ac4911ea94ace3948725017202ec1c752b18e661cc495782cd0d3d4abe3948725071e06ec0db92ad8d9e1b1428952ab8e521c94954c0b3016a0e3a953c06705ae4a960fc823c80f3018c03c52a380ce0b5c0fc823ea543007c94fc02b04454a760259204a5371bcc94cc759252f23643cd88cb91961cba94ac7290e4e06428f3c6ed23cd0e2636786c50a290e1e1c480bf070d4a4e3b786870ec9205e37483f50b0214023ccc799102d49f693e88188f2f1ba438a42038406081436c470d89ee217c386879711854a463769280a4df49bc40c528f9176201646788048f2b22f43ca882b07294a0e07281e48b8b1cbc2e2928311994a3637287750e214a2e0ff802ca5131bd43ad5287872e0c9c942c827101f236c4075283919e21fa940c71d0eb5201e40383970f2a20aa93fc8d924fb236c401527b862a48963979225100d49e636e870ca4ef19b43a648b391661ae242ec8bf10b949d639286f90ec949ce029822690d7236c435527190d649be46d88b8a4db038c17d526b8dca1c42934c79510260c9a933c72906aa0d5c1858274a4cb22fc403526385f20bc40625261804e00a42f7525f84120b5413a525d85a609ca92dc2d104e949662e09257917a22fc44052558dce182c3a385008e271db438952538dea0dac1925251803600a4204524f83fa07ec91e524d86aa48f40fd924b85a609d2924c37b06a9491e03180df00e5491639e874b0afa078c0f081ad076d490e07d811ca483055407b811ca47f0474013822886b31ca41af8358a47b1ca41ac523b816602dc2da92398e02145238bc6fd0e2d48de3928773246b0d843a65233816e03040f0523180c603740b08074a45f210c916c8a70f9548ae05e802ca4531b7c30292278e5e2234912c8bf11a107fe0fe81ff0db1488e24e845aa4431bf4388521f81ba06ac0ad81dea43b1284062521b8d8e1b4c28952198df61c5a90bc0dd0356056c0f0521581ba018c0b38072a42702c40f4c0b903c9078e0f480b303c5484659a835f18f91c663728718a41f02fc0f2520d8e4a1ca465a520b80c6037c03b45178a2e1b2428845d58baa174c3a652098b9a172c3a652079bb6150c6f051fd879a47f2902c06301c210d403b5203835e173c900c4990b6947fe03180e1086a01d28fec473092e114a8ebc72f072a233446788288f2723443ca8807119a1e4c45d91d6a3f7142c0b651f98ade1c8422186610a8e47de397886b23eb236c46551f385aa09da8f8c20104e547be36e870b0bfe47b645d888b919e222a8f5c28b0e5e1ff445688d2a3d315fc3a644b98e4215bc221854c894f129c25c80c4a3cf1c2c3ac91e59172478e46d88d8a3c304140c551df8da61b24315862505b208f28eec6dd0c86149c38751db8dba1bc438644d589a6135401651d98dba475e38686ab06254756391830706ce0d028e9c20105a20912384c6dd0e11) (ReplayFast.packedGroup 6 0x26a33dc3910e521c9417183871da20d9c1b5867a8f9705e496a87d68cf71c943948a8c85c70e440a280cf0462064c02d867b1c9e01fc9e187c50f96231c45387a70f6a4dfc05782e31d26095c77353e7811237e2171c2311c9e01fc1c880cf016602fc1718ec725a60bec6fc93e384fa4e760188088a6ff030405f86cd0d8a1c949a48eeb254b18ac349467b84624e740c9824d028a033c02d807f27861f2c45387b50fd219ec12492a48cf719ec124825127e54dee7818e851d7d19ee02d814503264f0c3e588a70fee1fa43da807f019e030405980bf0e4a07cc15e80af0476185417d869304fa09a413393e30cf60cf40dd8f32a54b064c06080bf0e4a3a6c0f982bd015e08ec98b86151d531a4c7884de9857e0ad4783423d89163d32118c23d036a08c477193ed1d6e095c7b5423d846202fc3938729047a37a49bd8ec29bd308c49b781b31da24dfc0ba88190326016c04082bf015e1ecc45b88411bd23b743288eeb1dce096434c8ec69c4b016c01b842f00dd37a6118936f0182016c393845b1db20f041e6841308463b5211ec0c10e4e1ca411e848d09224f9c7a3423d9bd23aa442188a70f96389495293b1047a4fc2980c2c71e0508f69528ea9108222dc3d98175103206a40c9805b00d2020415f80af019e4d04737823d0ca24fda952cea9108222dc3d981a90366064c02d93ed27ea3a947338081057e033c0574ea9817e02e49f59301254a030402d80690e4e3ac422d8ead07820f347548412a7eb4ec49f68e96a6034fac11e4245a602091211ec0c1017e02e4393823d0056116c12b8f5ea7e3095c78053ed817e02e495253eb817e02e402d823d048607e430a931b1d5a095c7a84ebb84a6096475d53e9884610529dec615047d37a695e8de91c7609647234de9a57a06d472293bd036638f41188e37276238e415f81a91c66033c0c9805b010202bc3db887b115202fc05c8de91c6a07e411f861527da1d543424de9a57a37a29f3c45b0052063a6f4c2571c8d08c60ba8819035206d40d992bd032602fc02d87270e5208c47198e3d1c8a033c16193bd27e24f9c9f480af1bd21ebc3d88031118e23243d38785049238d47428e3903e64faa9f8d2bd0462093471d4231835201a49f88231019e4d047374231a7e208c40ba8819035206d40c980c1017e016c12682491cde3a6c9f188a727e94fe624a92b4a7ef1a6474753f1817e06a4124825127e208c40ba8819036a064c060805b27e64f8c45381a927ea3a2a626c7270e4a1ca4626836917f94fd63e5819300b6051409753f39d763a1478053f1819e3a2a118c1b304620c7c9f7c2511e6108c60d992bd046209349f253ed8d323922118d2bd27d237a401881b51c8a4ef40d98e3d058606a471980cf0326016c05f93e7015e1ec446487850f5e231c3d3817510321c9c394823127d7063c95e80c10e4e00a4074845b002e3904220808aa7d34af412492d31c694f9e040807d1c724f446f453bd892238fa9bdd3bd04f538960d981a91cee05140c9805b26f63894075812ca7cb3c1c18f8e3aa7c70af40f980810e4a1ed43f480af0476185433d8693256a3db29f0c7250e520b349b553df81e60674040833d063e05e49e193dd8f921f5a906d20d18f54ba600b80af25d21e123fcc87b0ff13a6e3948e9b25de3bb29edd3db1cc53a160fd8e84a7b70cf478153d988b63c2a41bc8b7106d4f5e0fd82aca7ab0b2476153d381ee4d8a423c825108d4f46394829504ed4ca699480aea79f07ec11153cd8f6202ba975c0af25d605e29bfc0cf26fe39a299ec193257e4cf29e5ceed067a3c1a742c729052209e2721ce851c854f260299366a78f016c064808900de4f163d087aaa78703cc09553c1867a099a957c067255d4efe166838aa77b009c0c753bb8102099a9c4d389015d4e3e36e938ea7731a2498853b786d20e529dac2b1055e4ece164827aa7631ca49cc53af91ba206e467881aa75b016c0678197039604ac9d5c7c90fc14ea645387f6a74f055c28a53a580a604729d1c1af03c94e8606c829f05f54b4e06c829f25a54e7e45e882aa73b0944730539b84aa39829ccc20105a209ea9cbc7f9002e21ec3c65395859608f29c9c70b27231cbc45d88cf11992e2640487ef915a1fba40cca7310322e241b7872515f14e3636286cf0a1d4b8697081cea713229c3da4e859d0a38cc0a88db89d0b05240a38dbc9c87390c74281451bbd1c3636e84c30a4a15b438652af85964a926d5d2570b85206640c8b898e522a2240cc819271a4aba40cd389171236ac9c486bd0d9a1c6c39983010686206446d88030626083410d860d18b54e3e376870aa71b0b6c958486d919e21b29c4d38d27121c6c9c78810a7130c1c37a871b064e04a49c4928911ba4e3e467881b26f14e36183872517e21b8c38d83431032236c40186bd0d9a1c943998bf10626083410d860d1b394e2e378870b064a093c1ca53898b0a4ab29c3c2df0cee1a7a45ec8bf1179216e467885aa70b1b8c1808314a70709ec778520d87221ca460b93832419338e3948c7b182f1c9460b836706de338a60bc72518d20da460b538386d630129c0c30106251e4e3c9872ea6ff06a495f537d8c6247ba95ec1b125794dee393872901f2063a9bcc30706de0d0a46cc8db11b24a423dec7bd11921e7a9bbce510ca239729bac0dd02b6)) (q (ReplayFast.packedGroup 6 0x8c402d872709223aa4072849b05c63bec9868457019200c4062845d01160acc9944ea98922150c03f805b0e4e126c1718efb1cda4c3422b80cf006211749958e7b857239ea171c49b0d9a1b1439293b105aa4a92118c2311d52034406482e31ca637b4962869928094fb634c8f0885c70b8c0d781ab25594e5e9628e14a7073cbc702854327d94c3677f8dfd0a864b1477d4eb78d3237fc78692c5280139ee34c8eec85c73aa406880cf1cde0b8c97f8e7485c73aa406780c91be24b1474082e3276239b475b8e8f0ca21c9c3948e77261a0cf41e28ca11cf610fc23f8c98a61b3aa406780c91be24b1474082e3276239b475b8e8f0ca2034473780a504624c3c73b9383067a3a1c0dc8e3301e64e5c73381f9053e4c329cbc05b006a07bc9cb826a9d6f3aa40678eb6a82339142a18e40a81f22dc3c3540da6023bc41608f328b2b1d542ca540b88ba115a096c05b028a04b2a04c0f702493aa675482e3017e02e4a03c6cd0d8a1894121540585c64ec4118940390324ddc731444d8ca211329ecc7270e4a1d542a18adca6030afc98053bd8f6622dc42083c10056016c21193bd08293aa634c8ea89d77116c77d4ea98462064c06080bf00b61c9475d8e531d523c1c0d681b703764ac47378e3b1e1a1a4c0a280f30c2a3c3c7848429092204b491784189d530b8c9d88ebb1dda08c472980c10e4e1ca419e8ea91e1e3c24214848b1e16115c2578a7a9d533aec7548f08888f0afc19e8013002a05fc223826a9d5308c417193b1261e3aec77682bf0326016c05787b3116e210406087271e1e10a4754841507820f249ec4ea9818202fc39286150c363aa27a2c2591ea11e463c884188647104c2118f44863b0c8c18e91f4a7ff06ac0d785188f731ee47aa848b1ec54fee79781b91c794fc63d780aea7db4b1479553eba762096478053e984b23d7a9d6c2591e612c8e1c9833d16454ad66f482b91de13aee17193ed1d753ade06886991cdd0b8e06080bf0e4a22c41714cd589223ca2171c2e3036e335474dce9b058a0b1c7684e9b9dd60b0c7994cd5a7e20b8c0d581b7275a02fc3948cd51dd63a3c7998f6d1d363c0c13d81fb04923afa74dc2311cc601fc0c9805b256a02bc3d888c90faa0304393833d02f205f400285431ec6115c22e932b1c134b1470e4cd5a7e20b8c0db93ad046233547718f2f1cbe382477f833d1d36124c7a64e9b9c123bfc0f982311cbe01fc0c980c100b61c9c05787b10f66232445b87f3108209ac3288f5b08b63d341e083cd0c424fa479e4e09817e1ca413d81fb04923ada66ad3f105c606ac0db819300b61cdc39387250e6212549fd83bb1c124ffc03f80af0f6622dc42093eb1d3639a47688edd1d8e1d5466a4e9b817e09341248e9a99ab0e4c2a18cd4a803150c78553ff84624ffa704d3fb046238249ffce4f049a394a9fdc49527e208c40c980c100b61c9c9fd88191c9e4ffc9879377015e116c3d992971cb60f041e688b71cb221049f453ff84624ff674282491c994fee24a93f10326016c03f80af0f6622dc4208e0927d61ed445388790f5e231c3d382e3036e02fc39493fd0eaa4fec2a18efb04ee4f4413e939d1c214ff603f80bf0e523bc413b93d104fa4e7470253fb832616529fbc7270e4a3bc477d87550a8635fa9f5c0c1017e016c393872908b600ac1e083cd04f63bd476193f51ded382624a93f10326016c03f80af0f6a229c41087b3116e21043d888c9109a1f543d788c70f4e0b8c0d581b701821c9c9f5845708b611741e083cd258a4fdc9fd8e0926b54fee03f8ed51bf200dc0454e0980fe016c310841500d6108c9958e08a7ef016c7348e7d1cf64fd631093e8a7d701fc24a819327ea3cac2a1865127d54fd6393871b0e4a1ca43aa833d194a0dd465a85430a8214e432786491dba36b49f9c321063647d29c1c7270e524e0c73b53f185c606ac0db93ad046202fc3938729019e03440648e4b1cee3a1c7478e6f1be24f449628e6d27073a0419e86510a863282171c2e327054fae226801302f54eb617181b9270738dc1288e46a5f7124c73e52c784fa09da745c0bf11631a4c36686c50c551f2e17a92c68cf7233c45886b885c71f2c171867b1d1609447b54e8b835e094474552d79cbe06bc7254ecf86d229da33dc5850cf5313639387250e5231341b3836b1949303e39387250e52303c66a836f18e51f2e1718e69035e19ee09492ac85c70b8c33d87cb25ae4bfc76752d78cf60b8c3e58ec704b23b9a3e5c7cb049a3a861288f0e8f9706ec97f8f230f96092475047cb8462395403f8145019e064c060805b1d0a3bbc0e592d7057a1f8c05788a7091a12443d6935b1e3919ee3e5867b05c6051412892fb0462398297dc0f327590dc619e83708f974bec33dced10f9637e41188e4f028a064c05f805b0e5219ec19e8ec304f64f440fd8ec726b3094c74947cb8462393c03f82e3028a033c0c980bf00b61ca40e5867b0fc60cf44538ec30f5a4f8c13b467b81e601fc3e542e38e4a1ca41c882e3070e19ec97dc31f26b208c472b80f3028a033c0c9805b270601bc97d879ca70702cc0178031006e381496a8f26a6ff02fc39481eb03e64e0a9acc41d26b23c9c2168f2ca6b308c472b80f300fe05140678193018202cc02d812d0f8a231c3d387dd039a16dc25f845d08fe4d6470252d588fe) (q (ReplayFast.packedGroup 6 0x3cf403f819f1c113cf606493969c133db416087271e9a124c02d80af0f5e231c3d38e091e1a4b1424b92f91c29382679e8f6d1e9a124c160805b015e1ecc45b88411c123db47a6849300b63b8c31084189ebf0c8c1b98eff27623b8c7b58f5e9e7b1c9c7a6842323fa3cf27b5c23105923aea1b9ccd506463db436686c50e523d6c1b980cf01a203247438f0d1c2a4b9c79793831dfe194419e8f4d0c4a3dac9f9c61b195d4f8e7718f6d0d9a1b143948f4d0c5e4f463108caea7070b249e8437399aa0c8c7ad837326b74ac4797437399aa0c8c7b6848f00fe016c0cf82c7015e1ec446487d50fe60dcc9d88eff0ca20cf4999c26b002205e21b9ccd506463db4247807f033e016c16380af0f6223243f98ee306e63bfc328833d03e609aa1b9c3231dc633547b6848f00fe067c02d82c7015e0dcc7afc24d1e19302632691f48f6f188420d43738f5e231c3d3832300fe1ca416493d104ee4f8c70a432399aa0dcc60483230f6e3d7c06492b127053d7e6048cd506e60c8c3db8f3305824fe40d0807f00b61c9c05787af118e1e9c7af92b11e0e4ccc9c152f985024be27afc3730646382611882cb1d751ede0d0807f1ebe0b2c9ad87271ebe030c22d802b05960afc9fc805b015e38243db875510f622a434280670c2a0902704d3f9057e016c05787af118e1e9c78887271c124cce140849725f3502c6d6432398120dcc66a92f906464ccc0649383059a4d6a999ccd506e6302497c83230e4e030c22d83cd07820acc9fc81a100fe016c05787b3116e21049588cd51e66016c7948ed127ea3c9a191c7270186116c1e683c105661b14366862f27f2068403f805b0e4a1ca419e8323015e03247068e090eaa32c4310933286470acc36286cd0c5e068439287290f6a229c41083230eaa0dd46588235277b3b6430d8ee686471ecc45b884127f2016c1918f549d771c9c75d52f986e63d7e118849728093aee24b80e72832116a604c2310e4a1ca46048ebb27623bc416b838e9d77302475d8f5f05a60b24768824d1e0d3d7e75d83730e4e1ca47584f33a5623cca75dcc091de23aec6048ef1059a509275dc23125f130261b98cd527f2068403f805b0e6e1c9c3998f5f01860acc22b845b08ba00ac00f83c1079a30249d882cb1dee3bd477680370846034498680af010a1ebc15688c70f4e20cc04683e5267217c41134c0986e61c9c7af80c308b600ac159872918120b2413c8ebb26b74b14a134ebb84fa33541b993f903424cd43aa92c500fe016c05787af118e1e9c393845708ba023c9ad8df90c423aea99aceeb049a3c42604cc0901924c327afc37319aa4fe40d0807f00b61c9c99a8f5f00ce4ec477b9301015e47f424b8ef5277a116a99ac2310e52031c064930d04f6008c98a4f5f8e4e0dcc3948c091d6309ec0158e29892e116a6d6c0310119302666a93f900fe06841b28e9b00b602bc3d788c70f4e1c9c1b9930d092e00c4a05808a86e7150c75883731e560b5c166942086e7150c7af8efb1d620acc05a8cd51ec636b429c854127f2068403f823100b61c6c3928729067a1d5465a86490c9e30241658f0b01a202bc3da88a7104221e41ba837307220e4c7408f1d063a50440ae81e70b6e164a604ccd50a863d8c3aa8f5f1df60cf475882b301764fe40d0807f0462016c39287291dba4cd405780cf1d02302418f94111e3a05744fc813b01ee3d5c0a78e2898131c943948c08a66b150c76e87250eaa1ca419e8cb50c9e19246d685390a82068438d87b5114e20849f983749ebf33549fc807f03423ac4159805b0a860b2478580d127623b747b182d31e561d5499a8ebb815e1edc43d88a90d093ac666a85431ec608c439287291d623d7c75d8efb0e4a1ca419e875512ee0314073941a9ebf33542a18f631d623bec16093f9034201fc02d9429015e033c0688e811e164b9c795833d0eaa3d1c392872927723d7c30d8cb0a85333542a18eb11df608c439287291d761edc43d88a91ec60b049fc87551e8e3d8c342861b1ebd507e7b186cd0d8a1c94394941e9d63150c75854219dba0934785541f8c5e4cdc6584eb18e524ec413d8edd03f6092475853e9893e50127a8c24d1dc5335666a86991e1a09647b54cd5a83e030c2a18cd50e4e4fa422b8473096212bca108f411e6e10bc7a84f418852108c7a0542781a203246ff54259dda508e1268ec2a7d30b3c9f454058e4e5012a10c7250e52323c2c48c84a83f150c118872709365074a02c45b004a5012a0ec69927d34fa478554018e5209ec0119400a8373c2c77d83650e6e1cc4399872901ca036c74083bb282f38441568b2385022c8aa02c7272826115aa00c7370e661ca413b827b018a07eca004ea98026104a66accd51d5202ec16d94051e5d3aa611887250e523aa41c78f2e9d531ca419e94051dfe008c13d4cd582ee01fc02d8ea9282e0acc16782db05aa4e0c7788cd51e0e0324018828126520222a0bc49b04621c9ca0b845708b612d4a0cc0250189505e3928ea90a8608c43948ebb871e3caa754c5430e4e1ca419e8ea90046009405d80bd04f63aeaa02c2310e6e1ccc394833d1dfe0b5413b827b03f6126ca0254158e4a1ca416d838ea82712d40624ea98a860cf47548ef726563d1aa02c0c50d32500606d82b0a6571ca416a827b00561c9c24f845a9d530cf42a1817700fe) (ReplayFast.packedGroup 6 0x16c24b849b1e563ca474d8f330792188405787b3116e210420a84291e611f9e01a82310fce3ab434c93651e6f1c9c2448725046216d401a87b908ae47f42568f371e9610b455353658e4e122439282310b6a00d40ba872909261ee422b8ebb23fa12b41648f4127b6320a756c4890d324fe47b6849328091f9e3f38499033e01fc02d82310d323a6c05787b3116e21047568ee10f5e231c3ee87270e4a16d42db92031cfa3d2c796c15103993ab602d8f5526f63cb24cbc2f504ed1f9e01a82310e4e1c9439487e70d323ab47718eeb0eaa039c6528997018a0cf49ea4ead833e01fc02d87e70d323a6c75680aea643039ca054ead806a08c439386cd0d8a1c94394862f280a3ab43108995193e35fc19e875528023bfa756c7b111921f540cf803500fe50823f3c49b1d363ab40cf807f00b602bc3da88a710f200d436686c50c5e4d940cf807f00b602bc3d988b70fce030c01a87270e4a1ca4a128621193e35fc19e836f0eaa3bfc990823aa84b067c03f805b015e1ec446487d5006a508679e941b867a05f2a0cc83f282b2324426540b85920312754cea902fd501639387250e523d347aa8755194a265c19e8ef728030b24394827727cf0bdc06253659dc616547754ead806a1c9c39287291e9a3b647aa8755194a0cf477b8e8504923ab2971cec3270637e2796c41308320f041e4935b266e3d8a191ce0527063bc201ac231064600d479680c7019e03447af92a5059a12649594f2da5c619dc9588f2ca6570b341c752e3806a3cb47998f578e4a0b6c11893649e5b00d47968f288f8b1f1446392e29e5b0c8c01a807f00b63d5c9958f332562124c7838f2d1ebe0aec213819502a2001e05787af0f66231c45b879d108201bc0038412a65708c401a9415275a3c1a7afc7270e4a480c73b4f579ebe4cac7ab539d8e4a1ca40ca838f1ced4cae118930181ce4cca7abcf5f006a0c8c03f823100b63d14799849326563b8442088b70f6602bc0ca8f5726e63a0473b82cd1d753d5e01a8f5f1e8a3ccc249807f04624cac02d83231dc2210445b87b3015e05dc0ca883d118e1e9c394843926023d9c018808b08862a22770c49300b63b841e083c926b64cdc7ab8418a6b71c9c22d532b85663a6c07392b3a5660312770c49300b6104c20d84270c423b8201ac3230e4e1c9401a80cf2656480c73e4c058ca23012995c323006a033c064932b01a24a947b3833d018e08c47af9333258a4c02999c06705960312995c7270e4a480c6f853018e4e1b3436287250e523d1431792031d023a3c734865127a14a963938725240639ba7b3c7270e4a480c73693831be13d1636686c50e4a4a9201ac323006a111e393849d0e4a08c42da843b8962115a01ac4470f6e3d1c1918035088e1c9c3928231091216d419e8729087611142588c989dab0e4c63d47b7891650743dc4447806a0afc0cf807f00b602bc3d888c90faa1fcc22387b71daa3d1a3dbc4471eaa1edc7a28f088f6f0b7c9f64373833e01fc1b94447806a0afc03f819f00b602bc3d988b710821ec446487f30faa0cf42238ed51eae1edc2094f57884e3d5a3dbc7d50f6d3d7e24c83228f6f01fc3db4ed5867a0afc0cf807f0ca24cca3dbc01302f1111e7af9301006a0afc03f819f00b602bc3d988b710821ec446487f30faa111c3db82d91da93d7e7af9421006a0afc03f819f00b602bc3d988b710821ec446487f30faa111c2098429084e3d9a7afcf5f05961edc980d41d1ec51ede01a82bf00fe067c02d80af0f6622dc42087b111921fcc3ea8323088e1eda7afc3230d9a1b143928f5f1ec61284952c2cf25493d7e01a82bf00fe067c02d80af0f6622dc42087b111921fcc3ea8323088e1edc1678ed5a6f6104a3dbc05b0e4a1264209841b084e18543498f68806b067c191807f0e4e1ca401a849d08b600ac3db8e7b27624cac13d82c91ebe124c99a4e7b8e4e127422d83cd0e4a08c42da845706ca1cdc3988ef71dea124c2118f0327d2480c25682cf1cda0eec7768393151d1ede393849d08b60f341e0802b06ca016c39487b727624cac13d8e9b059202bc3d988b710824cd47af805b0826106c21186211da91ede3938231093a116c1e0805b1dee1edc42088b70f6602bc15993e9260100d61918e7b0f724d6c163819f00fe016c05787b3116e210401a93b11df63bdc9d883c90f6f016c20984271df900d69ad82c7033e500401a8f5f058e067ca10807f00b602bc3d988b710820f243db939d08254d66394827b03f64d629cec4271dc11ede1e4805b015e1ecc45b88410f6d00d639482c91d0a4e0c13b827d006937d607380c4806b01fc02d80af0f5e231c3d38df5006a09249f34df58f5e231c3d3807f273a37d2a00c2c700fe067c02d80af0f6622dc4208efb1d863bdc02d931ca6b70c8c73d8f630f723c0c9d883651d36067c03f805b015e1ecc45b88411eaa0f249ad937b884e3da29adc05b08253cf678193b11dd609249bd4e7b833e01fc02d935b27623bdc9fa8f3d108222dc3d98e7b015d4d6e34c939726b64fd666a82e31ded33562458cd4a72f0ae41618ec6a6b71a640cf807f00b602bc3d988b710823cf47af4f6b85aa50027afced9049a3c2279ec7250942016c66a83c90836104c30a84270d260b5477e4cd585c63bea1b9c0f3063e1e22191ccd506460dcc7af935b1c13)))) (q (q (ReplayFast.packedGroup 6 0xaf476847b78f6e3bc24bacf1d107b150c7914035806a4ac47ab80348f83229c3e047eb89423d12263c48b1e510c861c981ca85c725d472442319e163bb43288f10806b08c495f82e3006a394c12c8e60863737a495a8eec85c700d440c82310e4e1ca434c831b1cae3ccc0c8802905c619447148f2a85c70c6c17182c91de10c6e34c823106364ec416592bf19a90c6e18d8231257e00d472d431b8d323a6c5fe80350462016c393872916c6115c22d845d005600a41e083cd252a39647318e4f252e00dc2118493083620f441f8845118e232443d88330f0a1fac1f283e3276600d440c865f0bba368c02d871b261e39440f99357002e094412483210636131c9644bfd97fa030c05e8699276233543938729046206440139311047d3826040878899ab00d440c82311cc63aec9bb4bfd818608c475d8b638d3208c495f80351032398c72793fd26ed25d63288e388fcf3c0c3108ec28f6f0b0c7614447a5da1e72171c03504621c9c3948e571de24c640c8417d8346069c72292bd1cbd00d6118817d018e00d495882db09364aca01ac17d01a2033c01a82e3088e1edc9528b631e191ede118817d018e1edc999849927191ede3db93ef1da11f567688f330e4e1b34362862f1e5218846be47b78e521c9c01a8447067a0b8c36686c50c5e327c1718727006a1ca46508725194a19e4775823517f9111e0be80d10f6e3bb49d884468f6f05f406480cf1ece4e32171c17d01a2031c01a82310e4e1ca424d869905c63c1c19e8975018a0b64223cec702fa0344750417d82fa4ac47ab817d82fa1f9c01a87370e4e1c9439887290faa111c9fc884d0f6e0cf46508ca50cfa3db490183bb1d1e324e1c98c728f6f05f422393f91e663cbc2498f36888f1f540be8231088e019c16c93e90f6e3ca42458f2a8f6f122411893e9006a1c9c394833d283a328421e80c5096a324a223c4471e521f9c01a87370e4e1c943988e090f6e3d4466a47b782fa3354126936e888f33543ea817d091200d411887270e4a122c24884471e5e3cac2da91fd08ae12b47a08aa6888f05f4248848b0fce00d419e8e19088e1eda70cc2610e6e1c9c39987291eb64b141568e151c1b0a045934cd58fce33547844e09a40631361dd8c0f989a303a66ac17d0fce122c2488f0b088e3c323eac17d0fce1f549fc884d19aa124c79b8f4c9beb0e4c6074cd59e064ec41268eea909b4c5c78847d582fa1f9c11887d51de23bdc2488cd51cf63bfa3eac4891ed50b8e7b58eec82fb05f49588f5702fb05f43f3803500fe016c6fa82e327624ad405787b111921f543f98e191c1221347948f3d256a37d403f87270e520cf4650817f002203b4133827d050209fc7068e1d0ca23d1a426ce091c3237d403f805b02fa1f9c17193b1256a02bc3d888c9109a1ebc46387a7006a1c9c7178f331d5a3cac962849725f23812717ce091c3237d403f805b02fa1f9c17193b1256a02bc3d988b710821ec446487f30faa00d439387250e520cf46508ca502fe004c00880ed04ce09f4140827f1c3a19e420d4e1d9c5e387475f80531ebd382617193b11dee0b8c9d88ef11c323c0c6fa807f00b605f43f392b5015e1ed445388790f62232442680350e6e1c9c3928731189a303c1dd92030b2a382270ccdf500fe016c0be87e705c64ec495a80af0f6223243f987d527d64eb416c8067006a01fc118833d02fe004413382810936031406d82591c310b8e1718ea91db10b8e171817d1dc24cd419e8f0ea66b1b14366862f0fce00d439387250e5232846528c9f0cf24cd27afc0db01313c3e1268ed09dc30b8c6fa807f00b63a6c05787b3116e21040be8ea91dd63b0c77080c326b13aa6126817c85c70b8c6fac19f032a3d7c4ca42e385c61f9c6f4817d006a01fc02d80af0f6223243ea87f3049a3b4419e817f0022099c13e828104fe37e49978e9285c705f4171942282fb05f49588f5702fb1f9c78487e71e0e067c03f805b02fa3c4416380af0f6622dc42080351d524ec46fa4ea99e223aa424c8ee082fb1f9c783819f02fa4ec49f68df59dda37d42148f0e82fb1f9c24d8f07033e00d403f823100b64e5c05787b111921f547b593cb02f93aa636286cd0c5e1c9c3928f071d8e3c447868d7f8eaa18846bf4df580fe016c3f38de9015e1ecc45b88410f6223243ea8261006a4f2c7544b639e0e3d2c78847e784621f9c03382cb16c612246fa4b638fce0b2c1188b63033e4e74973937313292d8e3f382cb04621c94394838f16c61f9c16593b100ce00d41188df51e7b126477b8f3d1e523d347a5c7270e4a1ca419e875519493cf624d8f5496c71f9c16582310e4a1ca41c787e705962d8c03382311be92d8e3f393b100fe016c5b1849b281a02bc79e84991e5d3cf63d888c9109a126c3f393b1093238225b1c7e705964ec401a807f0462016c24d940d015e1ec4464884d16c63bc47998ebb1d5a3caa5b1c07f00b602bc3d888c90faa00d4a0d8b629c1300d403f8f6d1dfe38247ad8ead879211325b1c7b5114e21e401a85951e7926560cf81a11e5d1f9e11887250e524cac01a82310fce039c5b1848913292d8e3f380e7006a08c45b18f2f093226525b1c7e701ce00d411881a11d5a265634c8f291e663b4439386cd0d8a1ca4310862f132a35f464f80c505923bc4177826516c53ab63f38ed100fe) (q (ReplayFast.packedGroup 6 0x194419e8ed484631ca411893cb2419099e0be826705aa1c943f980c111611fce399873705aa1ca413b827b03f60ac40118b230fe62c9e01a93531b892c8e01a8dcb0fe703549b842678e4a099c0608e8a8fd739a45918df88f631cdc39982ad006a371c70a8dca85d305f43f58ee30a863122133c17d272e067c03f803505d2376c76e8efb00be07cc19e8c7f04ce011490a8f1c84cf3bec78587370e4e1c943998729055a384414080cd164e099c59787f311921ec4057858d24063d6a63fcefb067a00d46ed80631e161cdc39387250e620eec740839312e603540228c17094216d425b8076982f1c9c3948c730e4a31fc39a87311eb616242eb8c7492e73bec78587370e661ca4a0b42e985d21f56393872524064e323c1c0350e4e1ca49038e0d1b650ba624d817d272e067c03f87370e4e1c94398872907760ba47618ec71cd20cf41c980d312e631ec63984450f050ba6398873702fa0eec24d93970e4e1c9402f87eb0b6a16dc6fa80db182e0cf470c8e35181e38743ea82e91c5d38d601a87270e5236f46ef839318f631cc2218c6f08fe12b46ea8c6d083e376270cc17d00be1fac9cb87310e6e0eec24d87270e4a16d42db8df5182e0cf406d80351b9639bc0318045181e387470c8e2f038a3c149ef89971c7538be3948c7b088612c46374e1d8e5211149064e19806a372c3eac1f3067a017c0cf807f0fa9305e393849b0e4a16d42db87310e6e0eec9cb87291dda39b477e839301a6303c60b8c7b088631bc23f84ad1dee3bd420f8c6c982f067c03f81cf0fc6229c3da80af088a305a6fac05f1bea324a70ac0350e5236f45918db29beb0cf4392872918c22a3264fc36b14c1324e0cf807f0e4e3bb46fe8e6d019a0e4c626c1cf153a2a543f1844527112b5e3da80ae8fd7017c398873702fa0eec9cb819f00fe1ca43f580630646011456b833d17fa31242a18e870726034c63d8445015e1ed4453882106e2327c4cb8f2298931cc439b8c4c97fb3c345b1c543181d2b5e04287310e6e0eec7768e6d261a37d24cbc15f26bd0c8e39b87330e520ab44cb833d06462b5c2a18e871646385256bc7270e5231cc5938393050237c2191c7270e520c8c78649978e4e3bb47368eff072626562a18a948fd700d439387291b8e372c6de9207067a324a3eac7d5015d1f9e02492148fab1ec446487f304ce1ee613e93088647150c540417d8d8a1ca4367817d017e064c1918e571cba393c041805f05861a64a018e631d0a4e0c13b827b091e39346f6827d003a00ec3dc87b701964b5c72585850356144a3dcc0351b7611849028e58864701fc0be80c126463d143dc87d51e563b447998f2926fe0f2431087e71c7a03cc3f586511de20c8c7428ea5007638623f5c6c51da203047a28f331e521884366862f15e11f9e76880c11e8a3ccc79486210d8a1b34317872702524fec2a18ad68fab1b140be80c11e8a1b3431780bf0e4a1ca43ea8edd1ec64cdc4cb80c11e8a3d8c99b86c50d9a18bc39281b91eb61d5457a47d582fa03047a286c50d9a18bc991807f017e1ca43ea8995035e2d8c3f382611d0a09dc13d827d03d62ff46248ed91c6e39a49718e93079203cc01d80cb002e1fac0444c49863e38d41258e4697fb29c49de934514e11f9e36286cd0c5e1ca43f38c491db23b0c773833d0ca24fca5b1c6c50d9a18bc7758e491eaa0c7c7b8861f14e1265695687d582fa03047a280bf0e6e1cc439481ab037226545fe8b6304f61f541dc883d181d265e720831f1806319419e83691df6265c60a4c49863e312419e8e388fcf1ca43f38c05867a301270cc0170f0a232441f931a8fab037c3ea4de986761d4c8fa417d8e5205f4164827b004633549c64d7f8e4a1ca453b8a6106d2298a66ac0e7195f126406249958d8a1b3431780350e4e1c946e28de71bb2481c6bf8de08fd7503c3d547d5804600749a647b7a65202320bec6cd0d8a1ca43db817d2806067c7958ed11de23ccc328862f1e521f543108177195d05f64ca8e570fd605f24cac7eb1329327e2a19411063e3b8a3dbc7b707113186530836b14f13126394831f1c7e392417193d08fcf3c0c6d487270d9a1b1438d87250e523bdc31787e7180631246328c61192f0cec2a2853f0ea6193432391f48f6f1edc34c940319aa1b14366862f192e37a47954c978d8a1b3431780650e520cf464b8edd1e8e3d8ca0f862124c631e41b58c02992f0cf436286cd0c5e1c9c392872917fa16d464b8651195e4d149de4c978d8a1b3431787270e523bac7aa8f691ee2109430f8c9f195e322422184ad192d2ff619e87250e522ff43288cb50eaa4f8a5fec6c50d9a18bc7aa8f6d0a862ff266ac7b70d32126466a4de99da23ca479986210ca22bc266accd51e563d6c7b1833d0eaa507a66accd51e5e3db419e865127c5335636286cd0c5e150c79e8bfd0faa19447994bfd8e4e1ca419e8f4b193e3bac30f8f708f6f1c9c39286990f6e480c7288b639dfe3c0c36686c51dee18bc3f393f68f6f3bec34c8f03091e3b0c02f80351b8e037c72887b7261e1c9c36686c50e4a39b45b18bfd015e032c6fe804519aa189c9a293f71dfe16d4256809a9b47055c0394cd5808a037c032807697fb3c0c2478ec300be1ecc45b88411dee0f243f3841a96c73c0c36686c51dee12643f38eff0c5e4fda3dbc7b7057e) (ReplayFast.packedGroup 6 0x334142803b011108f639493b2846300d46e74073815e01ca0bec0f9005902be95e86c50d9e4afc0da851280e705f49d8823d1cba500c72d806109160f2411880af1ca6395c72a80351b7603749d88e51057e4c3c03381670fce01cc726801b005e0114025827f0a8a37b472c8e31019a11840d187b6815f4ec49878e571c96066472d80611ca20afc72980d3015e1ecc45b884105b2019c16e81f904890b76729939b1c9908f616e8f1505ba05f411e831b1e0e00d46e880dd27623bc479580670e6e1cd439981670fce01cc75282a9008a012c13f8e05098e3c9a18dc0351ba203749d880670e6e1ccc957831b055e011403981671e290b7611e82dd06461c44607937312e91c4635e86c50e62059c3888336864708f416e83230e6e1cc41db81670d7a1b1439887110665151603381ab02750b762a2833d064608f40be93b105ba05f43c1801d27621c6c06b87370e661e0c0fc82a901311e0e16c93048e3700d46e587370e4e1c9439982ad24061e0a2a2c23d02fa4ec419180671dde00d46e380dd1df63bb439b87350e66059c3f38073055201140258dfd26723bd4263c48708c228d2191c17d00ce08f434c93b1098e1cdc957873306360abc022937507110c6e07182cb00ce0bec18d8322898f4ec416ec0350e4e1c946f3920305b90c8e07182cb00ce01cc0ea824327724cca18dc01d27290ba60d580c484cf00ac207423d82fa4ec49878231047a3cac99d8f071cee034c0ca80351ba24ec418d872505b2131c7948061079202bc3d988b71082126c34986151e621054210929d1e4d08f6398873704620eec0be93b1006a1ccc11e8ddb1e163a0477d897307260cf460b869f008a019c25087ae847b05f411887310e6e0eec2a2823d05d20cf43d883230a8a0cf43d880e127621cdc35e86cd0e664814305826703f208a2191d3b10646126403387ae85d31cc439b83bb27623bb47818e6d072636a4393871b0e4a1ca4426423d82fa08c43988737077615140cf93b106364c3c033872505b2126c07086930c2a08f4174833d0f5e1ec639a87270e661ca4022804b090e2a04544844314f91ebe07087270d8a1c94367807700e612dc2da864d826e1452174ceed1cda4fd477b8f0101a601841e480af0f6622dc420841504aa10741748e96847b03840cf87310e6e0eec9d8831b261e0c8c0428c0f0a863adc7438f4d047a0e4c06980610f7220022a2d3b1006a1c9c3948dc71b9636f43d8833d072631ec6398dd9088631bc6f284af08fe31b42108dd48a7f02bc3da88a710f21642118c17d0d320b2c033940682fb08c40be8e531c9e093c73042e3809647fa118c23102fa0b8a1b9c6f523e90b8e1718ed086e30b54349431d80c60ba6024807685c73c1c1278f3085bb00d46e392071e963782133c2a9261108c63ea826702fa4e5c0cf807f0e6e1c94398872907760b7405f82311dba3c2c7b18e8100be0e4c06987af1eb606e47208ce3063e2fd460d833d0cfa3bec963880084630b7405f87310e6e05f41dd82670e520ba40dc823104ee1d4c14c82e31cd239bc1238e6685c709f4607853f0a8a4e5c0cf807f0e360dc41c980d319c611141b9864d0c8e1fac6d38e37063a0b8a3f5c05f10010dce77582471d7d0dc676393e51afd0b8e607853f0a8a1c6c3928729132a338a118c7310e6e0eec9cb872904620b8c7348e6d1d1e38cc18f8c0485c7303c0cf807f0726034c671844505c6017405787b5114e20841b8865106e63b0a1b8c19f1dd63c0c18f837085d31cc439b817d07761fcc5fe42dd8e621cdc0be83bb04ce4e5c0cf807f006a1c9c39282e91bb63b747858f631d02017c1c980d305ba1ebc7ad87eb010a12642da89130fc6229c3da935d015d1fae7858e8101a601fc39387250ea6030c5508a9d0b6a19f42db92e08f5f3d8c392875515410b767858e81072600d46ed80630e621cdc1dd82dd1df625cc19e80d5195e305a174c7310e6e05f41dd826705d21fac3f988b10f5e39d401a8dbd008a018c36286cf132e14524cac64d0c8e2fd46f48c1a8f5f4e5c0cf807f006a1c9c392839301a61ebc7758dc5269212642da89130fc6229c3da9323015d1ebe0698393033e01fc393872500be265424780af0f5e231c3ee8b230932244c2da4b23833e01fc069805f091e02bc3d988b7108200d498e8dd8932b017c0698393033e01fc01a87270e4a379c24c85b512261f8c45387b5015e122c7aa49138b6e0354022806303a204f404d84ad00e922c69cb819f00fe1c9c3928753018616d42db88b11cd23a3c97d8df100be033405787b3116e210498e8e7c9163067c03f839301a6244c3938c4c8fe705f413387310e6e0eec3f98e8f27b23a1a3f9c7270e361c9439483930fe62d8c6d7884d952a29e45508c9715391fce39389951ed91fae9cb8ec71cde213478887eb0d8a1b3c28a80351b96011403189971e091fae02f819f00fe37fc06580af0f6622dc420931e8ea71cdc399872925e209da174c7310e6e05f41dd826705ba08c417487f300c61d4c06a8cae8ea705f413387310e6e0eec11887330e520ab43a987eb05d21cc439b817d07764e5c3938725093216d42db8df48ea71cdc39982ad272e1c9c38d87250e523c0c6d48ec31cda017c1c98c93152a28c453c8aa1153a15ac2a2866306761d4c60447f3806a1ca46f38dc71b7a))) (q (ReplayFast.packedGroup 6 0x1c043b24eb7811238ec0e64ead8db207fc01685e704553aa60d1831f02553a9626b85770b2e157a750c17302753a6e07c81a903113a5e0ff88ae9d2717bc36c4e8f81c6077a745c0bf03bd3a1e6dc84089d0b133c2804e818d1a1d8a73ec4c30a8d39ee92782289cef1df41dc4e6f81660e12736c065036e0312734c3a90e99399e38087710b3e1d9a731c06f1cc34f140454c9780a6325a72fc1b90275397694283949cb7057c9b1801b25ed39662b588569caf057c19142e980ca0ba234dc69d0d361d3272ac0c3097d394e07184bf0d361752728c5cf03c9393e3b987649c9b16043a64e4b867a067c0bc4e4986f2031271fc2cd1c7d38e60dd8e389c8f07343f1878a9c8b133c40b4e418786104a71fc1bb19a938f602b84088fab06dc03287d49c771ea43ef4e3985b6487271bc7bf0f5538d6070831c9c6716042814e31a6163752717c40b005608a270ec313100a20a41ca4e1983fe08a270ad34b1c2348b43c542a5854a0a8c3a64e0d81b63816240809a9bff00ac2054dfda7564d2a6fcc4f1022537d69a593dd02f536be6d787ba9bb337641c24df18f821e2a6f6c13d03bd37a601182229bcf0cfc8fa4de583fe08aa6f0c78d1005377e02492f69bb70e1c1c287011bb30b6c3b144838136120c0f24dd5833a03cc9a54dd18bb647ba155c03901110a9e1558749054d373e3b082db0719372e91386029b8f21ac2a34dc580924d3a6e0c7c9269536f6397882f072d36ee2bf81e49b730f441e786d89b671dc4380859f0ec536be985934a9b5b03740b08da9808e4bda6d3c8b51b47220c2e04d7f81ca12fa671c46b10aa22d23f4c7e9245a04c264bc0f71927056408e4c7f828a31ca46dc0f302611ede03e87b68eb71c743ad48d781024f02226c0830899165624a859491ab123498d48d38e3a4cc2468c07d278d233e38e91e68e2f1b9438b48cd80a648fa464c729249904b60cb812c918f01f46d648bf8e4649f245bc72326f122ce01a9206915f014c11148ad8e3a4a22455c729249101be02d806e8cb71c7c32d46578e3e195a32cc71f0cb1195638f86548ca71c7c329454b8e42152a2a3c7210a8d180636f86008c071b7c301417980fe05e2046c07d0119024603e809084d30204134417b80fe05ea0bfc07f02fd105e0308416882b018420a408980fa0222225c0830895104e03084128837018420d441980c2106211dc05f047504c602e8130825f0174097412b80ba04aa224c0830891022e03e808a811f01f404743178dc60c5a18ac6e306290c66371831889f71b8427d44f98dc213e227bc6e109ed0c4e371831284d70204135470b8dba1c2a3abc71d0ead0d0639183408a9b1c842a645498e4215221a2c72306890d0e39183428e1f1b7438744f58dc213d23acc71d0eb1181636f86048bfb1b7c2fe45ff8dbe17fa454c6e524410c6e032831a914f22fc4594813917e204a3f6c8bf0fd9223645f888c914b233c4574851919e21423c3c8b70f0d219645b88648f7f22dc3df45e3918e178a442c8c727e11e0646387809097231c4524831918e212a417c831105d207e418881e901b20c440647ff90621ffa3e8c8310fa1220e442888290e72214439485f910a217a42ac88510a9227e456889e912f22b444b4853915a214a424c8ad1091223e456888e8f1b236c3c6489991b6226244ac8db1129209641288aa90fb209443e4869904a21a241dc825107521ee43d88a8899b229c2664879914e21e2433c8a710cd1f8e45387e28f0b23243c24835919220d2397c8d70e5d22d646a872e915f2334397488791a61cba42bc8d10e5d1ae645a86b88f1b22bc35c45e3910e178a266c8570999005e3c680168f171e2c00b47878f0e005a3c2c785002d1e063c0801698f70b4c1bd827a98e703cc02e92fc8f7306543dc4c4d81aa011497b4c4980ce4e5260dc6e327011e5e37e8796982f1c9494947138dca1c4a607c6e52431302602992428c1b1b9c306424180ce090211fc067047d090e03382428ed71c943b547698e4a1da23b2c7250ec90d5639483548ec71c943b147678e4a1d9a281c6e90a05158639385608ac71c9c2b145658e4e15922afc7270abd04ee032813a80eb018c03a407b80c601ea305c6e70c15184e37386128c1f1b9c30746118dce1842284c6e90a11141637485048a031ba428045078dd2141a03bc06300ed1c56372871486b71ca41ad43578e520d5a1a9c72906a5159e3938566898f10e42634c0582b24f4a5fec6fb25192d8e024920a9647019c8e94997806a37824cac0351bbd25d601a8dda92e700d46ec4913806a3752458c0351b95213601a8dc6908300d46e2483d806a3702411c0351b79208601a8db88ffb00d46dd47f3806a37423f5c0351bc91f663b8874c8fab0b6c9b847d38ce21d323e5c1ab00ca055496847b980fe03b40bc47b5901222b43fe4483890617523d9c36105511ec633a82a88f5f011403289968e37067c38d93ab03951c6e0cf805f063e4f0a388d3a90fb1151643d8822877b1cf43a583b6876b0ef439f83b4898f01cc9f080730e4a1ca41c387cb098e206403982cd25fe1c9c56c80730e4a1ca41c781bb1079131e03992ff1caa01cc26392ff0e4a1ca41c387271dde0bd454082651471131e03982cd0e4a1ca41c781bb25fe20f2191c049248d0c6e0238da285bb231c3e9424580fa) (q (ReplayFast.packedGroup 6 0x1152a38c66b0c15514e032806328a551be2b5875aa8db1e749768412a8d719cc3a644fb821a13ea70ec2ff1c3951a68828253227d519e03285149bc337841895465848e09247f75463a7820c4aa2cc0bd01720194a2c85b4a8c31bf4946545f8dfa5176032945b899e1452a2cc4d70a295146a28806500c6515e7fe81471f31514ea2794531f0a01940319455827e3e62a29c065289e51460318fb4a89f513c0a2814b20e5513e83c814121351fa63f4823aa89b02f4058866d097d512e05c80b103c151261b588ad072a511e41788e4a88b091c7f8544380ce1a1c3164fb3849e3efa7d8cfb1049e3eca86ac25104b24352a20c37b287f0d741dd5407a80e23a29c4d389270950f60368fb48e271be4389543b849a092488b5439806e108c468543780ce4f82a1ac02304514e0e3a29382a8674bdc00e9304a50f06740cf9286a8630d7c1aa542f8786107c20950e5808a035403a50dda1ca093486e4e818ede3a02a16c3cd08a515662ac8190a857080c982484f88961a0443d884e82ff150c0bf48db833a236aa14c4d907aa1b62a13c2bd047550960ce80f3027e37d2412c0d500ed1fee13487fb104a1a02a11c40500a61842a10cf270e1d507e98d84a6a83b127c1ea8454a7b31dc49d9936b0f964f62a0dc887113e194aa0bc89f10e1504644c8802a81f295c4e1810d15915036258840aa80f240c086891ca80b22ec44585fca8071ca41ae874ca8031a1c37f8762a7fb1bbc38453fb8cd211aa9f8c66527e148d63bf9234a7f3011c03c53f787be4fd62ee85fca71b1aa4355938ca7e7135c28c53f187ba18f42fe53ef835a4be29f6c6ed0e1113ae35984eb0c054fae2f2860aa43b1834305805724394fa62b585890a8d0fb61f683fd00594f9e1b583968143014405053a98dc64ea29f2cfd32292108c8a553e3a27245343289154a7c3179431553df8dee177c8fa4c178dfe305a82bc28520ad4e563309394a7b70f2497453d9899e167c3808512a7ab217c27a53d3917620149c253d1862a4f2e40688c524f14f1e33b8764a78b18fc8f753c38bfe4f064478808a77b0bfc18a53b98e0614529d9c57d1ecd4eb636e836f119d4eae0ee8332a753489460d539d9176201460d510f8bba17fa87fd10f213e0c7c87f539b898613da9cbc77911514e562ee8265088619629c6c4f7062a4e264068860a7073b741575381910e223c2fe537f913e1952788cf110ca94dee9b7870aa6f3135c2d48566a6ef1c8c45253538e464d4a9bac6f126e949a693488dea6af20349ab5375864e4dce93c936f8f3223129b5c59f0bad4d9626b8564a6c700c403793c5118d4d7e378830706ce4a1a9aec36105ea0efa906d20d09e94d663a583bea6af2314385534f85964d3a94dc71d0cc619e494d53538cc6099446593470681081e10382090db14d3e0fc823e8f03017c0f68780a69b123c1e4862108354d263108418a68b115422d857b1e614cee12c9152a67306cc1a88188a66f038c99ac1ad01894cc607181af01894ca6164829103f609ca991c723067e19ea6efc0dd1bbd4c7e024807491b3236445c531d8c6e47448b08621239547b68f6870aa637019428b53198bba180a98bc6dd2722476a223c44708254c463bb930f8dfa0cb61968714a61b014c0915309833a03cc0bc52fd859a0e1297dc2cd05f537e60208df88d07194434152f985a60312978c4f10a5d1ef621684f10f7a01ba971c0eb01e640823dec7bd02254b864148396a5b3017496c52d781d64b460ce8dc10fae05e2964c1ef05064eea963c7710ec54afe2cf8386a56b0bcc1b086752567025415652b18926186c20a52ad832e4c4c097488183660d44169838490ff15c42e0887f1102216c45e84fb09ee10843548708a54b0d941308352813b036404e5297a4ca20aa94ac09b05594a4e2ed85fea513220c47152858ef21d3293ec57d0e9949562be8500824f03e40c44121824e006c090524d87b213d2924c4d1102d491e169838ca4871344280523f911a2272208c66b0e99101e203801f082148863ba874ca43b0f342045219a4d61b1c306521585fe2034189520d90be22d2905c5890ad6170a903c57909a2140a783c65f1e0d481642d888b0bfa1acc27a51ff89a2141a8f3c3ff0a0d195e46588990cad47861fc91d3899e14127b8c51d24f13db617f836b064d3dae4438f69913e19621e7c6d30c1a182c02b83cf08113d9e26785029ec70ffc3084f5b8b0a15827abc36506a93d561fc92549ea317a40164f4d90be230c93c4f4b90de217427b4f478dda49e27a2c8bb24f13d063be874c9e7b17a42f3802c9e6f06fc2e44f3389a2157a798c4d70ac13cbe17793e69e570d7c3a64ef58ada3bd2794c68f01893c9e9cf83969e470d1c3a64f1d8e021d9a788c89f110d3c3e39786a524f10d164658301268e0d12786c5a90ecd3c2e9c887089e130c041a24f078106020477b4f05917a2272781d39124f13c064378eff917a49e277ec4991df712f40624ef78bba196277ac4c30a993bc6169835126d51dae380876a9ddf020c24788849ddb035c0624eeb8036088a773c57b0ac938ee0e58e3b01113b8e028809a9ca303947284ee1835e039465748d580ba235491781309dbb1b9c1144447888e01ba76cc04501353b56010818a9da3169c763c4d70abd3b0e0d880ff03113afe2ac91e09d77) (ReplayFast.packedGroup 6 0x15fc0f281e106562672048c99900c6375c4b980910e9a0ecc90985d12635024603180651f3e03ac0338fd5017a02ec05c8021075647249a587c70f9a4cb42a292c301223eac0c491c306720d2c8008fe105860c7c1ba81f304d608ec3a786790c2a1a4c808409180c601947cf80eb26961f1c3d480250032102422e809108fe3dea048c03925ae024419c827d06c536be03180651f3e050c08493cb1b5e3dec05880190136526c48e4ed580c601947cf8143021218b26d7c06300ca3e7c0758ed51f5606746d792daa797019490385170b2e51844c5c98b0a4e264a96dc0390225472e3df87d6a38702e401091c2a393018c0328f9f017200840d1819d20023eac8e1c3470311173601280190afa17328e0c039019638da8dec6d30a0d46ee03391b98e0618aa8cdc7030a3139a6460870e90fb164443e87ce87630ec47345193858a1eda8c1c26523a944d6032921aa16f203418c50178d9614627fbcff71ff210b48c94ff7884e107c7fb40138026403e2c2931a9f1b1c2c497d28f06291c66212842b200d097612e91b9086246f212ec42d085e472a0fbc4230852109c8e1401383ee0974009892f201e107421184270e323ce4214877b006a470ca46874d00ce008c7c691350492458238cc7190b964702807c013125e109c214806722c23fc612691829e73424c79c492f8026019c497915b04a2472a7c6c29d115d24be0099495002610c4216825d03ee24bc2e5877b006a10748de8f4f291a1d347f88f8d23613fc603290b700ce45747edc31f12113e361cd947d293a0cba497c77b083a47248cd842d2376405c49785d6928b23649c7492f82c6521238cc025003213fc2e6c57f0811004e12e931b00ce019403185cd0b9e004c7fc8fd31ffa05c4a2884250b3e1c6447e88fb0dda4e3c29088b911e6478ca5287570c4223e2009c25d2636019c03193cb128a004c2128fd51f1a1a6431490110c3a24ba7c6c06300ce3f5412794928027004c03194a71efd004e03380631fb625140318f8d201e01f42e7806500c601647d18fb9028e065c0658ff10d32407416284930c42004a7f8c0630b9e3ee406580651f46051c05c80211fe2165c0c591fd25b5402e2cb91fc9f1b018c3f7d00f083e402a009d2d90fde004c20d494580c640344a29009084240624a2c063083a529c7be80250032102c80c83890b961734a55874900c6019c7ec8ddd201a187c4a29235125e2ff4197494580c60e242e585cd29561d246ee80bb016225147c682fb2925251603380631fb2403430f80bb0046251414082751fc52516a1b8944a957018c6ee900d083a1d3480c948d08424022a53c0b10032026aa50c4cf24a9524e0319492a93b1be493552db80ce019403184251f463f6c7dc90151f5e0adc0cb808309164b6a1c4c06507113e360318f8d24120ea4a49cff11fd610947f74f8d80c63e3445853cb896209729cdc281050a3ef27eec2831fb9424e01280190dd21b9c2065017804a006423d84ff08113e3605e8063004a4d6c263c4c712e93e1e2b6939a933f4f2c9c24999804a006420686710811263e7ff84211fed09760fb949304ba107405e80b1097e25562c08e8484bb07dca49825d28c226744c783ff133218f44aa49678d560c524aac25d28c22674a3f8955133e4e3c4b38997917620149de498f883a21fe05e80b1097d18b60b588e883ef07dc031862d1f0d07dea4e81f68eef1bf43bb926a83ef018c0fb84251f1907de0318f8a83eb07dc0fa878c8fdf210c992922d264e002c9a5425d8fde16dc4cb806304ba40323f7c5b728c2265c03380630a4e529c4d4896f04ba08d47ea425d932e5184a50887f0a4e1094a5389a912b625bc18c823510121fbc12e487f932e1074a3080bd0162019c03190171fb252c425f84210c3e117480484732026424c4d4887f29560ffc4c754b1932e018c80c54af8bba197c2ff54a1932e5282a56c5e50c195286a3094a0a95718dc31e89a0a9531b4c3638514a943528449c5445a88a3f6aa50c06700c6149c80c824b1fb1527e1b08f409ddf3bbc3ce4997a8c2265ca5094a3293e529e293851b13265296381945ca947107405e80b10846109c8e191cf097e11742399093239952862188429293f4724a21870328b1265e4cb949f0862019c128915aa93f51848e5852712714ab63be9402932f108c21484272386109c214949f292e265c87e81632895265e213841d292e10a405e80b1097e11fc83680c908e64734245808308f651347b2806722c2473c03290bb132e01640a2892f0c424ab48e891b70d2e1d84a3e874ca93f18b4a4ec429084e425aa45c8050631424e1e4848b017a02e430a94430b6a14dca45841a8c5b424c21890908c5318b43638628a93716047b35497a92e10c4a4cc4272339525e8cc8429234d5256033914b04a24672a49c02100320492119c07d0062022c3d587a70f922214119812a88231b9c2085491899e479e2c091e6a86f1c0ca1b548f8dda1d5a956c31f05864ab2a46c025003219b4335840aa8871bfca21548ba8321122a44c3692521521e97a817aa90b008400c811ca9070f242245481833a4b6a76ac0b91da951f605d80b928f951fe380945ca8fb0e6c1c64997817a02e403187250e4e16d44cb547b917651e64028312a8ef086c60d5475843a199c3024e37811638dc08954738cda))))) (q (q (q (ReplayFast.packedGroup 6 0x2f2c5e78b9b0dbe4d729c1c71f26bb197c9ae536b89ee1adc18a43458e460d129aec5dd1ed54d2657c93378e3a1bb4781531d80ca146298cd3910e1d4b6e37686f117192e6e391871f1735195e38f8656a5af06c428c52d5865e3c7a968c51b0a3a2eda93ac71d0e3e2fc24f3c51d0a3e279a427c48f109d3ade0658eb69d4306e475047c5819e1f122e6c6310b9943763a09382a1ab435486e4f2d819e3cb246ac1a511a93eae36a8faa9db3197c76c525f81da4b6a12ec2cb286507de0fb825c82ff06840bf525b8cbe4fda8f8c493269147461669336a3931dc49b548d781e64b422cac2bf11ad1136247844c834f069c2ca48d180622342467c6dd119d262e0da898a861306d418441eda76607b28e1c77d26b9460632f9318a2ff0dac4564dcf8376373a8b5c0db013539460d78e509c0b035c70248c78192231a455c35d115515660da8558a2bb1db4a4e48258ede5002022c04510493afe0da8ebe9c1b0134706515b8eda49d28acc2d123e1446e22b845509a20f3428350f9803a007c86dc2750186115286cc5df0cb1424e359854ca0db158436b923c9e1301fc0408f08a00f128416a80c49ff73fec7e3824d22393fee12382491fd93fc636583529fb722f43854fd583f24c12223c635042e199c949400f8596090a003c027003608a2001c0070006003c2234e4f8e02393a7d5c35506b60d7c92f4fa983f2090220bc3c3082d3e760f994269f231c0426b85a90a1d3de62d48f309e73014c0924ed58ada3b5279ad1a3235619448b54ed987c24c6276ac575156d3aa68ec8a5e9ca715f42814559820a156206ac0d51db138ee02380f702ae047a6feca35147a0f8451b4dbb89a2158263fc1b5024d26a636c8db9133b17b4016499b8402496a4ccc7010a1d263ea34824d1f551f160ce81450f8a31fa4c5c49d0ab616d247ac8f51456086c51e48f5842a085c52b48e7803e047242cc7030c491e160db838c8c5b078491a81de8bc319942fe45cd8dde176ca02870a84d70bfc8fa40918cca47ba01ac5db0c621c2c45d888b0cf61cac2fe401380ca004c048803504d6109c21490ba84d7019403181091f42107c7ce826b263601940318fa10212173c0b58f91029a23a22e3c5810a0d15162b684c309e90ece08493b28613156c0c542378d8208ce35d851883eb065c11b412b84461842046c08d039903362bd818a811b065c0758dfc80b3032c71d4035806a004c06681410122108c019842701d60424033806500c60164095816b11ce403c04693b30b3e165c47988fd11ea1b84261871d0ada13d442c886b0a8e152424583c9033a4d2c3e387cf25ea1e14423841b0de617840fa878d21b60c243dc412b9e6a00d2046c0910852109c8e74035a01e024409580cd00260504046810900ca018ca3088fb02d608cca30841d084e108c79c8429006a02f40588067097e51341d9874d22c2528c34b89a90c4247421d9c0671b7611ec1d19159235a0c7c4b74233817202c41d581e482570244095900f019a109c214806722c2528c4cd931d0d323fc2095c41d017a02c425f845d012203342138013028210a4075810900ce016438788c3110607dc8b090931faa4734836848b0792032409585c7034a08ca0f6c0650a2e02f405c81ec84d7107405e80b900ca009400c851704d610240f6d20728fe16d2066c013019a04240f68f35083a02f405884bf04d7526ca30898b0a3614844ce41ed82863b52066c0cd00c6004c084806503da18b211bc0d325b107b603180671fb202340f483a31fb6400a0f4c0b11e6a07a20f3c76f0e9903360318013017202c409e813f1f6e03340f68f3503cd07b6084944b0ba6142472940cd80c6004c09f8fb7027a02e405881e1083a004c084808d00c604fc7db8ddd132a17340f683b3075603343a641ed80c6004c09e813f1f6e02e405881de819b3d9c4cc408d8026018c04680cd0282050c7fe40cd812201940318f99084e42c2046c09100c60234a4b898e811b004c0318065292e3e6407580671fa6373411880911faa3de401c900708ba11cc23d8ffb079202343e38ea9046e3fd40ce8fa923861a6c7ff824f1fcd023603e806700c63f4c05d805900461ea43c2854503da3f7c7e0827504fa0a4404680cd1fcd08dea4b8063002601946f48f98825700e403e80eb032e09ac06587ab0f4e1f243c38885046e04aa803c0130212107405e80b1004a00648034f7b832e37a6075934a875f06949a54091802601940488f7b00c604240b78f35289502467bd809100260ebc6f4917f086246026f4c09100ce37a4218824d22b9424e0128019202311cc8fe92070811401e25f93b308113f56058801925a93cd62e7931a9ca70774a034de980ce09348ad43af9bd23cd41d74de9883a523412e43af80c625cc084841d017a02c40128019075e097425f8e530812102c2e985030da6183414e8de8875f0ebc05c80b1096207926ddc0b9016236ea79ac41d21263f52217c42f1e693dee0488f7b00ce436412890f89fab3cd42178f4e9f57092488d4f9f8032008c76e8eaa9ef70244009814b1dab042403280630c5937a600c8de89b5f033c0e645d19d4a062a048c063002602447fc4545810207cc3c24375807209ae065808a8123018c806806300ca3e7c20e80b90162009400c81431b5e138428d84f10a42401c2048ed50122) (q (ReplayFast.packedGroup 6 0x10e4a28850f0a2e1b2c35d86fd0f0a50c42aa8f2b0ef62fbc6cd851d1b0d5146a698abb15d61b8c38f86611ed622d4359885f09ea0f6c55584b717dd4ad63718f0297e31984a664bef95762b7c3308f708caf0d7c39486572442154ca6946578cae2f9e3bd85771e562f963608bdf8d76143a32bc439017609845f794510dc249d432b8bdf17ce2fc45e0851d0dda199478146578cae549c9c186770bb2177c42c8be48caf4ad432b55279ed64ad6330944d177d2fbe5f4944d17dd08ce54c83df151d02ee23a80bb0dce08cc95a40bb88ea02ea96bcff10ecd11e6a9492d6817702ec23c80c108b60f4c1af82332a4e54a60d981b7202e48f2a93c35f0182116c1e992d786a60d5c36592d688f30d7c11980bb054a11e41ab923d0d860c2c795876f071a030c177845b297e0aa298ec4c3173511e6394835f046602ec152818b00520c3422d8353018652ec1c642a586be1ca43be82f505520ab42528479054a116c361802906b20d4c0d9818a817708cc05d857b0dce4ad61af87292a5102ee119857b06be41b40c2931d256a549c05d952b071a0d4aa95c35f0af641b4032855d202d54a623b869b0559549e119844f0af60d7c83681852a4b3cbc23b82acaa471c7c2ee865f2a43489c2ff547b85fe51eaa1ac65f1e094ad62bd844f06be1ca4a4f82f5256a1b0436182a9055a15841a98097030a0ddca1a80c4a63b1ca41af857b089e08cca62876f297a0e0479586c10d764c74959541b8e3e177432f941aa5673cbc95980c4aa3f1794a8ec7030db1546e2c08473092e140426984d108b53cae3948f2aaa331f2c28b55158e4a545250ed48b24f128165028d090a5a2872502c5270a562812a8bc0c1071905f62808503079a05f2a8ac7010db1544e91f91809dff20743768efeaa230d84942550f81f20472a86c6dd0dbe2fa274dce9b0bad542e9c18aecaa131dbc78e550786ce52d2a82c013130125e60098978aa070daca5a5501a97e0ac2a7fc0c1027553f6136865b1d021d9ca09c383282553ee0708076a9f3042418a465b804a196aa7bcd8529eb1c0c28794f38da62162386c10d0e193bde32f8ef6a9e305d477a54eb866e3a72a6cc6b7062549c637a836b0eb13da6378870a8d472fa45f98f6917c1196e05e845a868b1dcc3b14233868a08cc32d86a2a1271c0c2874eb18e0618ba5cdc71f0bbe1bbc33d94d88cb71b8c130843929e23ac49c18ac929e2424c758843904c21b8c9c18ad517364e642618aef150a0c0432d862915d1196e38f85df0de6196a758cacd29e2424c56c8b9b273210e47588aeb15ee2be493886310c522bc2938c4b1095e2b8ca74927127d93ac63ba8b9b0d3e0b247585417a70a4a3c9c7509397361dac169827b0056129422d4b9b893e0b54a7546a384660d14a788b9a8d43424c35086a30cb2505c2a6509391963dac4359092a9e3082413d80c329df116ca76c3d5079a182aa1bc2c9286d082610481fb0c192e6e130843928fa2e6aa75c27b0056116a780c6ed0a3a3c049f654aba956237aa74c51d0a42342aa73c1350059539636986c70a1d538e1fb93eaa9c306c407f818aa9bf1474781536ba4f222ec402885b26d55376a3d870ea9b7201c9de535d8e3a4d72a6cc8bb0e15535e3768fdb9fb622727b4cf6927d93dc638f86e3270622947b58aed11761a9c7b84967914a215c45d926512ce1c2aa6ad1f727d9534e37e850ea9a31bec31254cf821a272aa66c5df1ed508ce2528232a917522c45d53ed89864fa2938d27127d9532e3808e80a99300b418694c789b61b62a61c6f91d0152ee740876f2975530602b822884670d14a6194c108ea116c17b83d306be09b4394869b0d8650c47368232a98b1ca41c194bca9870d1422d802907a60d7c394818b0362530423a82330d3553061a2845b079a0f54137835f08ee0ac430594bf08b548863729220a97f007c11454bd8ede1d9ca5dc6bb0e993da62ee8f6910e152e61af826d0efa0bd4252845b004a00a4a5c84750e52527c36184b51c9250c2a5cc351031606a41dd54a7804602ec13d52858dca4a121a2c57b068a3cc232dd4a70cb5236646c92788cb7177c33c865aa96f203418a4997932e476aa5acf2723b552ce20194b184421842a55c8bd271d529e453889ca9471b743708bd0a92f06a406254018bca11cc30553f780ae0ac29aec8a511764e3a89ac6e327062b7a495c6371b090d1623b93f712563b0c89a83449ed71c7c7b5513588e6182c36393f2868b24ac39f817504c210e43be869d0ede0ac4106935d08721b84a3e940127060d14542913515dd5006370834515122be489ac369117d3c1638e88a511764fb2495c4730e7e113c228892b1e0a44d4305494980262522782c26f030e4f2c01680e704420ac24c8cf0527f924ae2278261087224ac4c89400a92b146c28e8ab0a927146c28e8d1492571b842278261087212d449593caa8ff22ec384547d8dc2296c9c18a56926b004c48c492b92564e0c49a546984520ac24bdc01312f551465e58bcf289b1b7c9c14991929a26444c6944b8dc64e0a9fbd3f71d8615742884345953229e41a28a9ca86f0b5434f54338df21d9aa13c0f9024950160fd8228a7ef15742bd844f0e4e0d7c3a693f7280312d49e553f78d764c721a2c65f06894f2e136818501894d765cd86e3159a1c7c9ae8ac89737) (ReplayFast.packedGroup 6 0x1dbc91491d90bba28d45338ac1043a0bfc37c9135062548a638f86e115762ba45768575245147662ba91d89fe33dc413594510aea3fc43778abca8a33dc438f86e110ae4764932954f146909ae38f86e115762ba453785750bbe1bdc17f885704d64ad493284e5062926663708439149e296c52b85750cc2266289ad135101148a62ef88870df244d644f87630cee194a87cc6ef28a12c365858b0526922c32146c46d2a1611b414690f9146e2944564821d156a15cc5638ad1159a1cb49149135159d48a62ee86ed23de18f4aa550f98aea293ca85857515862afc87c8ac1226b125c22a83d329a543e62ba8abb0dda3fc62ba8a35043a17747f8872d23de18f425b8aa2851b11b41468ad114a228dc87c950b159143e621c8acd0cc61c743718887113e362c5658857111a177410e941b0bfe19dc31f9135159d37f617f9252851b11b4a3e828d157e2be45208dfd2a162baa6fec71d0cd208742aec3e10aba2bdc5f7c6e110ae223430185db17fa2bc22aec71d245218c45f7428d88da542c14645538dc22bd457386ef29bd13ae5618d8b15790dce28e92b4851b11b4146947d08725494a99871f28fa1b8439484390aba221c44f8dfd06ba0dcc2378aef15da362c372928515d2154c2aa86fb247a0d5c36a8377285618aa1b9c6e10e3e54cc42b888d15762b0c87c8a670bba087427582ff06e537f638f86e12a66221c44f88a511ba10e46fe846f15de2a645768d8b092e2ba422a86fb07aa1894537867724e137f638f9533110e227c21c8ac115762b0c24b941b1b16115433b8abd07aa53422aed5330dc210e451a8dfd0ab95496a969524aaa307742eb554f9576299caa6c21d2a7f0bfc189552d8e3e1b84a998887113e41b42378aef1b165334574506d8dc21c7ca998857111a1cbc4068abb043a41b4a9a84f123015496a998a3d1bfa1734a668a3ea8fb28aca3e950b8256549aa3eca5b24ea10e45278a5708df0f8433086e1116a215c9c18855111a11bc1418ed8a16f42dc3975437910e227c6c553cb841a52b290ac35d250943e6370871f1ee2221c44f872f101a10e487c8d8b20da34ec5fe8d36a1f31c7c7b8872f101a43e28ecc6e1133144d6a9694d0a1f334f4836c21d06313dc632f8f70825700ac00f812a9b17177c33c865299c7198c3308b0493330f842aec71f19c5119e07382fa851b11b421c826120da26642ae8d8b14a22b343968a37156a2b2410e8ef7113a228c44687ff2302119c1464d8b88da15746c5857515822afc21c826108da41b44cc855d0aea2aec77b889d0aea293c45e92650aea28d410e91d909de0c622aec46d20da26642ae8acd04c210e4a268ac8a1b748543974b71893e03125a6cb710cce19945a64b7196e219a469c4f718cc619845a5455d88da41b44cc82610872362c2ae86e12a162bda2aec46d20da266413090db0aba290455f8aeb0cd20f842e68befa99a2bc22aec43904c21b849c18d8b2a662fbc7b885770ab9436e21c947c9b171dd424b845500562f7ea1b82748abb098439484391e6215741a58bdf0a1e1aec381874d0ef634cc6c38d8b16d6199c9a44bdfa26a1dec5ef874ca0db009c01490da933343e44cc802b02570f541e6812a93331154104922a88db2664227846d0ad20d7c9e5906d030a54fc48e9524aa7f15c41af84b1125254929e5c999089e11b42b484b52a7e24749e5553f88da15c44cc8569096a113c258892927974f2c798499988da15a41af8729133252f4a6283812a7e4fc67f88ab50ae62b1a7f8c5750ae22ae24ccc35f13323fc25f3c04f01352666236843904c21ca41af856924422f9c5668acf156a15cc56389990dce2b242ee8ef7113a22349f8954b896e2a925f3c5750ae22f9c55c554981b60ab2a80c2ff2a0154e61b58dbc862f2244449880d10be54e418b446d9f2211b2aa3c2df0551551628e8a6caa7f15dca5d8455004a3bea9fec51d26d54e3631893fc88db0d7c05d846d1fe35514aa3953f06be3fc29b5d38d26d53fc623c850f071a3fc2aa3c0b501860bbc22a82ad003e026aaa2c2f52a870aa41569541809e45aaa9fc6d70aba0d62a9ec6f114ed536e1b594daaa7719e493855398d6e13e2698c6610cbe34c2a9bc6610cbe34eaa9ac6e10e5e22d44528f03101a217c45d86a90dda1c3c8ec84f50bf22bbaa99c6610cbe2aeaa98c679283554be9478708aa5b0f54a93552b87da182c30983d5044200b2a80c20d062511b623694ed8176512e24b94ed08a9348e37694de93331dec2bb8f2a8caf137c0c3856088db348c236835f133254ac32b8acd0dc6098421c93829a4711b41af89992a56195c3718261017610e4a258abf07c22be438e8d2288db2bac1af89992a56195c13780bb1576198438f86e305ea10e445a8855092e11b422a80852a0154ae3be872906f652f43b385552a531b2c4555527892e1152a66c4d721255146318870a9a47199467149999332348a9a4c3e10b99266626b89989abb19942e64d2384c202ec21c865709ae4d24691944d1a4e35ac3328d5d29a635a26aec6e30e3a229445d86ed0e1618c428787031ac5348e3718d231aba2fc48498d5aa693135c32b826d04c202ec21c9451289a4d2428785170d961aec37e878528621554795877b15ee14745715349a9a651343718abf0cca4d2457b545189ae195c13682610176))) (q (ReplayFast.packedGroup 6 0x1892077c26b159a0a34077826b0cd62b243378a37043a19742ee866d156a11b42b98ac7096e2a941ee860311262034223446d8cd62b243378a37043a1c7c371865d10ae4994223d53f14d10a361358a5084bb037c12e426b81de19b433587470e821cec32e8447104a11b41358aeb157e2bdc9a48af084d703bc33684470e8e1cec3a0846d051a11bc336866b087209ac5768ead158109ae412866d0cba10e413585dd043a3ab455e8ff114cd09ae412866d0cd61974135446f8cde290c71b88250cde19743ff83e10b9a28fa146c7470e761d04336846d104a19ac337865d087211bc38f8a57051a293a237cb0d162111b639486f92866530c3b18455283a0f4c2b0834f0db1111e077866d0cd619bc32e844715f22bac52d8a41157e1c7410e85750ab9111e21c871f1e46111c2ba846f01de19ac33784470aea11b438f86e10cba215c9328a6f09d70bfc47a8312888f3c8c23680ef0cda10e42238f510cd619b455d821d158641b4335866d1576553c53344478cd619b455d865d157a111c2754f5197fa2b02791cf231ea203bc32e843923b13d463ff80ee9e4703bc71bc66f0cd628f23ffc66d0cde28d2236c46d0e3e03bc21c87ff051a38da756c5750e3e11ba71bc66d149d1ffe3358a5688db03bc3378a2a851f18a42f68c48851b15d423740ef851a03bc236857b0ede1ffc147868f089e25ee25784b512f603123ffc18507061584364876688db03bc146857b0ede1ca423686e70ffe1d32451c57114d9225644a88b88fff1c047bc83470ecd11b614680ef104a11b43ff8a5b14822bac5788a730cce08742ed953f1012223c2ff86332aa51ffe2bd828f0cee10e43ff88251146197c2ee8653113a4994370941b0ae238dc2588a3a9c6f0874a9f84b114d9228e38f86e1147a2ba453786630bbe1bdc17f8653113a227c93288a7110e13a418a47ff904a10e452b8a2b14b2097c2ee8653088f227444684468fdb0bfc37b878c851f1dbc394876b0ec61b2435d8f230ac1097e32f8663161508ce28e8bdc81df0a342bd865708da1ca41198f510dce12bc9568aa515262b445668a370cc6294448e86e708a2117421c8bef041a11cc30593eb0da61b543638acb1d5a362c017889d114649943f6882f0ffe0b9431d828f06320c4c12f839901de033c0368e369ea351841198acd08da08cc1468a51146e198c5688ac9159e08742ee86ed23de18f42578aa497df184c30684031ea124065aa953116ad154e6a8863d19e50a1e38e86ed256908ce14684b108da0a34119857b0cae1b9c95686e108a21ca421c8287152e2a745508a31122a15c438f8663110e227c6c584d717de2a6a143d461241a11b41468233095e10e42a982870e5a15c45548ae515c6148437692791176201444d8d8b15c252b4106953f14d90a1e48082870a423aa628e8aa892031c74370843915ee290c331872f110e203444f8d8b15e652b4106953f14e90a1e3769279118a20bc45d88050e3a4ad4480866314e60daca9f8287072924063769279118a20bc45c880f23c622ec4028a41120228ec51682ff06d65494a8145538dc229145738ab315f62be42b8851b0e3e198c39788570aa6203445e94ad041a3aa2906c28d046649d452f84b108da0a345158a5b0cc61b8421c8a550ae2221c44f8d8b280229625f7c5e5295a1c0c30581ff080600b2119c28d096208ca271c6e1241908ce271828d0af611b4a96938d17de15ec9c6865f0e3e1b842279555242a0874aab86e5255a2a5c2b88887111e12bc1199180aaaf1b8421c8939153e2b943be92ad0ae21b04a0d85610cee0614931869ea42b1ca45219215146155563948a5d242a292a9c6ca99271a2bb2a96c4e3051a11b4a968aeb17df296c5718af914822bdc2b8871d043a199c5f783df2aa712bc557552d851a11b4a96953509e60874aa5857115ce29b4aa7c5dd0e3e1b8417f86f52a7e2024401888f0f1a139c8c0554b843a197c38f86e10e5e221c406888f2a7e46041ef84af14c9496e2578ab089e7197c38f86e1147615c4443888f24b613caa9ac65f0e3e1b8452a8571110e223c2578a4d24b7190492d552d8e3e1b8452b8adf15de24b451e85710cc61cbc465882f101a1e648f18a6f05fe1bd41b593e72a4b49c41938315072a071ca6fc67f0cfa03ac0fa44e3851a11b4a6f84e309625494575547ba8f6476aa92cae315f229042b8851d0e3a199ca9a537d8a4214742578aa889e712bc51944e3a9be0a3423684b126fa177438f86e109e614745738a3b14da1bb410e82ff2a7e2024401888f0f1a138c8c044f38cbe1c7ca9a857115ce28ec376821d24f222ec4458805230213cc18c537d8e3e1b8456f8aef147a15c49be54df94b60a342368a57096228aca6f950b8ae22952a6fc6e1042e548c31e84af1499514632f885724ca22f442e8319062a1adc35584f90bf21c2a9c6c6e525591f463e8851d096251423e8d38d23b62e1a0a9c8610fa2054aa69c6d706b551f631e925aa8a32f8c33c8bdca6fb1bb44ccc66329bd0a362368439051a1dbc412950b13322ad451b8acd159629a45648a510cc208742ef953f1012223c44f85ff0ca618c433b8acf24531be43b1513585be1a7a7f8c6f726f92666236828d104a26647f88abf14822bc45398b4d15d60f8410e85db05fe518c3014ff1887220947f88f71104a) (q (ReplayFast.packedGroup 6 0x2ec566412b8cd604aa077c6e321b502ee07789910cda0a943e889910cda02ec394843b06ba11d4942443b93320a944c880bb04be03bc24b845b00560f5421d86fb29a218ac345930488771dd421d8b310dc610e423c86770aa650cc1b286e30e3e506c6648b550cc60b948eb4553a83635846648d5b18762d541b5929a88f3125c3b586e30e3e10e456884b11662240433188cb1132362c56542a5932219b405d87750dca1e4c79540bb81de238c05d87ff06ba1df438f825f01de196c21c89910cda2d5c37184b1054a35346b68d5f1aae197c2ee856b1ed622d4a0d826110e619dc9f4869f0982125c23c9262854b03bc33682a50cb6154c24f845b005600a431784b508ea2d7c36192ac8c5f0d7405f837705aa062c1ab455381de19b415284b10ffe0d7438f825f0cb610e424b84b508ea116c956802b07aa1b0c35d8b5f06ee0d4c1aa8261133605d4317897b111a198c350856b1ab235442a98d5296bf0d74062827506f20d4a152c66d29720a925abc99101761ffc12f80ef178e528c5e88bd3179612c45e4856b095e2eb4293863d286926460778e2892f72d545ae855316ad22366a48d4f0aa6352a05dc0bb04be03bc3b7888d1322127c347897b07063c72598cb5f1589264624b876a8f2b1e5438540bb81de02ec471c66b092e53ba05dc0ef087602ea2a9c6ed0cbe18c47ed8d8a8177097c4cc80ef087202ec32f85dd0aa633146688ccf198e16244718ccb1662194c960948e8aa7197c71486e30e3e154c6a68d6d1aae16242b588cb23c645fc62045538bba197c21c8991158a12bc5b08d590aa61bb410d91ee96c31b8c2b58b3128352d7e2b58ac696770dac70e4b318cee53d2586c65f23da4fd24c8c65f0dc626445868d671aa616242b588d306d630f24c8c65f1a8e353c6a589910cf2238c2dc941a817703bc12f89991c5219b46a48d611abe33246a885890ad602ec37686e30eb60dac61d40bb8cc602ec5aa4b0d8cbe1c7c37786310e1622ec44d88a51b1615ac6ac499984be29424c8c65f1b1618c44c848e39b164b0423648d78cce22923ffc76f01de0dec3ff876911ae238a448c3df27ea4f5444848e3893e115a46bc66d0ede03bc32d872906be1e4c79594bb297a531435d838129fa4aca3ffc76f06ba0dec3b492d7093e1a3c3ff845a84bf03bc12f899911ad1dae32d88e30ed526663b7865b0e021d9c74088e38702504a46bc25f01de2236a6584568e1b489c9fa425f81de097c3368e2889e721ec422428da60a18ba12fc0ef0876097c07784f30e1a0a343e8470d81de097c21c870d15f21c7427986e115c62b645208aeb27da199c8fb470d81de097c56c856d0e1913ce2b685711ae111be28d83df09e9097e077825f0fa210ec21c8e2908de54d42798ff12a9511be38f86e115be2bbc56a8a3d0ae211ba12fc25f0eea1b940778f2b1c521e4e2b480ba84bf03bc21d825e8ea3015c206470d81de0a3605d8e2884bf03bc12f828d0fa1157637792b4851b0a3412f446d8cf21bcc3ab428d81de0a347a894ec851b03bc32d857101760a32223c4c309c50a3622c802b00520f54a95921c84bf1c7c37080ef08723ab4223879304be0a34236865f0bba2b6c2b684c30aba4fb42a3941b119631543a882ff0f19157632f871f23ed11b66bc856d0ab90a361ae86e108720a34386856d111a11b451d486f85fe19ec7a2470d95a61b842b8851d1c521c34236c63f08d91c3637692791176222ca3e84af16751a8e1f09204851b1bb438f86e106720a342b684c30e1a3c045b4866310ae232c409886b11323bd46c588d71b0a1c0c62782ff23ea0ca42ec822f0c550a36376871f0dc235bc5b085711331097e3c9835d0e3e1b8421c825f051a2fa45eb8be10d46177426193ed0b120984437887311c62e2c45686f506ca3c8c453428d9c6e097c1ae84391c520a3452b488d89861774376871f0dc24fb42c4886f10e221cc453889f11c60bf477b92a525211f6e10b91ee888f3ab438f86e101de10e43c987db161a15b45af8447166a11bc66c44478ada1c7c37086ed16ce197c7808b31043a111c42b888d230213c47814b679e02335a5afc56d0e3e1b845af855d0cbe232c43593ed15c92d7e261856d0e3e1b843768f0116be197c2ee844710ae0a1c8fa84f1111a2d9a5afc71f0dc22da433188a51196237444c8d8b29ee19dc9388c4e961b2c3439685711ae62d7c6b786ed043a17749e24b0d95b61c7c37086ed161a197c2ee844710ae0a1c272888d114e13c45b3c31123012c365b08d6f0cc6147414347db9c6e1f6c12f871f0dc22c34a6a8be0961b3c0452a47db9c6e097c38f86e117aa348c5eb47938872297c3c98afb09862c3438f86e106722bbc32f941b289a111c42b88cb0582042c45e886b0a8e3bd424a81a102f21f6c43d90f90d091e4e586871f0dc235d46c18d7b16ce147432f821d0f253fc62b6857115a53ab60778e2901de3ab405d8f518ada2b4a791c2fd06a53ab62b880ba9c6f15b42b88bd49c53125c22b4b0d8ada15c46ba47ff805609d221dc49708751f460958e288df3009c13a46038a3a313a2aec71f0dc236245b98d7908df198ca6a446d843a548a223c71f0dc25142146c71f0dc24e0ca0d88571196098433b888d10d651f414684af04d62ebca78923c851b1b8438f8857117a1f42135c6cb0daa) (ReplayFast.packedGroup 6 0x55b45045577977251ec616543b86d22fda427c651109d343e6878fc12876440a9a9c30126a5096e10a825aaaeb149c6405573842a306aab8c1bb0a2d4c7636e931ca7072cf428e8b389e071b744808f02a3cb2d0c5b6851b16b53f9e05a80b70d252e6e36e8b9a9a1f343c7f351b7893612fa8bec499097d455e8be9005049a455a679c2d9047d280e5018a010a5633ca501c5250a3a280a8bac6ed23c9355e8ba91b7067a433a686c6a909e931f62b985c8941331f41b78c188a53343450485291aad3566286816a9a1f094c1238fd299b30cbc8d34ccf9ffe45ec1269152997755c46878d58837b04dc0de4c41a70631025fdc51d17f530e661c8cbd199e146c66c4c399872148428e8cbaaae3347c6b6851b1b29343e290851d1a1d318e3798c62aad749c4ab58758aadf462c8bc839321dd27e61b389f89fcf44f4a1d8fe698e30c3c6dc400380c2000a606cc7106de3032ab6c36b2ad70da4603556981f603f436c555daaba44f41288fe6aacf13641eb556586020bfc5ff5563a73a4e3aa76d4ed24e1558611a9252aabf040428a4e1d86ce3872aaec24f04b23f4aa55d4ab291d39261bb8e48804b00640128063081e10da4e7d55d0a4214944e7555d967214b44e9555baab614842928a06aab733e42968a1489f30c4427c4e5f8a2a397c2874f23843a3c8a5eccbc50ade2f62896c0b501660e32893d10d225a19448934efb89563bea329c5dd0ca555662c2917eaaaf0b341c655558e3a1c7c6b5555386d60e52aa7c3d90b9954c61f09530aa97167c4125535a88e1d62a98c3df19dd33a61f08ce8a4970e04347876499d30f7c67444b38702492c1a944a38966128c062552d8efa0eea785c2ff1e154a4ea1a92929e173c2c28152158e3e15bc90a4f0b821249ea6bacf0b0bfd267638186d90bd626723edc6f10fb5097e45d88b910da478c12f85488fb7177432f87da8b871df445c88c323c6220c94885c306ca06fc6ba48d98dda2362734ce690bfd54ae02b8de4aa530d946de47db8c7e1f6aa92c13d06692de6333865f16f1548e3b78687104a38fc34f54ff90621e9aa7ec76f0ec939a64478e6890df1bc443752778ede49da6e3cdc71111378617f8de0a9ef0c346b054f584362c4aa78d17f29db49fca9f54e38cda4882a6bc5dd0ca95356371875b0d5649ea887c21b221d1c3638f870ca9a3146c1ef8544a21f54fc9e0910e96cb1c8438f8b64a9970874a31d463221d5316390871f1aed4dfe44385dd26fd530e94b83149ee308d4311446b888611aa448c51b11212d367b88b4ca97b1b7ca914ed98e3e1b849138ed8a977013409154b985b250aaa45c60b00ae088a8f2d27923ca1d62294c52919f551f606084bea8a31364a8a53378dba4cdaa1ac49d08ad50ce965883ea53f1adc8f65247a53e1022173d23d248e0d52170c2e705c22b5a933c37b24cd507638e871f1b41504e24e8454a803230444b8622a7d31e0c42c53d585fe49ea93ac1fb24e94f2e33594ac9e1f19ac3064d278e0248a2671c6f11e9a15125e0c66b27952d6692c9278968f2d1c334866116b12d1e6938663168d2c3e6718bc1161d12e626184b89a670074015840896d73c3c40683130d621aac7814b4996d619843318b4896d734cc3348b6a9a1b343450453c58a3a14842928a02a71b1bc43778c3c9a1b147c2918d0c9ab335642938cfca707315428d8c2aa6930bfc3788324a6331f2c2884c399872331a96bc2e507294b469688bb717c2146c5e852d1a5ae4b442938baca5af2ec42908bc89873149c65c4a17987214846114a099442282428d8a16a59b4a6c1a952c18dba4c625e0c66917814ace94d8354a54b133ca8a529b86160c34016526786aa1b2c933527b8dc649ea949c45729fe1462942d52924513c3e4628f0ea4eb0b2413a52678ee60dec933835724970b543b2524382264b340e652298ee60dec3b35215919621ac25c41e78dce19ac0f3520d8dda4f42902c6e70e520c2c2f486d89a87350c330866316a1350e5bd86691a8547de8fb86610cc62d3a8fbcb790cd2350286dc4c10d6e436a8f6c2150625476616c862aa30319c4a7150dba9f2141a836c20d267d3f6e0ff82229eaf0854a9f4f518de24ad2223c721088d0e664528829073126a6394802d061626a27a2c3cd08b11db63b692289e474e3c78ed1ef11761ad4a3c4f0b8d56518a780d48b0e1d3ab62c085009c6f04247b34dab8cde3caa6c1c66b0c2535ee9e092929ae3199c6b84d7395d6199c5204d358af2490a697c2cb0d3d1ffe3ff856f0ad634d23ffcd730ae634ba0bec17d0ffe38a26bac333077135c610e80ee9adf2b942b58ada9ac348f492583549a9b29542b58a529a971ba433685812559351e36e8f029a472a542b58a9699af1b747854cc99b5649e25e5c57909a214049038b67879a2d8602a840a96bf18dca6b8d8a96af04249de4999879a549a480c6ed120126461ff850092f719ac9f549018dde2bd2471c20d0c1905f605d84d10af215843ff817c911b1c0c4d447ffaa3602ea3e8c65f0cc628f20bec49708aa00ac012801f02f91e4e560857315c91dae1b591db2a0622e42dd91e311591a8656f85731575196e08492068aa7154c9de462f8ae62a422a9c1090a0511e65738573158510ee52a8573149d0a962bc84d100ae014c283425fa52205d47ab40bb84be)))) (q (q (ReplayFast.packedGroup 6 0x8041689304abf7011c09146819b0a356c28e8d988c1f0f542b285610c1e0f34a0944f389e61a02afcc4950b81384602e805f06511ece33787b296db0ca45b6805d1c2157de16c82429e3b15e47bc4d759e3a1a9c6ba4f1d9e3a1c2a6e8c6ef1ba121be371886e8457015c11553678e0617944bd93cb07fa4d9c31550178bd618aa3abc6ef0cf21d5a1eac6d30ac215941ea941296db0c9419481a32695275636b901693a757dc4ea851d13a5147e5ad8b6d0a3e275aafbc52b0a4a2d4aafac59102f64bd443a55f389b61452af8c35d06ae0eec0d495d0abc31774447889f2bc217faa96c36105ea54b2af7d2230a1d4dfe36f937eab7b19bc956559380ca4acc07f802ca5d701fc000800525d55416310861d233949a637a92691159527e6cd8d418cca3502972cee10a1d49fe1e280430f15484e0d692e4a41b080c1204e63806603b4067817b2b7a01ba6ddc1a51bd13326248942e822f1f1c9658116934b038403181bb195d268e24583c908252686076819502f5262621684611cc5261e07f8308930b06ac0ae81e08f7b00cc3de439f874e0e7c3a6497f834a04c24bec3c3083e13c41f1445381b6125c23b809b003e114a4a0c9411051258e2bc8dba92b3051485148ed833223b24abc66f246d24562b893fc83db0c0490640bd8dfa02f49098929122a24e4295851d004200644ab811d03da23ca4abc06500c60cbc0b8494ba4fe4e124a4c32f2315245648a95ee92870d9c4974915a01e02f448a87010dd649e445c91e3121245fc49e4941903624ba47bcd5d11ed24be180834291df0c1c19248ed819e072c95c806e90ff05d445b45c387f251c205ec6fd0b8621fc4ad86fd12de0bfc4948701135a1c7405e80b92a0a391498d81ed131216d408485731a6a0fe44d1866524f521fe2e187010e061b2449480bd017223b4009887f135625b44bf871d1c8a4c6c4c385b50ae634d42bc83f913421994785487f8d921c0c38085c311da24bc75685c30e061c0447688ef10fd24be47786bb017a02c425f83d900260e241ff858112fa1734333865d293e2502477c9290e0202f405c8e45263607b42da81091a6a0f641fc88ef05fe250c4c2892f21f1250e2bc86bb0d920e242b98d5d134a1c74785865d0cd2527c4a148ef92c635744b448ed817a02e44ac931b0b6a34d41ec89491c8a0fe44a58d5d12ad170e49495ef2b264c6c2c287010dfa1bac66488ed11e623f42b8851d11b249e41b788ef06ba170a664ccc900ca018c0108019024a05aa664d31b037e1614375891d923a15c428e8cc8ab2724a4af780b9016201940318021003204f4295812303c2564aaf7c6fd127157b61999452abd71c0403284d72bd316a428c55e7900a1c8c180878d114a15a486d55e58af2157aaf1c30706ce0c92af0cff1041a098415455df8cde1df417a869eabbb46f430855db8cd6535e1fc93ea9ef704fc7bd524b8ede492a329c65f0ca53fc632f94d683cf1c940f34b319fe22cc2a59c67529654fd632f93f49ec719c47b142ab81960aaaa2ac57728a956d633995b4994b1c7465255d98e3a32d2a86c6e32a194f7e38f93de9b83050c6e0448381b6120a9c5c6dd271500d636f8034a50f065494355d7807e10941e185f909e20f9aa40c07f2901235e36f88d6a51317049449280abab0bcc17680c4aba715bc42b53d98afa4f62348c6ff0d221d92ae8c0e526e112ce3b282d509660d5c081818a9e4f3c9c3854f298d1a3ca22d1c5a31d014cc61679330ab9f0dfc1be80c4a987530cac054e98b2e3556a748cf90a4e3552ae6d08b1ffa050485855cb8b1222b2ae4c04b00f155f60fb90092afa4062344c68910b1571e16c869eab8b1b243658106ab87179c1f9860aab83184c30685e708112e6631b8b98888f15b422355bfa5ce01caaded2f50f3d56ee2c285d6ab7319e45e649eb86d227aa620c497097d285e50b8c40ab6f116403955b58bd2087c3064209841209eaac1c68b04f53396ac18ce4ab67395413d55b188ae01caad7c5e91e1d56b609a8106aaff3ff48948249229d0a2e132828aa8ab165c798544fa89e3ed4a2a8f84911b133c446541184ca55cca088654a6a34d4445854c7860256a265ac7230e3e32d2652c7210e46329264cc6690cc632628b1c6ab2501447638194c6a21b0da4abf504ba09644741409112a0af458c82b910cab5706ec1aa51678e7e1a7a88ad11522ce4174141911ea22b445413f828520b144568268281222956a61b48342ab4f15145d055a591624d4403955a382561152ad0c2c904e551f6059947cab3f3f9c34f559d9fce46daacdc0570c154b7605f92dc84f307ec13c548b8daa07f4a45536da6da05c2accc1b101fe04ea72ac0b51ca9565e0d981909dd7009c7755575a4a2182a64ec3cd00593216aba8c850a423272abac51d2ae93c1636e8f04ab27564c83e8f8b028a41d2acac2f50561564eac98fa102964272ac9c13f02823edaac8c16b29cf0194a73558f8efa0bd415483bb2b1b0b4c13d535ba6b601caab6c3d308a5285e50b85272ad9201e403831298c74a044568c62ab1706e40b54541903619ec2a08342a9471b8ca51558985ae08faac3c2db0d25561637a8f6cab0732dc1b38c6aab030da41cb557fa5ae4a5c60d557d88424032abdd4130ac955e607981f4aadb307c611851d185546de8db869e9413) (q (ReplayFast.packedGroup 6 0x64c0548199032a065c7c780f9024e0ce4964817902a2429c1a890b482f33e6c99c8f94811f4a741ce8001011e05e40434239a8ae05440a290b0811f08e40478001073a15f43bf81bf0bae4a742db84b7072200ec12282151499091606588ff011238fc3d687e3039e06640cb8f9b02a242d211cc001073a4a7411c824502f2021c12982551f4505e69d98001027a01540bc424581964a749d9839d000204f402a83910b6e065c0e787df0f52091404381799dd60472047c1bf253a4ecc1ce80010efe15f42eb85b70dd209cc0bc808e847308e40a88145215508e611c8f9682f306fc721813d00aa032c1c8869b075258441ae811d18fe009c0748f8f032a073c3ef92f502f201b4ad08fdf067a3fd2139c1bf01964a749d9839d000204f42be877f0bae01541c885b723fa14dc2ad8f8f032a073c08e87df01d2521a047c273083a1dfc0df85d701960e442db808f0e9211f41dd88650376021c12287ad0fc6073c0ca8f8f01f21742043c08702a22562047c13d00aa032c1c8940318fe04747c78195039e1f7c3d48245011d09ce48c81450473051c7f7408f80da3bac043cfc9028e3e4a000c39d037e1dfc2be93b30bae032c94e83910b6e1ba40e987e10fbe1f743d087c90f523fa411c8695280631fc13b82732b4a1e0434a857d0dd248d43bf874d037e032c94e93b3073a0e442db81d30fc21f243ef87a91fd208e42eb87dd0f42500c63f827704e61f943c780870566023c29a8089006200040ca8fa4811f015406581bf07224f24775811d02e20e6c38d40878f0215f434a86e90efe1d3491a81bf01964a749d9839d072216dc0e987e10f921f7c3d48fe9096e08e42eb87dd0f42500c63f827704e613f42b287e50f1e0214251898f010e4f2438d40878196023c043845d0879021e065808f037e0ed400987c900aa02141c8899502320cac175840b005a17c40f5808685d7032c015930521420bac41e408f811e022451c8a410062110c7e34087810a412c043843d811600c49cd8fbe810f4c9403e8087087e2b645408265088210f420d9110887f1c84221843f12662bdc5398a5b0bc61e1c36e86f1099637824cac9bf132a26ba251c05503760e6c0b889bf023a23a44d78eeb0946265682589bb0886271a4c7c6150f52032c1c882430e371c6c175898f049a3f8c7f084251fc9263e7e18fce8e371c6c89f914508523f4241ed0bf213e43fc63947818d2a15f437492350efe1d340df80cb253a4ecc1ce83910b6e074c3f087c90fbe1ea47f482390bae1f743d0940318fe09dc13980550f020e6c7d6400180fa000401888851f8a122c7e3478182e20ed408e802724b909ce3bf86e90afa500c02a878126520b2441e83b1246a05c4139802702391e062be80550dd2263c0448005132a0bd43c0498f8afa1ba402a827d131d265699e934b1041263e3c0899512e610943f547818d320ec40b8811d138e3bac8934277a80600ec044827d05061e041788277109a0ec40b8821513611e0601d808904fa091403e8919131e3f747d38fed1fd6456407983c90f023f424c7c28304fa0834042898f22b2445421391648d2b08e425b8fe9072216dc06581d30fbe1ea43f087a1264a06fc9d9929d0d2924668558f97084e42a2432c0550c1238ba34ac57d0efe175c3a486e909321ccc34d83bb0376523423e8055097a19ac34a866f25f2102c01580291dfa0b5c432822b2c3214d4404c031011114d604291150a6a2022432c20d048a263c7ee48099f96109c8974535884a10c49cd8fea8473032c1c885b703a61f843d0960d10ca4a742708809047218fc805423981960e442db81d30fc21e84b0684b71fd2219499287dd073a06fc94e807d09c214d47d0900d202601741e4848b215a10541598615123227bc11c82431fb1202625b8fe9037e20249d9491982e20cac558480993721dfc2be85d709fa015408483d90dd2046448c8a4d15560ffc1f98aa3005a19aca018c7f14f615949c28aa7101215bc42995b514662abc22193faa15b3e848069013032e122c442500b8a5e40627f4c57d0efe06fc80585d68e37032c7f4825122ae42b438d90c49fd33fa47d3871b1f2d3f0e018825901120a0489d4fad819645649e78fad21423f0c7dd9109220a109cb064fc3849a3f0c7c9871b1f494286850911921821c6c8804fad819609144c78fe91f4e3e5c38d8fd0931f5834124898f084e450a1cec57d0efe06fc9d985d701964a741c885b72c26074c3f087df264a1e843d48c9320160e72649c0f700aa324a1cec77f0afa175c1ce83b50372019424c9262873b1dfc2be96150bae03dc03284fd00aa0214374961706c20d741ce811d0a1a3eb49b682db05ae31c401681ff2c3200c44c7960d0112109c88a56199fba58647e34fdd807609147ee8088ac333eec7e6934d1f894db68e4936cac2f1dfc2be86e90d360efab0ac7270e6e47f40398c05098e0efab09c13d01ee015408e50998a6e062a175c281056a0baa7d6c20724b93e3e7c78fad028a4262b08c39d0d350ea61d4869aac1f1e8c433852eac1b00c40374f8f82a2051c7c7560b8872157ab03c01b2c0d58261838342a9ab1c74a6a422b80ae00b41f9822aac0f00a42054c71805600a46385605827e40b2b01c03b01155806339860aabff2b844e281c7153548060dc9200abfb29b411a8ae08403) (ReplayFast.packedGroup 6 0x3fa2476c21b1ab50ca6084816b026e0bfc3728173065e043c2788065025204f436189dd0b6e146c28e8d5b28f2204419486a70dea180457d88931f222034a708c1b11562a2a194c6e507221b9c35f86bb0e8a1ce4360832706520d941178235077623b44f28af293bb04240b5817313ce0bfc372832f00ca04a43a1873915ca175c82a89df0b0a277457d49e7821205ac09b82ff0dca05cc1978391021e0194094813d0dce1afc35d87450e721b0429086f126f60c9c1948365045e08d41dd89df11da2b844f2c2251d623e5caea41d384be00d44318a2503a5277e39c87450dca0cbc1dd813700ca1d0c2eb859d24c523b66df8e6511da3a8a0e9c6e503a616dc4ef46b58d6a0c4a0e9c10902e61b941978391021e04f47448de31e9e033c213806f2572074a4efd54514e9097e3748a69144a00d4084886302e605ac03281290d7e1aec36187450dca1ba4360832f04be2f4409b850f0de2161438588b923c6203c4f289df17a64a441b794ab172619dc1a982011d6256e45e749df8e721d141dd86bb13be1d924f2c6e90dca2f443788365128a0c9c5e9830706f62e4a12fc25f1f49277e1678cd484bf0bfc01a810910c605ac3728173065e289409486f10e1622ec45c8805101e0c9c1b2953f2a5a085437386e904bd27761b2926893b3583c0374863806a28942a4815f1e49152635d86c10a290cee3738049045207ec11287450e8201145b182ac86234bb4431425f84362d5201aca25006a05347448035144a097c2928c930a561d143a0833b189a377c06e807b062215247d68fa703be030c4c995d50561264e37388f48a931b9c3748d5104362f2219dca25006a053c6f143119bbe3ae212fcf9b1f4900d601a86e5139100d651286e70d861d1437286e9062227744f388eb13c6278427884e509de148484f89db13d22f9437685850b2e277c4c989e5271e251401a88bb04be21b44ec833b0a910c4651290ad140e324c374821b0e860c441ec8a151426264c500852707ba27bc2588a0c942b1ba46e8865f14290c46374821b2152284c37783110d6e4cfa854c6e9132628042938a11213e28643768b0d1429281e29084f1215a289485f90a90dda2c3450350bfa15a289485f84e509e20c444c98a1ea17f324c27784e5215a28943618745213e2f942c28597139626fc7c7938f04be26d2856c6e70dd2503a854cc930dd2280c84f8a0aa1434e4487c4aff8cce2bfa84fc7431cce36cc8e482db1f5a5742188c5db0dde1c2c01a88bb0622222c3004fa79f4e031282ace671b6647241be837f2ba13e6e37285251f35412e3d48374a01b0254158500b886e3fb606d8feb88fe3b8a6adc6e70dca356c5764fe98dce1b945764fe5834637a27f0c5db27013f7e0eb85a10bad3f760be855e8e1b197c3864f278de23c9a7e7c5b11d013f2e64986bb0d824b927e2cd5f292636227dfc5211f7d3f0e37386e50dd23426684949319e93efe2938d509f5b1aec36093fe9f4f1674a0f4d539aa614ac5094fa58dca1ba45674a1f8a3a149450f4fa3959e3e6e0868a5c9ab71b9c3748ac90a3a2b7a649c6bb0d82519a5f6c68b0c4d28964c68c930c6a18fc3208f951ab628944c9c6bb0d7e1894360850f094214540dc868b0976264a512c6e5144a04345f64f978942143a6adc6350c7e19047ca86e70dca1ba425484bb095e009457986bf0d761b0428a8625026e356a7cac6e515613e4e34595d09acb1a2c34f4d5b8d160312649c98d0dce1b94649852115d9324e37386e515da18e43738aab0d821aec287851503721afc25d84991326324c37386e50dd212dc340499380ca03124c6c6e70d7e1aec37286e90d82264c6af898d0c72190c6ad8f9319e9264e35f86bb0dca1ba436086350c7e19046b2899319f63e4e28a86250a1e06e4250868b097603124bec04112f93e3e10d95629ee31bdc7b84f23abee003c34f4b89a2a642cc18f918e84b72e2412d4e43835e06a49424e2f81f20c226ffc36723aa0e5413095468aaf1c8c8eb43d387a6155c22d4de1aad200b26e3cee719c731fc2af4aff843a35d24f7c9ef0a422bfa66fc26f06b1324e8ec862498f300746ff447d88fa3d9a639c2d72855305610d8d7497d319cc30649918b02264257fc50114212b66250933093df14842678a10932b1c042d98766931f0dbc378863911de4dbc9c74959836a56aa499c57b0abd23be11a88ee923323fca228fca91ff23fc1268249224123fe885825322892336181831490cb016c068883d856a2b5a3f2c6ed0cce3c8a3d3c6e90e4e15e43a6478f8eda38fc8ad47878b12523a3c0c0eb032e490a38dc7470e960ab234acb2904362bfa2f1d35b079a01ca2f0c4cf1ece324c28045d18a3a338a29ac56d098617741f085e10886371a251d3b30afa11f602a850088830dbc1838340887f03e407e8560887b0b54ae843b5a30e187c8a343a981c20c6a1ceccdf18f20dbc60a439b85aa09ea175c6f7046a578a13bc277225645ec123915284ef09dc12a824b227909de88b824f220509ce1ee85e0848b511c9f341cf81ca175a0bcc41f09e22a92054c215042e2fa2047c08f170a085458e408f8436085c57e408780923f6a01dc24d20a9000694e93b3073a00040df8e43027a15f41c885b70dd2023c13e92350ce600ec46680868077032c01d80890f4e1eb43f887e3039e))) (q (ReplayFast.packedGroup 6 0xce61e192b0852b0bd43728267865e388c01a915683d73ee478f412f808e049200ac01505ea1b9419740318f8e4cb42ca40158062005205dc197025d00c612b8f24802b07ac14a82911efe1b9c374866f002a1d4402b84af081d008e0649362802b07ac01182ef209e005401886991c3612542498e131f3e3b82018d04f002a029c17a813300460a5401881eb05223dfc13e936308ba02ec34c8e5104ce3d8424a8f5884cf123c2308f42802b07ac14a82911efe008c3a186c105ee005434c8e1704ce383c24b952708b612bc19c81a9035e158219cc6bf0d764ccc3128df684cf1a6470d82910d7e385c6fd86bb0ca2099c70586250c364d3c4d38df709523cba133ce1b0e861aec39c86c1035206b40d78deb0ac21d947018e130eaa150c6c0401585ea04cc14a803104fa032400a936280631b94374813d066e4c348a2814f1e3d00560f5829505223dfc17a845d002a381c34c80371c2e386ca938e0f078a00c409e806f0f3a4bb49588e0a80631b9419b8e00802b11740f5829505223dfc01181330dca0bdc17a827d0176099c2308ef30d323d0c00a813d066e3c5a00ac651058200c403e805b00de1e743f888311096221472882690d063cec00a858f0899099e018807d00b63be434c8f5d1ec20b0419c813d00de1e74442819303ca12dc13343398dca0cdc78d40bb8e861ba436084552826116406080bb0312158214ac1eb1be6413c17a8295027a09f446842958dca53aa133c6e71f2a18fc55541eb86720a7c14a8e9500460bbc13e869904ce413c75e82c11d56124c0f54339853e0a5474a802305ee0bbc13e80a5014e413c7f581eb9d4e1a6475e8eb90d7e1aec39c8eab0c4a0f0c958861b118e20fc4228067047e4cb443d8ee103d64eec34287631d6a0ce43aa92131d45008e17782f50046033c0648e65274237ba276c05502490e6602681248047016c17782f504ce008c7328e7927420a4401b8f7f1cd63a0c34c8e8d058237bc7448e791b4a413c37286e90db60bd416f87b7109e12c461c8fc3131a17d42768398909f549c73f84610ca233b23dbc6991d1a1b9c374827d095e12a4a9380251e5e39fc0c9848f08c21eda011c6990d7e1aec31280228f5700dc4c44023a09e1a6402d86e70dca0bbc0118067269e08fc5918eb91d7a00ac0f58e950f563aac30d884e8f571a6475e82c1010209f425784a92a4e3cbc75781930ca2123c9b04023a09e1a6417a88c71d821eac01180191db93b060e98df78dce1b9476b884f9a3218fc68847ab8d32413c13388c705220bd417793a11efe016c13e84af0952115479781930f563cfc7b78e171eba3b9401b8461091e464a3d5c7ab04a23ba23d5c7ab04a23b4c6fb8ec11db60b041e28461109d1eae02d861d1dbe37dc7608edb02a258341608eee84cf1a6437386bf0d760bbc3d5862504ce08fca6088c79d72094474842678dce1ba400e82668f57413c17a866f04fa1174257847f0ea20a4475c8df30062231c3d587a120bd04ce37282f5065e04ca8acc4af081904ce09982ef004e1b9c0038e9d260a092476551578dca4b528a2c6e5066e388a7dcc0351c4504ce17b801b228a0bd47dc82ef02653d4e0d981068267006c03b80210d761b0425480c50266145276bced70c3a187c7a94ed79dd2186c76b514585ea4376372832f1b99435609981069f734bdc7dc505f8dca01bc09e825729d5413e17a904f20bd1d4637387450dd20abc7bf8750a0bf1b9419781d31e323c5c214929d1b99413e17a81d30dca0bd4210832f1e313ee637283371b99074e37281d29eff00ac00f90dc8d070b043414f779eee44ac8a982491ffd3dde7bb825104963f027bbd10304ae3f4a1acc35903660d4a7bac1d70bad00ee01d8f7f1eee093c7ba4f7f84a20964827403ba0be00ec7bf4ccfaaba333a4f6c1b50aa206324f5c9eb13d90cb63ba832c9f6343547d88fb89fa3533c52f4fb3a91608927a5c4c31e96151a5ffc36906d62ffa48cc9191fa242b47d94a0189e2107c500513f86d650ea7e8c91904aa095c1258fd0966f199459b513b81be44be0258076a243037c03d5119a43a101a88ac661242943fe34390fea223133ca8e510f8dba475a885d1db24de4752882c44328990916122917ea2030fe474250ff8dfe17943138c17254e4f2a862c6df283543061b492988283050484350bf8602530a856c25104b2095c88050a989164f6a84fc8052a7d4156335869e9fd319bc1af82ac9f77099482b4fb39f663eea7d6c4d70acd2fbe3388bee9f4f19c43054fa5823204d40b74f9b8b020ffc8de8f629f2f197c8874dd1a7ea2c3444986ab296d356e15782b1294e502a6a8ca830ae229fa60acacf0ae22b925e8c72d179f18fc60a4b558ae22b22512ca810ada29fa3ecc7250fb12856540856b1505284e0168187256528362b98a82940f19cc20294b093df0abc4f3c0d9013527962f4821f1ec5277e1b495352b0125061b489412b0127763328d74806b00d42a448eda666189a12fc6f126ae54fa0e9c32f1e4900d60e9803502ba289479241d3944a1b9c374825f09e2074c25b8f3f0962101a431cbdb042e2c220e9c1d304be1b9452a851d14b90ca610d821516d1074e0e980350212218c0b586e502e60cbc12f8065144a1d0c39c832913ba148447685d720aa277c2c28365128a12dc55949dd8436) (q (ReplayFast.packedGroup 6 0x99422042059eb623620d3d5012795068e39e873b1ebe121a0c9c2db266905fe09e8121289d04b607c818a81d3034c09640bb8bea1a0c1b5836f13ed002e294908a800740ec005800304b23dca005d02b001640ea008c201255e0aba005c0031ee6094412b9027255e4092001c0e9000640f403180bb0022002c81540e9800640f403180bb05b203849b840c780924f3a001d03b0006186c8194003a066124c81d929d206210841e18415108a4b0c0638003204e03a407080630176269c81588db203e0c7c81782cd09520312074c0e12076018c05d8f9d049e40a481584a92815000e001903b001e3ea44f540038cee018c001862901d201240fc802d026317ac42c40e98cee03a4314412d85764c9a074d03b018e038405d825d13d5031e81d9033253a40c4210903709260f0c20a884310f2038411d9023140640e40cd85bd0b261d54817902d1cb6145a006c4292561002e0738c02800700a481989892042000c2448491091640e481a855b08b5000e0059039001a000a008c9a7204d00360639027206605fc80f82c501d204b481e8621001a40bc166801081d3030c0639027001640e4819817f203e03a405188c720561fa416782c9026240f481487cd0c420812096c0c7204e05fc80f82c501d20b6c16a902f2052068c18f8e08818f04b4811823b1ee6069c30a817f203e017406382cb2056231c16282d12052020416b902f03464c9c9928419206504b606381a705a240a404082c5059640ac463817f203e017416b902f03464c9c3e480e900364b64096813d1ee61e4403c40c7801640e4001c0c702fe407c01080bb1dc2126481180c5032e03847b98145001640e44c49021206605fc80f82c501d24b640018083084640d4818855b23f9031e01080bb018e32ba005c00b204e05fc2c2898920420414013919b0481002e0bf901f00160c7c0c9902e8017269c8159033083640f4310827502fe407c0d282c501d2235400587888327064c81189a7205640cc20d903d0c4209d42c28989204205fc80f82c501d2006c01080bb205a0e84440838d20521db4040868d018e033c0628f73095201da346c1a52a4a4b6213ac17f203e03a416482cd205240bc18f827512fd064e11d81928837269c815817f203e069416280e901760b3c20d898d25b21e24346813d063e408c81783a51d1d26364c490210052009c04080832052263481a468d934e40ac167841b02fe407c0d282c501d24b643c481452c0a0c7c7b9868d205d263624f827b030e116a4c4c17f02ea5714af948d5a06605fc80f80e9004202ec06380c50932125c81c88d520691fa60bf901f004202ec71f80e7205e4ccc18f902684eb4b3c7ce41a7804e09020bfc17f034e40ac165902711b6064e0c98f72834f069c7b982592075069e0bf80b500361fa20bfc275016e05fc81789f9204e064c7b98e5b205905fe07f9021020203a40138365034e262498182750942127c0bf903884eb27e4813903b0176093c128902b13fe3dca0bfd03502fe0cf413a4989834e03fc810819f00fe0b144fc902700be106c56b8021017612240628a1120723354070902b049a3dca20dc0210176031c9b841a781fe40844fc9027004202ec81e841b018e031424c8497206640e481a8543034d09d613a9028834f4d344c481a6883740f407f9021033e27e4813805f00fe0b146069327264a04d4819841b23e240c420e95c913193036249903284eb09eca188274858b0b1415989f9804e4c12162c021204e0b1481e80bb093627e2346c2db00c602ec06f83a1071a1a340624c03859e4dc25ffc0cf02a201ba501ca03205640ec070831d04aa4092501c49901c202ec81d9333204e092c127902516c640aa102d2c31f39064e128903a8177081481380b317fe3dcc11d90232076300c815824b205a409418e8e57206e303480f8843245a051c10290270176064c5014c0da0762ffc7b98205204e107421a90332062187c20b4c03a0760814127902697ff40ec1028251204d2fee103827a942312448194a03863e40ba463c0d301a2408c11d8f728327064c0db81b3203e4b8c9a547e9918e4bda102c0bf260a07e48128205207609543f44205817e4c1410288590485274e0db9570931321e442147e98d3240aa12ec4a9266508ee816903b0fce059c11d825d13d508ee813903b134e40ac4e9832304964092008c9a7205500360d1805d063e002c993878926aa004411d400b801600343f447918c2a107481980610f21146e68e8d910a3635a220cc989083127fe03180df018927e615b82bd20564c8481449eba04a095481549d382ce40b23fdc2c10ff50f4e24e83d2934f093c81d499988e626624c6cf731313109c81b48dba076092c8128e572059231e0af902c883718841e18493083521ee46d93dd2611213e96b929723d9212e7e780c4825f1c7c09745298a52280c9e2852d0a4e2842418c9bd138214744e447f18cce19945a8439d873a32c41b38c648f6f317c66e836719591d463a88c1306de31da3a8c36b06d23002342c39d06d60da460146838bea27e44ff45f593d627d22c7d0ef1f6a052484d451f94123392247ca09091e0da45ff836b17f5123e606851d18220dbc63a444d8292053c0a8907086b30d7c1ac429593a6147a099c76f132904be39087231941005600a81330dd20bd486e812f0529) (ReplayFast.packedGroup 6 0xda42db874b1efe1614a3084af14ea285c46c50218e9629b480bc5971efd22b64568a6f0cbe29ca456c8ad2042405c32f90230b0a45fc46e88df100a204c7008a56a0471d2c1af8f31103e2a1280bc4d706be1d2c52d8e9b1512207c80b8560915b0d8454c865f1539207e1af81750e960dbc45b881f11ca22b42c28f7ea0431d2c1af8f732042197c57750218e960d7c57c8f7389ae16a47b98f78a02f16148bf88df1026380274dc36b0dea1cfc3a48803100a478c4148759270e0e52700c2ff2a7e51246e3c24724a50b0e161874b06be546c26b8dc71ecd2f2e3808767036627e2161c4d706be1d2c5e5920711b6042439f8e8507d622a416183d506be2b0453e83d5149e2aec9c2880d118a0f5426b865f21f2504c8498d3e97970b0c1af874b1796135c46d8f612c0e141a3cbc6fd1c021e5a161c74b06be1cfc69a83f31d3656d480b42bf85860afc89c4e9b8e7e1d2c1af91011a6a0ffc20288a907aa0d849038e9b1d16078c07b8331137601e411c50179ece3a6c7ad8f99817a51721eacf9907aa117480b501f9dc60a9a80bc7492b861d2c26b835f240e236ca098f7e8c1f01e4a2743d5a8c2183c7cc866108ba405c7c283d50b2e146a80bcf8529d20f563a5835f202e3b0c9b283d5133251c280bcf850b4e16a42cb8f950b563cbc3a4873f0d3e12ec06282d929521cfc1b09471086a30446674fc39d8614424a5c94b2911183e7e18feb1f32198422e835f0c1e0834a3d8a728c1f135c3a587490c1a183c76194a89fd7198457b4fdf865e333a7e1c66114b53ee67ca80c49f3f0da446c4f9d972a2e8ca448be28f6f522457747518ea21eda7ccc6650cc22baa7cac0bd28b13e3e39f88a89f0b1d2c1af8f7f9e623b0c28b4f738e023dbe76185129d3751542cb8e9a9edb1b2c36186d10dae2fea7b0ca110ac93d761b788ac9eb7046408d802c9d1b06547464e0f8afa383a70dc5791c351a8e33286a2832703940c946238de6188a602c195180927de07b89f688df15c42374f4b8ada3d2a7acc6e922210a2e331828a9eab18fc7c748ffa15a23fa432c08110c93d0e06596029d833b0460b4f3b849a4cea799c48b2905382e3bf8e0a91cf1df44734f2b819258323d9c2f50f653c7e38190169b77050c6dd4eb58cde3ad278dc5791e653c5e3808fce8947133c2514ef981ca0e240c945418e461502446c6e911193bce38e953889670e042594eef8cde563a774c1fb2b6537060758dc098c74a446314edb8cde4ed276cc65f28c52dae3718b6a912315c44484ed78cca3b62769c66329953b06a2195229d6b0d84aca4eaf86ba499a755c225045207ec38d4ea781ae3b8a751c4cf2bca062a74ac0d701353a3e029928a9d1b032c0e64e8b823a048402a8d3490130a044044e8983664be2741c55b24450ce621083389cff0b5c121445f8dba147422f48738c62345a22fc4c3116a111c439845f0a8d23be37b88ee8b5b16b47404e798cde0bd460995949cd7046c1fd85049ccb09bc91e4e638afe1f62351c5750d45396e3818e57899e143a711c6dd26b9386e69a89991e65385e33a8f2a9c271b9ca3541938936064a707d3b3099e3692139c6df0c66176c332922704e5382e2be95508e231ba43884e09a73e5602703cb0f1a8d380e1ff897a9c03178428a4de5854a379220cc3610efa1062311c5df0cf2188a6fdc6df0dc233d26fbc101061d37ce15882a706be0e6a6f7c08126c137ae4cc8ea49bb33bac79c4da5a632175a6c0c51501ee397a6b4c20319e5354e3788d0d8dba4e4a1dbc37b076e48a2672c21b0bfd338e39183070cf513e642d86e309f219ea2ddc6e30e3a22944698287105216f41cb45b9928a16e42dd94208f371bb41808c1b18ca201c40185bd0f3517fe37188870e5e223c40685fe99bb199c10e888b100a17fe35a85fe995f0da499b8f4711b223142dd8cae997f0c0438e874b0a06042485f85bf24f532c61b486ed19424a0446c88e50b7e32be417958098eb49a446e88e5100a206c4178c75270932862c285bb1e6205d44a0475b8dea0dac17f86e30e3a2294397875b24f62044414881f0b123db463ad581284a56a2637ce4518dd31969ce8f4686e715c41b94c13844a08a433793d6982322a419745c18ae61702606c14d1bf130160a58e62980704345494b7198360c640868a7e943f573c0998f28877318c4377933e876f1dcc1dc83b715b21d92508c189031e06d42af4085810a0a0482b4a03816a3a2a206c027005634cc5f7840c8827343493c40c78522031a188c4910b7a104c188852e93f337643b340a7907e1e7c20980a700dd27de0ac8c05132a04ea4f5c9eb191e0dac63649eb86ce0dbc65f49a7891a16f42c8445f88be369a3dec0ed0f79263604190a8931306b40f280b507091ab642b86ad0bf925fe1b8958706a5239e1b0866f0f4d236e671936491ab01348b548c781ae2116026809a8fd31c04a7e47cd8a3a335a3c8c3510ab11e2602480788edb06ec60b47558cda1dec8f447118ef649f2346c65f26fd171e20085c68d071ab48f745f58e7e1d2c7ef45eb8052239a2c9cac5021a294a2c7c06705b22dc2244ca1f1aa5106eae6841b20e6053c7cc441b8292050c7c2441985ea0eda11cc2390b1d10562678990863f19cc30842c58d8e1b247aa4275a44a3d5a12ec441116e09a4388817a8477)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd841af81750b4e123c3a481a9039e175c0df862d035606b42dc81210b7e17341eaca951526300c1ea45cd8cfa0a1e3bb82868b7f29e41029075211e41dc2ddc36b10f5169e2dd85a7151a243c2c945bb9246164c56e45a7860216ec2cf85a715a24ecc0848315101a23144548afb23b629da2ddc1cf0bae077c0d581ad132a169c56885b9899e14422d3cfd107a9123e4da88e9091e272c2c9c7010b3e1d8c2aec76703264722247c777136e272423cc67d1f3e0d0e0df95ba8587034c1a1428795b6069456783d5151505de3769279117620145b88177144a0b0c53f41778dda49e4462882f1176206c402830106d24e1443f867d1f3e4edc1a09175021a164c0bb81c50b1a14e415d81ef12361504143864b1bdd0f569c48f8686870d0c1a0817703de391a0d4c74b0e8a1cdc39f8749039e175c0d4862c86e70bfc53041a59f4627220bac35f02ea515476185970a2d05d61b0835f1f1e069426b874b02ea1c0c1b9848f08f21c742ae83d50b4e16ec5308a8706d63c2c50685b914fa18dc7228a7a8b7732fc65745a79b1a149c28083d914b229342e6910114ad0f562ae847906c20d7c0d28f8f06e6123c5258a7914c61c7426b874b07aa3c2c293862e8abb11e41b0835f06e6169c2ae8a968b4f11e41b0835f034a3e3c0ba848f0e062f745ca898f17051576ab28a6d240e3a6ca7c447986c20d7c40f8ae706c20d7c40f8aa10e960d841af853709ae06947c7881f02ea1bac1b9848f08f219fc546447994be2a845468a770e460c0478584791c8a2acc293899f116e52d4a129374891f207c57d8ae50e96297454f85370cb62a2c4a18a7486e705d438186eb1f1e0d841af81a50aba207c1b9874b0b4e16fc2dd8c75091d16fe60a8a9f15161d6c53a45bb8e3a16ec2b8851d1e0516ee53f8a93196216ea247c71d1412123c78145a794ba365428e8a508abb0d7c541817506be0d847c781a5103e1bac381837315ca2b844c78a6c86e72b9c57d8cb514be0dcc56841759f1e0d841af881f034a135c3a581750ac216142d385bf15f6528c40f874914be2b9c5468aa115a21c8c2b8851d06e622949d492c10aba1aa446e820d15ea138ca5687b68b7f0d841af81a51f1e1d2c2d3876b103e3d9c0848aa106be2b9c52f8a8d14ee1c8c9c2867f06021bc493d880527a216fc970476b903e2bea2d3c1751f1e0d842d3876b153d196e32d8a8a8ed71d2c26b835f1f1e15842c28a8b0a6e196e52e88bf14e9169e3a584d702ea15842c281a50dba0d841af881f0e3a1dac32d8bc5114a2374a4786770b56169c7ca88e28cb71dac1b0835f14f2196c469876b06c224bc2938a4b06023284317c62f1c8a2a3a650c71d034a49ea497c76b06c207b452548d38ed60d8454b476b8dba1c743a584d702ea15842c2936506c20d7c40f81a50ed6234c7ce88dd114a333421d951b1791234e3b5871d0e96135c0ba85610b0a0d7c0d28a4929120da446e88d3199a10ec5288e45149a149c657476b8e960d7c4978ca10ae615c46588a7f14fa391453d85270ed62982650c92f0e96135c0ba85610b0a3284a4483011f3e23744028315021213bc9038ac699430d7c541492f8dba1c743a584d702ea15842d585a70b0a0d841af881f034a229446e948f1f2a3b620bac35f034a05d465085850b4e16ac63f81890042382436e892f0e3a3b3c45288dd291e3b6633b88e29d9f0d841af874b1d9e29545418a9729124ebca634ecf9d9e481c5e24ecf8ae23b3c9038a509d9f32c49038d50925f0d7c6508c7f06c2207c4978ae70ae2481c568492f86be0d8440f8a8d06be0d8440f8aa106c20d7c40f892f14bd1ede2fc87b6925f1c8c0d2836106be207c70486dd11964d1c0ba867f125d38261af8f8f06c2207c57d835f194231fc2c281751f1e0d840d292070e3a528c60a88a5119623749a38a8b153e0da48b195a89b2b29746c68a5e9943135c1af8f6e928732843ad48b79b2a1bc493c88bb103622dc5468943154122de45b876b14f136565308a7710fe298a6c8c3672c1136365248caf1495238e39f874911c5207e3a5873f103d3336370950b114931d65e283691aa12f2e180821b1db12f165498571152d146e7e2865f0a3525260e38a9891c73cbc34f48d9999619e466648ad9b1a36442368d9490ff3bfca63481f8b522f2c7bc467f86ce3b3a33ece091e8d0f5637a836f0e96236493c858511763cc440d887e85874dac102ca7f021a26d20d2c2c307aa0d7c1b09021040a29e453e874b1ee6405ca3084af14920bfc53f867d062a0694544467d901a3a6c4628cb71976476a0d2c2ff151a24445418a8b121a0daca4a937522ea2364a8181a51ef619f433f81c926250816810835f06c21d2c7b9838705860f54102881f06de2a4480b9461095e0cbc61c918a903f1d2c7b98aa0840b4084456835f06c21d2c7b9838705860f5429b874906ce081440f85850b2e22fc56184af28c232ec4a448bf86ce0c1c63a917e903f3cc40ba8ec3117e486c4714205a0420d9c1ea9023040a2ef42cb8f84840b0f543a5835f1ee62f14a3090210586135c80b84af103e2f849688204978b2f8c2588bc4a0471d2c1af8f7314be40841ea8a4f0b6e518416184d70e9612bc40f92d10ac216148bf88df117a476c52e502186be29841af874b1ee629dc1b08a6306be0f54161902114ce) (q (ReplayFast.packedGroup 6 0x252c4b743d580ca018c010801906c21cfca52812507aa30440b743d580420064a5281252636167c39f836106be02e407980b10e961d1439b8749280e18b498883318662514c05d9086804711a40114393828e3e021c5ce510a2d0db61cb939f271d0c16568852115650ba611f8b2305960a9a0e8c1d10c150a8e09084a302390a6e07084b706390a1e5c985211721080e014801f0249051600c802100c605120e7c36106be073c143829b0eee4ecc08493d904062a7c18a880d118a4e3c550429b85fe0c045fa4203850e0d7c1b082a304060bfc5fa420386c20d7c0ba81cf0eee09f4151921127b24ecc08482870536329493d820318ee18f43328c6f18d90a8e1b0835f02ea073c9ec93b302121ddc143829b06020a8a101c2030e6e1d2c1b081cf0eee52849d98749220256d430683f312f23d6c14e8c090f120cdc7ac8241199d0a8e0ba835f194a0d843a58a9f24f60a8c54c91010c862a3a151c63d0cca2a3c7228a9085372a7c53c829b152a15bc5488e45082a2a3c31e8a9885372a7ca0b8aa08407073c363945d04050a1e1b08a4a840752849d984a307a252a407b84b71e7a50320e7c36115261ddc0e741d19e7a088430941cf86c200c425b8a9f0a422a3a0e2c3050fc106a6382832e82cf55b428a415382ee31820a2c12502dd00c60a2835f02ea17d40c6803121920d8439f8c1081e74afc6ed4031828a1d2c39f80f30bae00c40e2815d22f21cfc0a2874b01e6175c0e2815d02b6073c0a984ab05d1054e14e82cb2afd00c60a2873f0e9603cc7ba835f06c2376c0a2874b0e7e03cc2eb813d0b6e05d41b0827d02a6114c14d82a30352067c0e88031050e059c8b98203214d0a1e89990a30407150c246887d1ba9059e09e81ef0b2a1fd43e482531baa3e840b390b0806345bc89890b903de00c46ea41d182ba056c8d082b9033e3ff402d80d1234a01fc2a1848d0a7d06a68da91b322da06842a1848d0b2221dc43c87c910ca3754801921f2169054e0a2873f0e9603cc2eb81530a2e05748c541539cce051439f874b01e63dd42eb81cf02ea0d7c1b08153035207448d2854302ee2a020e8c73f028a06a43a580f30bae04f40ba827d038a056c8d091fd1ffa4654a1c9198838b03cc28b41a9828a1cfc3a580f30bae057428b4153857204f4835906102ba059c81f8f7d01a252042468495049a419c837858f20a503ce0d480f320c205140a985cf01e6080c0b88173026a0e62079c1a90b9e03cc0e2904705460a84869825321c507162db81450b42167c2ce85cf035203cc0e2813d06be0d8413e8195019e0a1c1b6903f1baa1f1c3e4932d0fc207441c9905d05260a7482c904d03de09242ca905320ca0b2c1c5439386be0d841c9838720c90db62e7814501e601a42cf81a90b6e16842ce81c5050e05ac25888d4860b1f246ea428782b2000c15182a120fe094c84241c580d204f40ba835f06c20424076803302d601941c38287019e07143f087df0f424bd403787b902ee41948d78fed084646b20bbc67f02ee2a82143c07f21ee43cc0cf904700b6114c14d82a305423fb406d80c5056643ec86f90d321c643d41e2848b03de034497441c5832a36ba079c1a90b9e051409e85b701e60a1c9168dd5038903ce2db81450b9e06a407980ed0b3e04f41af83610fc21f7c3e492f51baa0c140af83871efa400c14d8e4b1fc50c167d08203207d0a1e2db81450b9e06a4079813d050e07161828195039a034c0e2815f207e0a8485543059f6e057c84e42878fee04240d485cf0b3e16840a2813d0b6e04a40ce816b050e080c1af836104fa411c0e680d320ba0a4c82c8595277e4192143c19d027a16dc1439047039a034c82e8293053a41640f7904c850f0424094816b04070354256804481e704f40ba82031baa1f2491687e101e60a1c0b28f7d05360a8c7f181ef1f910a1e001829b0546420c0f7907e81e70a1c101819d01e6017403f813d060a059483e80d303990c167be845305463fb48098fc924fe4022143c1c502ca000c1509084838b3df41508fee8353173c0a981450b6e0d840e281a88407080c0ac81651f41080e83a815f1f1507163bb832e8383494427641a9827a06a409e827d026a43bc0ca8eb7005e00e4092908a82a705141af83610e961d1439b873f099e4ecc70794a10232054c03285e102ae14346388f5b1d1e080cabf41538e7e383c2e793b318fe054c0b290c929424ecc39f8e0f0b9e054c0b28fed20c21cfc9d981651c1e173c09e85b7035342c46ea87c90fc23a34877417786de298a0a9c1710e961cfc2678797065d05161af83610e961cfc0a2890302a6164c52f41539492292c0a9877714b9054e3a5873f08f105163a5873f06c20d7c0ba85a70e9e0e1c1af8175035216840c685850e7e1d2c1b085a7091e16dc13e85bf02a6133c92a84a327660b8c084811d01ee05149c28803101a20148f19347118a20a47a381770eee2a7a0bbc36922fe531cac090030f8a42d20a2ca79028a43cc85e85bb2139051664f9003028a42d20a9c5a1031a1614090815302ee2a0453c890d144a29fc10281c1038a130c27b908f20ee3d2c430836d212220342458315119a4bac182898c82ef1b8c1ea8177050d054e879907d02a60da460145bf8b9e06a20a9ca81144a29fc10285bf098613dc094815283531cfc39b87450e96) (ReplayFast.packedGroup 6 0x70c0e488bb118a03b40bd881b105e4c0c1a0883d276d091631c8aac840b16247cf41f3806202b4536411586be2984056c03106be02b408a81f30a3a2a0a0f9c115015a05d41af8031142a2a0c5408a490ba21c84261947b1ea20f642fd886f041a2a142ec831e822b1d2c1af80ad02123d9c53f40e98bbe3dc2056c03106c202b4084874b01d23d9c54b851d152503a6018817506c202b469187230de203a454a8a4b098651ec7a8886f24f208342f985d911762a6442d924d063d03a63a58361015a04247b38a92815b0c1c378827d06ce02b407491db296a4dd445d88b9118a04fc07581971ef6206c436880f105e1f1c3e491d52c120c941ca932d25961f840409425057a07cc06981f504d20734222856b0a8e130c123947b022903a60748367060e1c8c37881090dba00c40ba83610e961d2413e8f6716620814402881b114a4754b0482451e4e0e5c9af882b104e04a40a18dd510261f1c192932d057a07cc134864b0f1a13042728639049654fc9dc8bcc848b0c1c3788367040a2014382814d10620914193879910262314415870b072a18e412a953f14be3b0452c4245837e042409481cf865e05b2056c367060e073c0ba803102121d2c1228f6716620d9c18387230de21b7413e881b114a4754b0480ed250e02b41cb935f1056050c6ea88130f8e0c9499692f5057a07cc134864b0a8205ea056c175006204243a582451ece2cc436e8723114a1bc42de8ac709ca02b2122c367060e476ca5a93751176231409f819b01d63dec40d882f0f924754b0483950fc2020415a942501a607d42c381cc81d30d9c18382450cfa3e7c7a3937522ea066c45d88c500ba3dec24a881b105e1f248ea9553010203a2122c367060e0914a4488df11ca22f4409882f271509160ba803102121d2c7b38b31048a0974563858506ce1d6c3cd85890b7a0834793935f0bee04a46a4921b1e1d09765e48589178d0916084874b1ece1474272817500622cc439186f10dba081405688a4840b0d9c18381cf902220a445d938a815b206c67191d50c962b8a018c17506be0d843a5873f04fa16dc01881cf0eee0f5465282c3040a0c1c1b3833102124ecca5184530de211e42478343100a206ca9f91d52c1207bc0769287048a22fcafa8ac5015a13bc27284f109f2097432588a4848b0d9c1a1881b2c1203b4402953f23aa07bc01f86f1060e12b427b9581048a20bc29c854109461cba27bc74b0e7e06fc0a685d7022616143dd926926163dea256c36706862014a9f881b23aa07bc378874b0e7e13bc26184f109f2229425181bf0bae1614a2482551289128e32586f106ce277c7938245092a185c3fd448f8e7e1d2c1ea81092766114c25b830488f3297c37883670686206c8ea960914a2294c27784c3114a4c8c3258a5a88a704249d9873f0e960f546528a5d15f6069409e94a306ce0c1c37a84532b0225044ef8245105220bc56d85390a821cbc3228af688a70d9c18385b7037e175c2c2944924d2034c0cb808c86630b0c0e7820506ce0c1c39f874b06c20d7c01883d50eee0cc452e8315100620148f1880f268e20a48ea96091e122bec37a90bf2ad645fcac293b7092a0b040a3957886630b0c0e7820506be1cfc3a5836107aa0a1c22984b706610d0e3a5873f105223741cb83432911114e37883671e4e1c2c0df88b90bae478c2c2948914bd0cc60e782c3040a0a1c1b3835f06c21cfc3a583d5070e1ddc19887450e6e18e431f8643065e2ecc5da90872b6a25ec38185e500aa31c46f043cb9fda37ca143c367060e0c54401880d100a203c462882927150816161835f0e7e1d2c1b083d50eee0cc40e78749040a114c1438a8d2766133c6d2836b0b0a4a4446f881311ba2014a2482df128a168470084b70d3e3bf45c8868b17310a1e39f874b07960a1c2c295190bad0a1e1af81cf0e7e1d2c1b083d505862a341228287037e16742eb42878e7e1d2c1af8031039e1ddc1b083d50586081422983cb024217d41988ed9050d114e65b8b9d29b64ef40df88030bae478caac43cb86be073c39f874b06c20f5416183cb06d62a321e5c77706be081439f874b06c20f541c3832f210d0a1e93888dd11be20144098e01096e0a1a102c35f039e1cfc3a5836100620f543bb82c3066204249d98a8d06d61bd454582050eb2237446f88e5100a204c4178397037e175c25b85851c020a1a102c73f0e9219dc1028585226a5122102c35f0e961cfc33b84b70956238c1438f7504090b0e0e7835f06c205d4018877714c21cfc3a583d5194a29dc2298585148e0b0c4a58a748587291c2db810927660c04a51836914d6242c4838a7514d21bb4a44852509de130c085810f11ba237c47288a7100a206c436882f0626151cac093b707960b0a229c73f0e96175c0df845302124ecc53a8a690a4212dc5324453a17e291a1eac7010b3e1d9c8e481ad13f10cc60e783610e7e4c6c2cf8331127a2424010801928be049498d858500ca018c12281bf02d64c3a198c3d52636167c2c2873f06c20d7c05c80f300ce008400c81cf08f20cc4084812508a651744bb8971135626b44ae86eb060e0d9c1da8f8c866311e498d859f0e7e0d841af80b901e602c403280630e961d1439b8749276605bca03862d0661114e032806306be0424a42845302e206fc122447986c20cba229c961128e))) (q (ReplayFast.packedGroup 6 0x7a2010c4b70161006625b801307120194031802100321dcc0588c93024604940b583ab004902c605c80b103c223a40108019023e57b232dc0b9004257ac0c587010026019445586d70a290096012874c8c8b441c8a082531fad18de374857d0fb10096336866b004905162bc91fe80cf12043a640138026019c0a294611301188639095d2857b0bfc15e41e9817a0194a2c851683533cdc0b540a3814601ba033c067065e4a3425b80bc828b06a4033c9350e2e18dc033814511f623cc0f4857d1c8a5284a52910111e20f6447b88f883d318dc03381451f3223ca0a2c06300ca07a40b8406780ce18dc47584e10245019e032806300ce04240b784e1280d048e032814480cf1c5c31b84e100ca019c0a288fa80cf4c6c2c280652952138448a89290b3e051403380210032048c47e9089210246ec47c86210c3e52aa31bc06500c608e405c80b11bd918be2ed94008c5b094c7ec4627841a544a1dbc35d076d185e30b8d990c82346230bc63b0c6a3452135c6d50d961b4436b862b297209aa300c2d31ed917ee44b8f708bef1b9c3949205299113f6374956909fa3a3a2fac5e903f218322f9c70124961dbc3f4869f0ec60e0c66a45cd943e573c3f445bfa7ea16ee91f86528b4f011c03b459596aa2b7a194c32910c509fe13f90488b2701f404190408b230d7c1a9458d8dbe1b846af458b9eb614121f3c4f100820f9a2c3d3990559137626f84dd0059157602482288ab303f479c453f8ee2157229ccf3909da1842242c4851dc513e60278228828305047fa449f83160d6a0bbc49f08a9054e0a981771519092e2ed821b049513de9ce870889df1ba472644c186ba0d4a256c17d1e35128e31a863f15e51256290851d167903be65d92d1142e1c74077448f842e53d2139c71d04e511e68d5950522a511be56785751581114e1c3929b05cd0f560db81ab1cee4b721cbc76515b21d9a1b9cf332832268a0e8c67303a256d41f643698ab231fc4f6850286871b2c36a862686830d0469d866916e50d063338665169d0cc65bc8b730cc6366a192c21b28ee0c7e31a8d7a852717ac88d424b8c6a18020bac9910da63d8a018c35f0e9602b41258293063e3e3c5458af300622b3c7b3810906624e12018cf8f015a0c940ba8adb09860a4c1af8a8b060200c41258af31ade1b8c57b93df14e90c967c780ad05260d7c545831f04962bcc192820d18360cc6401880f06610c967c780ad06862bb41a0885f064a02b47c7817515b600c45728749095e52542a283d90c250d0e1a0885f02ea3e3c0568adb098600c4572866508de496c5604341902a3e3c1af80ad15160c7c1258af306630bac53a43259fd62b0218fc0ad06c23e3c54f42c386ce397417542939f1e0a4a082c18f29c2041428c42b58dbe1c32149c0ad14b90a1e0da818c849705d412580ad1f1e2b6a125c73f006202b412588a915c9092e39f80ad049622a452e424b8e7e0d841af80ad04961d247c7832f1d822a2c53a8367070e2bec8c7858929e20954a24424b91522a7a056c03106c202b41258293056a0a1c54b93d323b90af63788f8c850f092c0568293050e00c4536824b015a0a4c9c2880d118a477415ac24b05260c0439180ad02ea1d2c15a82bd050e0b0c53291011c8a0c7c2b58573156d0c7e722927b062b299c3328a6e858702b412582b5057a05d40188b3127fa0a4c1438a68857b0ad412580ad006205d41b08d23057a4ff45478a93049602b4149803102ea0d846918e4506021c8c93d83611532199432f8cc0857b00c40ba83611a460ad412580ad0e960af48808a8e857b4ff454942b580620d8454b824b015a0a4c018828714d90a5e36e8966852700c41af8a8302ea0d7c0188a15049602b414982970a3a29fa14bc35f26d629fa149c4cf02ea0d7c0188a15049602b43a58a810e420a4c2938a7b1c8a440453e8a850cca3c2c5304293852622ec402837306290a4e8ed8a6084d344fc647425d8a3a3e1a125c03102ea35341b086dd06be1d2c39b8a4b14922954391824b0a56149c28e89b1149a29447b381191d0a39148808a4f14ae199445288111c8a293c1ec84cf1cd6240c6ae8a5927722234523812905fa1bc41b3832684970d7c524836114961c14523832f0de20d9c8ed88b9118a203c41795e3072a093c8d34205835a265208ac0dd063902b608a80ad148d04560568361022a298a0f8c6ef0c721c2a08ac74b02123d9c0568a69006202b408a8a6c8393198455a411586be05d40e4873f03e20d944ca818d0a3a04543828361065e432419e9169052e0a4c100912922f2091c8a741f1815a05d4535851d022a0c0405681f118365374405863f0c72217c2a283d914e21d249f58a6e83e3043428e8571039207c41028255072a368c41642058a3a15c492c870e83e31c0405681090e0a00c41af83610e7e16143b389b3065e27e44c4813702d9072608480310e9607247b381f103e72b9c28e8ad083e304243a58f67022a05d41b481f30a3a1e6c0f88589158907c61b49489128a23944178255276d072608a83010e461b74018817504fa0724102892715ce0da4376867d1f3e3d1c8ba858d18ca21fc0ca88bb118a14e440d88a50a8220bc1a081f10c8a4edc15a80d31bdd08160ba8031022a0724056820514ed07261808921124a2b4c56e83690cfa3e7c7a3858b10fe) (q (ReplayFast.packedGroup 6 0x2dc06081e4928f0d8423d8410928b15d455e492b8cc2110ca1b463d8c7a24aa4a1d2070ee234d24a0c4dd0acd24f62bb874c8aaf1b7449184a30c72336c2ab8ca69273128c31c8ae8925318fc494852b1241172693c88c31106128c494892112921722340c6390d0124d631c8cda925f1df424d8699097621c41dd49298c72288a251c7050945249e4b1849d11b5249631c8d36924718fc35049218c72361245bc63f0c8622da48ec16d02e2011ca7d491b8cda1a7a46dc4d10af2236a48ac77d0d463594062490f816602dc2da490d86c239e236cc6e90db21cd428144c7898e4d42481c4a9120524263a49166920f00c4157490389760312269c63f17490fbe2c084010a0614041f788648803160426984d510ca100428444f9855213e415648fd802a4b7247dc621158923e65a688a491ef1bb42b5858916b123ce3a3873d0d3d23ae26888ea91e306ec062453f8b3e14fa3b8c3eb10c914fe3b8853e91d71ba43938de491d30fec74248e58e3a1c7c6ce48e389b2218208fc0f9023d141e2838aa4911b223455348d385fe41b2466c7df1eb11e0609f8780917f0834a76467d901e4d2232ccab10cb22aac53d8f551499196eae5920b06ca06fca96465984ba2aca2a3c65f2bc114d62c4946e84d309a44f58c0a84d309a41b3913f18590a4e149941288270ab40ff84f884bb51845588aab0cfa104c29a865b15560974032854714ca29345198d7115fe21fc33686588a8f239c55345358a6a196c555806514ca28cc5548a4d0ad635c229ac41315560974374866f12ae15a40328a650cb2354a209cab10a8e234c29a835f0826151c469853506be2cfc3318d128a6b19743b7825d0e4a13bc29a876f04ba197439284ef19d6198468945478ede09743928aab11a6197445f88cd0a8d22fe392876f0cca197445f8aa291bf0f6408491d291a72aac5e78a4c919b0d8c27748bf806213ba45bc6391a2122663808f0c9113222444c8ff09157133c43048a786023e3229fc53f0ec510fe21f8e8a911b15bc551487f955215cc551487d816a483a43dc39b05590e962d880c4872f1dcc1d283968323565c4ca819090f331c42054877836e146232dd3d904b917365e88ce489fb3c5c2e6425d84ba2a92125d3c104950f8626b8fdc84bb457412e83e10cb5004e00984fc90e7004c80348718026525a26ec01309b917ce00985f2876f004c1db453f802614fa2c5c0130b1517de00985f690d7004c747439780260e5a432c0131eb5074600981d088a7004c22941938026064a431c0131d111036009840c90c3004c4ce45cd8026173242fc0132629212e009884a907b004c509482d80263cf2415c01329911e3e009878e8457004c115482980263e4a21ec0130879209e00992cc903f004caea48158026573a409c0132ba1202e0098f288ff7004caf847f7802632723fac0131c911fb60098efa8fbf004c94d47d980264aca3e2c01313511ee60098bee87db004c1f647b780264fba3d0c01328151e6e00992f88f2f004c8e8476b80263cba3adc0131dd91d3e0098ee08e1b004c71c46b9802638fa354c01319a91a8e0099262818b004c06244a78026129a016c0130059135600984d48cff004c8ef465b956209746fd8aab0a0e196c33ec65f155d196e0328857117a476c53246598c623b0455646198cde3b0212ec25d0b7f004c7338db3070612f4794425d9f2209722a3c667166d14d6332865f19d9141e2b88aa88973138c3548d4688bf19d4a8844478d4651fa12ecaa504ba19b453d8ec1154e130c6fd8aab00ca29345568a650bb61fb440194768827199c51943e19d522ac21c4c27b07360b4c3b2433f80263bf212ed15d154637ec032825d1a0233c46838ce90cca15d442b88bd10ba341438686311a06552c67f851d0825097612e8dfb0ade111c332833f19f233ec22185dd1ed6099459c85070cde3b0467b433f9bf60cfc4128585098619942b7806507c2110c1c4854710e23b0444f866f272a2d0a1f0c8250b0a15bc0328d1d08be552c685433f9bf6130c3b7806507c212e468e8d190bba110c332856f1ed6431488a833f0c3247d225cc66500ca0e2443943e189860f84332856f00ca16fc22185dd0a6a4fd42cd85851112223c33b876310d6226437584b90cb20cfc35c45bf80ca3f8468b459b888616fa283c0652141111e2b7825d1bf6019467a8d150986344c3308443222a47e42c288251a221bbc2ef8de717e109766438c8d190632041f085750cca322c221844704ba43121e7c51d25810e262ee844309860f842ba84e30e1a4454a2687071bcd097633b8db3190907a61b083be835347148df85432199048e20294230a0d02f61e7855e803315dc3808018816333eca988d1480cb1c7c55740198026166c29f859b258d004e00c93970025018e17f81091f19008633684ee803324d425b81e92bd612dc01080bd003215a4494945d0162256c4a6894712a214748ed88bb1186216c441825d0212019403181a8816302c449c40b986f654b2058c4b7125202c448480b923b614742578982817312dc00c802103d21d1c45d88050cb6243c60d80b9041a086c37886ef12d252b44b640b991762014807892900ca018c9c2810902d606fc48e40b1803212dc22e8582804323a425b80bd027a51740104019803212dc7cc4025848e370a00cc4b70032) (ReplayFast.packedGroup 6 0x19bc17a95df096e12bc122877d122a2d6432685830d821b3c3a644d3940e1c040628e6d0b66144a119c01304661a049ec88af1242134c00986811c8a2d3411989831f222d5449484cf0dd21c94380920d1e2e1c1c3828225065e298450f8133249603140388f76943f248c36e89350e5e1e6450f83672bc6093c2ab49839242004c3408e4513052e66099818a93071c141978f2112462d3498b898296ab1c8438f94c50c6235f2340c0130d0208cc49084bb16a9060e26f85af0306159a5aac66b0ede281c97d869f0faa373c28b4a078ede265440587e89243004c11986b7897613f2099c38302651a0600984b709a6281c5a6892116aa1a0435b898296ab18fc5aa4b3d8cc634fa1f6c3ed28e1287e31f8639194d26364cc84368467004c25b823309a6004c4578938926b18fc49a48af8b860fe48f085e9115e360a4a1c943099e474c2c584371c52055ca54956693072d3450f49718e3e555428e8d92846725c4269801309121a0425793f1131a18e44c1871d041a08ca4c6c98d026a2622119c9b5167a08ca5c9c1871ac108ce1198bcc936b314428e8c3c92e3134c4b889b49723061ca7b497189a6281c9f88971266d267e533866114e5260e4cf851d13051a0631f87050d012dfe26b85ab1f86159a4b8c63912e1248631f892096f32d442b98b6e96ef1c0c2678d811ecd189662b851d18850a3e34c828f0c491936381864c96e32a4c2ba8a909147228c5344b598e0616ac09b93f295932b242ba8aba968f2d1c58e865f163d2d1e331866718b51d4631f8750967f1f446b94b3daa7e203436e947b12f21cba1dec8f3077a064c1df4b3994ce15cc5364ad98e3a1c7c63444d380264d9c26948e594d215d453344d389a6004c31f84af096e1a82269c4d311ca198c3338aea89a7134c472c63f1479134e38288e5065e089436e8a610c7e2b6452d84d30e3e0b94887836506d6305c5f54ad99eae08544068e9f0e5d239653086dd0c7e239442b92651eae295a472c7230e3e2394654837b182d1ade378863f0d6d298631f8a6e943f18fc0478b6b1709281e257801291cb18fc47249fb9852198c58b48cd8cd219845bb45878b2e383a25cc13529510a4e2ef84c310dd09161b88a128027190c009824482832054ac3411587b212e2066c6611755004e50f8643019a28242f28e030ce656d450395c309aa00b4009887f111a26b4149818314c2049c7294013943e282406686732b86045487f8012822b179450388cc8027190c50f8a090bca2fa410680cd1c062b6450f8a090e0a2ce4197864304d20e1c78a80cd0bca281cada86732b8600b45f4820d09aa182c70186e90e0602b47ac80130202045485785870f12050433b89fb141653b44ed4b39819a287c50486732b6a17945f495c3140e135459e8b39119b1ca44664b3d8dd21c142be89ad246a0ccc3c482309673033450f8a090bca380c3398b3917d12cee06b82ac96730d843be82f51dd22cdeaa491b695b301946148b7f183a2fdc33093a8957b236c9034aa79196478c8bf836b0b7a36f2552c67509dd2a5e9b99348952b10948004a8f8b42383a2c3c7031d624abca158587016a2f9a455c6e9115529fe8cc84291ff929e64328f6694c3061c1494a2583024352511ceeb0315260656a856f15751ade6a3871f15d516662938ade852715f426889630aca166414946af8dce19c473144b98d5e12e2066ca0921fe4f2c10680cd0d6e190c65c8cfd183e2eb451182ff13022cea35bca09143e03349e5820d21fe1adc5128705142e30e465d92d105fe2ceca9f8981849e200c40792528d6f282450f93cb041a25ec1ec90ff144a190c28395770dda3d1c4c088bb0d6e20141898a4c944b56d49e5897b00ae19ac3bd84b1144a2982357c6af09e9298e2b88ae6943f28249e5897b00ae088c0fc8a1e90c3135c4304a1f941225be38193e0819b28249e5820d21fe19ac37386dd0efa190c4b780cd19fa307c67c8b39143e288e60f953f1759287e3318065100620349a3872f047615a4a018c8092df1df450493cb12f6015c3358a62819b28249e5897b00ae1794066864314124f2c2f292a112de287c28e84b11551287e50493cb12f6015c11181f90c86019410683d90bca1b747588a1f0cee141c511947b14b62c0c33184b894c756d41b082f52bbe28943458fed055a1d4c4a38a619e3e1022066c66b0dce4ab41ae8eeb279e522c95088c9098225bc1bc80cc944729cc4518a22944b4abc6b29304944728b43318a61145a099427186b31e21287e95084b112dd28561af866f1427259c1544a0d8ef61a7a504c63f0c862aaa06cc0d9108908fe591823e93f3542c52849ed8c7257fa4f5c3ff1f4d277e2d48ec6936f13742af42cb9b161614b05423f847e0b2c15449b58c722bd24d6c8651ca50f2eada83cb0c2526ae25e84ab1cd9131e2638072935306ec2da499f8c72363a4cec23f19e634ba4c6c66b0c2656bc1f644898c7212224b0c3f912c1262633594a90c19260e31c8d6693033d3427a4979969214745a34977946619a45514971947e19a455e496f8cd651c471e860c92db504c0be4969a8fa4a0a4b3cbe705592586ae1860b0da617a42c549518daa25424aec7892b92184a4a3c77d128d256e1f8947092a3522c306411582de04540b6494da386577c0c98418929712d425280c49293)))) (q (q (ReplayFast.packedGroup 6 0x3346a943c78de2004c38588bb0427201444594a127660f6408493f5099903c63fc852b0a4a2b1c3fc852b0de21c7c009870b117620140788b590ad216046a98661157103c6295871f16a615a42c08d311aa500fe01f870b1176226c38f86dd0bba3c1c58682130cf603c41e38df11bf1276e378870b1176222c5aa89e10a4e133c4ed850107f20f644f1d3f513c52d56378870b117620145aa4b598a5614b48808bb116ab38dc9de4b538a561bc438588bb100a222c2678f670a0204241ec93bd27ea2f6a580c26f104d2ade10d953e94c3197c5374a25948e29bc2ee865f043639a23cac5e51eb1091e378953f0f2a091c9a44a1fa44605f250cc6771b66297a3fcc705066a194e00991a68a7b090cafb82d70fd113369de8a56802f1bc438488bb111652bc9fa889b0cbe22e4407881b100a1c7c95a954d099a005a29dc21b042e2c02273d425064d111e2238aea899b197c8ed88b90e3e1bc417f84e72569010e3b78daa802f010c78385dd0e3e1bc417f93bd042621bc70883c701e2005c3c587f9099a14ec29e86531dee364416093ba874b16cc1d244e989d22e6a4f6c6630cc22c624d3d0972032052c87e495b8cc228d245bcc9916550abe1578ab68f5703243d5453f8e0214fa30bc8b70c2d202606488088d071a9434147b98f7218062f3895a8b2701fc2c9458d8dba16321a6c34d0c01260e37195e692cf1c7c78846ad8dbe1ab2415c72910551f362b887cc896702fc2594945834257d2395c3611ddd1a3638f868c8d071cac341408585be0212206c01d0819250e0cd89a68f7b053c3de49398e464ea249ac49523c9224632f8890925315d476b49279532270c0e38ade924b1dec6d54495a70612542938b52888f004c55f84471599248e33787109243236c22a80c1024e249a48ac703099e397a3c6c5210a5a2862273c6dd0bba2c34273878c90c31c9c43048e98ad62b52457cc3b0ae2313a3b8c383070203123a8c703099e36048e946818afa2dda31fc3810d21172639d873f05510a7e0dd932a813b0a7c04e45578aea26ea288c1090289134e5c1851d17010e76565857115c10abe2b58ab8851f2514565423394a215d4527417f959a15d455f40bb8faa145a056d5b50bca4fa44b74013851e08cc0098705095e12ec25480ad05ea577c4a6848906660dc440a89210a2102b600984a9097605fc11980ad0a2202fc05d41398d721d8a05dc4a90976133c26940ad8e0a0cbc00984a9095e12dc147817f046619bc05682af073a0b7c3b5855703a2258419181e3017604e411c45578c7e155a1cec2af0e0a0cbc056828f1f520e72157c0ad002612a40bf8233055e0914457830b03a208a41fd805323a50abe119835f002612bc25d828f095205fc3378a1306e209bc4799101015a004c0bf88e9045102b600984a9095e12dc147817f046602b416f876b09aa18fc15785578ea2155a157c013096e12bc0bf84d512460aba26ac3f91b050abe1478901002612ec25784b702fe08cc33782af12521722157c4cf06be39ac04d82af04de250c3b884d4815b08cc056828f002612a425d84af02fe08cc3378a1305620dc47f6884511e6142226ac4d50a0a0fac3ef8a2500590d0e36b86cb28560d0a147c915002612ec257817f046619bca6b828f06c20bd4aef8681003a026c486428f851e24541198619070e05fc337801329ae1d44382832f095e12ec8bb8925126a1d2c49c822903f2093c8a3493987f6014c284493597ce19bc5098c13040201246674925922a08cc30c838702fe19bc00994d70ea21c14197917704aa4492490c1d52a5924561198013051e0d7c25d84af0cde284c136867f120518fe31f89250cc218e46cb439d870e0e72457c30d04890a3e381828e8d030e6c27c467f8d0219fa383c6f10dde31620bfc013097605fc25480128d0b34c46c345ed830a128c2b186d712b1128e0c2856489130d8433789670f6509163b5829106b106061af80290036209c3ec826d030203120c1c17d0ac505fe119866f002602b40bf8ec1096e13f450383650a2209142448183126a128c4f694b50c7231620c1c1d103ce12bc01484550306160a288c76f0cde1dac405869e848b05fc119866f1d82004c0568939096e1c040e881e7095e136c09a95e90b0505fe11980ad0cde004c38285ed03a256d400d8707048212dc122812106664bdc0bf8511020f0c3426d81390302041a0bfc705066625340f1866f015a074400d870725ee56d412080bb02fe04e4288c76b199d02ee1c381e3017627b48734245802608cc2f681d1026a02b412287050d0a0c3428881e505ce03e40e74511861a04d426d89590a211a1600982330cde02b42f681d100361c1c1228705065e56d412083870d0a1dac1cec39d228e093c8bb439d8c720e72342c013046602b412285ed0cde074400d8387017e0824014935b095e026c22a88af05590e76342839c915f1b9c5bf85830d351c1eada896f2302080462492948bdb08cc38389390e0a0ccc4a680ad0bda22bc33fc67f04d71b0c135467f8e0625641ac826f0cfe14640db959906a922be382833302421d441c390870c7e503a383c233015a004c3828245065e24e42f6864d026e136c33f8517003a06bc09291fa8bdb19bc3b580c50d1617b2340c64d0dae1a022f6c8590c5217b410084f88d0304dc4ac8516848b) (q (ReplayFast.packedGroup 6 0x3c5c099924b0ed64034062403f882a04f401f82198de21c2c462882f1172203c8f188bb100a247c5288ad1277a0dacaa9836d24e2537cac2403f8062105409e90ff03ce15ec378870b1172203c48f8a5115962b1417f825f1736083c10c82350996132200bc1310426033401f84b10de2004c38f813d0aae005c3e88d0c807f084c258803f0026033410981310cda00c4378870b118a20bc45d881b0e3e04f42ab80171a1a197c54284cd1bfd00fe10984b10026033410981310de21c2c45c880f1176201401f865f0aea295c4d88aee8aeb00c433687011e2e04cc925876b018a025415884cd841a097c52b403f827a155c266801793f2165401f80168aaf1bc438588bb100a133c2c0850313a225520d3cdeb294104c610980130262155c20a84af09621c1461c8bc50e3e28c433192c08263084c25887050aae084c20a871f0de2004c5e281310aea2a843858d0d117622e4402885b10da478c0d386490bee18548c0897b0aee30e41ec95a68c9319e4323857717464fb45d041a7998a331c0d387868aeb105438286f1002643fc2ba85f70e1212bc61c45f79182225c2fb80e9174d17de46088971176201407485768aeb1dbc3808bc50cee1fa43b183650b0a15d438f86f10e16343445d864710da17dc73e8ba08bef22e440788bb100a15dc11a93488aeb1bc45cf8ccb0e1608d433e88b88263155c01882130af6079c00986f1082a2f1438f870b1a1a22ec45c88051036478c55081310aea054c3ac45758c9219e42208577171d04c62bd84d7026215d4a4741318cee19e42bb8ba70e0625ec2f28131080617da2bbd53f041a4f2c54d41a7973e33440d388d88aeb16147ee4557842612c42ab8013178a1c7c3788d0d0cbe2a622abc0130426160426785570a05084e2ba80cd12f21c7c37880130dba1dec2bb89af0e1622e445e91e3042623e42df895b1daa08cc47d8bc104bd256e009871f12b6354a47cc6f100261c2c45c91e3117620149ec93b31c1e04242c293bd22fe2c3c5ec8d5284271bc4009870b11761c7c36e88f90426258a2abc1090aad23ee47d8d2b2a7634924e3c5df0cf23dc22bac9c70ce61bc44d780130e16231441788b923c625e43bd857701e6276c2ba85bf158649c49c3955293b71bc438588b9101e22ec40288bd0dba16fc47d8d2b13622eea47dc66111f503ce07994a0938f26bc00989790e3e03344e389e112c704f40098ac9046600fc4b145bf8ef616fa4e3c66f0de2004c38588bb12f252844ed80f39e8a03ca2dfce670b3e16fc4e98dda8aef15dc752859702fa3dfa2fdc1f10bbe19e42fd88c0935f26bc0098b710e3e1bc44e38d0c935f25e49d981090026155a079c57d0dd200c43bd8711124a2a3c079807292f31c7c009865313c626bc4bc93f11aa526be37880130e1622ec40284cf135e149c5a485531aa526be26786f100261c2c45d88050dba154c47c8d53135e25dc12f820d09a9278e329871f0026278c9f88d530cc22ad428e8ab893c71bc4009870b1176201438f84cf0aa6354c33089e3157113262648b6c93c71c7c00986f10e1622ec4028653099e154c6a98661019a149c4f18aa323c204640e849e38e3e004c378870b11762014267855313c354cc6a9495b8cc6256a2a9c5690aa610ea329c705065e194a4edc8050de2481c69a89d182120f649de8b0d14ad15d638f8574938f198454849c58ae634324e1c20d1bfd192e37886dd2216192c67149c18cc22c924dcc74b0e9257722bac6610aea354a4d9c57315a526c61b5824684871bc454b914f06ca003c121887d2add26be0098b0f1aa52646527856f14a5258e4b184b12a65258e00980170de21c7c95a888d89622b22185c35f06162192418c9e5080310044c847f986be0c2a2abc6f10e1622ec40293bd14950c2e185826f247a0d6409640f189a255ec4b140cd819a03c44e3452ba7662d5c52d40f1819a1fe42928acd0ff214ac29680cd15c62abca5083d90afa39143409101157e2bc46ae8aea819b03344d980cd0ff2149453487f90a5614b4066801301e2155c2be910114c9155e20a871f18462ce461883f90cc21d4468686ef18a103c63fc852b019a004c07894a107b24f643408901161a29ba078c71f189e03c432f8569056a34341ec86ef0ea23142272cb0d1ba21bb45c641c99c460ad462f40f1989e197c5bb8e852a9e3142066c71f0ff2004c38286f10392033407889af0cc634344de8557096220c2266c6f1078f1c7c68640cd83921bc438f87f900261b7406684e50e1622f426784150a7e354c2b484cd220214046f583c68a7f198c33089d089cb03340e486f100261c2c45d888b100a133c272949b1d5a04241ec93bd13c513963788013169a1c2c45e86dd13862c341ec8d35099b26fc31089ba878f270429389b883931fe400980f103920f1c4d886f10e1622ec40282ff04be4ef4106803f281e19cc4de94ad09ca2e6c4e2403f8de21c2c45d8805277a097c45c880f05fe384401f43c793621bc400982ff07663e320e4c0f10e0a1fe400988310e3e276c2b485811aa619844dd40f18e3e1fe4009852501e203341e384cd0ad215fc0e48d52899b149452885250de21c2c45c880f05fe3e340a195850a7e2b421e3c5251525033607887f90a5a1bc438f80130afa1c2c45d8805078e52849d99101082a37ac084888d277a) (ReplayFast.packedGroup 6 0x1d1c308455388ae50d4740452b9e8a01cc97992ab17cd144633585e90c2100ee01d91a689df16042434149a29e052485242479fee091a273c4e70c3a187c8cf44e7a296186c8aa44e589ca51947e4824d223d13968a1862d2211138e4f989f1139a27d43318f0488eb11d462044d3a20641441419138899b0df442544cb88ea549a264c29124e913167e38fcd0ca23ef224ac5bb295d111e0fb87ee807752647ff40019f62000401d436d8ce213ba183c0e100f5091e12391948577030c9a14297a33e455430f91aa852730fc11a8d62848f3ff4211919884871b84443888f07be17f435984e2839315cc2b78ad2821f29f42b78a808217134407883cd0ac903ce3328e22815b149c63e925723b9005e056801714e503362cb94cc815b02b4066801701e612c447240f3815a12c40098017015a267c08740cd802e042c056871f002610549d994a1021237ac0e480cd0cba03cc4f640cd852e388c06641c994ce15bc535410b802e29bc05684b10026005c056810b11ca4f649d994a102120f64272410b8026005c056810b096202b2085c10b021f388c2df8a76819b4f645c640ad821e02b400b80cd0392228a066c243021e02b400b88a30026005c06683ff048e0834536856b148e29ac2888f00848f3e6c7b18119023620b2121c10f0e5a02b400b8013144a07244578bcf09a5072653685270ad629ac9248a64821f005c536810f002e194c28e8a68821f02b420a80ad002e004c08781c9189e0ad41ec89548393149c0e4865f1c8a30920e4c1c91c8a0972087c0170e3e004c53092c0815b005c59c810f0e3e005c05682470486198400b80131a1a388c377862521fe26d2056c013002e043c38f80ad13da4b0415d810905250aee14b8a46815b004c0668017021e091c0568293852630c429391e118390a4e90391e123a60f64536871f0dba198445a88550a4e11ac61040ad8e3e042408c80ad0cc230c429381d1183902b668682970dde02b45c342478026005c38f899f2581043e00b8b39021d090e617851d186107d63018c3a821f005c085871f0026043c9608a6f19ca134a087c10f002e1c7c0858013148e1b7442b88bd0e161aac932808f0625043e00b810b0026043c0e4ce230e3e2e340e484cf052e0f640848504821f1b7438f8857117a1c2c377871f0c3231646728b868217197c3308c32807f2b342b88ae2802f005c01f8a5b0de2004c38588bb100a3d5c52040f595fe290201fc10f002e004c52d82430dce03d401f857f02162494544410b8de21c2c45c880f117620141b38246807f1bc400b801301ea1c2c45c880f1176206c52d825f041a0bfc7c680cd021e090c4188675159a2b8c28e810b15121c8c1b38d912a0e00fc273410b802e03340878a5b048620c45668ae30a3a15c417f80130de203d47c6810b126e1c2c462882f1186220c45c880f23c6097c106813d06da2be493895532b0a540c15d95f903e9090e00b8aeb0de2004c38588bb100a2adc52d421989ae1c04af442138e46354a087c01701ea043c10982190de2004c38588bb100a296c12f820d05fe22e440793cb15e2091cab083651cce2be210cc6f100261c2c45d880514b62afc9de888b117a05fc009844715d62b3427886650d59084e08786f100261c2c45d8805002e14aa0e1c0450561043e00b8013021e1c145718acd0a3a3362087c01701ea043c0098a5b04be0834378870b117620149de81090ce6070c8e983d9118221243828ae3155e149c9e58433065e092412141c387f204c630886d30a09043e00b810f0262005c0098a5b0de21c2c45d8805156e34e2098c66515d5043e37880130e1622ec4028a5b277a0424087844715c61474566410f8de2004c38588bb100a222c45e84cf240e474c2a983d91aa61ab4a6240f5802e2a7201fc51d0986174443783d90bb2184200bc1310026084c066813d002e1054087803f0962070c51b8a3b0de21c2c45c880f11761c7c28e87cd01ea28ba0e1c6f10e1622ec40d871f0cc6460c6a88d5281eb206c1b38d912a0e065407a403f819a084c0988013002e043c01f8293027a070c018866d09621bc438588c5105e22ec40d8a5504322a0a0e1c6f10e3e1f3428e870b1172203c45d880502a63c9c0e180f5048e292207ac81b0de20c1c6c8864b064e03d42618df4852700c433686f10e3e1abc87f81e70ad215ec68686f10e1622e44078293150657f4af142938de21c2c462882f1176206c28e82931bfe192c10684c304be294a149ca49150e2a0417f931c8433270c12f410f802e084c09880cd098a08642588013095e0a4c24a8663021e28aa24ac4150e3e354c08789f885271054378871f21fe132c6868663092a132438f8a3f14560a4c51c44c98af6132210cc41509621bc4009813d0432004c38f84cb1a1a198c51b44cb8ad22cc4264c9df0b5205f2262c0cd0426005c39486e70de204c4009870b1172478c0188755007e1314264810f17c649c433c8bdd0e0625ec9e585e507e2100c10f882a898b004c06682130262005c01f86f10e1622e48f184c9021e297c1b5917f2b961614529820f82fa135c499410f8de21c2c45d880504be4ef4085810f041e1bc438588b9101e22ec40289b0841f08349e586f10e160bfc45c880f027a24fc57a8b9b098a083c11a8b6c89931c04099924b12950db6018866d0e02))) (q (ReplayFast.packedGroup 6 0x90427240ad80264f2c0318059271a1c2445d880512c5016600b8059015a14840748eb514ca043e25d8ee31b0503a6056851d0a42018c02c88e5002e004c38280e91c46043c25d84b709fa07ca087ca17026230b2074c9fb096e2d22056d3cb2b5e090400b80ad05ea3ad406a84e4815b02b4031805911ca4f2c00980e907b2360a074c0e911761c243778a7081d3201442d84f5253e28b2056ca4700b34f2cad78241002e016407480ad161d02e605c872a81d30164009806301d2043c11989ca821f147452a40e980b24f2c52c82350de2005c0098a5b021e1c24460889701d2188c50c410f94b64f2c0098521096e2ed411a813117724e3c44a862280b34f2cad78241002e016400986f10e1622ec4028f57136602b617a8eb501aa246202cc17f0de24f2cad78241002e004c08781150e1222ec402885b015a0e44009805905ea3ad4022891880b3275c5198a3b00b228d2056c77d1e1e12ec6c184a90d8e0f6477185451d6a02b440a87650ece16bc4054115802e148428e86b71551043e031817f27e2043c08a405993ae016208ac0130de21c2445d885b022a360a087d3f10c5a043a0bfc2ff0de24f2c0318013060a05fc14784e91f190c169e58063002e004c18284b7266e04c43788709117622e4407885b15662bd456183db046a275c27d9349148a0c9e0ee83652a590c169e580170026148425b8aad155e04c42fd83048263399c78b84bd1029043e0098d5281bb16a4693405987b60162056cf571471018e26a806280d7037c1584063821e19cc00b836101ba004c38286dd0d4a4f2c75a87b30efa0bd447380450402343c199850900d60eec1b28063015a149c60e8c27185218840f840ad8dba30c44e68c530c421c2a031c6f105fe1c2c45c880f064e04a4031816a80d73a9c463813080b315cc38788c31106230442488bb10a202b42e0843308e2066c035806d00b11a9652380dd002e043c00986f10e1622ec44d8509136a4f2c3d988e7136209844d78a5b0cc2110c86c4509802e142408746218cc2267a284ceb50f660bd4022820109c9043e06e810f002e004c373866b27961884293850912ee1a92284c9b50a1226c433489d08c434f2c00b866b021e037400986e7139a1c2c45d88bd0c422d2435246218dba26d428486690c41043e0878a2d021e270c4e08a3500261bc438488c3110615cc2e085850026273c6a949c3821e26ce4e18a34821f004c4d989d701ba043c33486631869275e37889b9aa5e3d5a4d9c01301ba10ec58789ca8d4b26e435886a50dde1bc459c89b28d631c2c45d88051eae47b459c86b11a192746377843b0dba07c468688bb117a01942938620939f1c7c3918b2b095a2d924e6c6ef0de23142087c70f251e043a4e5c6dd0e1e22ec452871f14b5188621d8bbd26ee18845ca8bd50af24ab24e1c6611481270606e8a3a937b4d5c7ab49b99476149c032887f1aa62c5a284cb030a4e2c22087c2151eae2ce45b540dd89aa15f400b877f01ba0d843398e130d9a183206ec0dd021e4f2c284410f8afa037c03d912f021e01da284c0dd0a124ecc08d8119114f20b478745098e0a003c1998f7681bb4f2c06e410f8236142206ec66b0dce15f400b92ad01ba382c24c95a3157a004c9d9810927b224044dc88a7116e043c7118a8c93732c3c4c88e2314bd037600b877f00261c1419980dd225645ec1298ffe81bb572403d93f901ba26e41df49b5977a149c5d549b39aa631442938c2693632ed42938bdc935f2f542938bae933f22f431088bb0e3e26cc45244fb9396297c27d8ad092f31d2c15849718e02557ca8a496394a228dc7ab8a6892b7085412f493fa25e03740b646538ef6194a3c6c78d19fa1494505493d8efe194a49bc6650cce2c62499cc950cd22ca245bc8b71932270248fc98f163123ee6dc881091f3326c2218ca291d3313419182ac91c7286c2218a0e91b3035474a816a918b1c9493b48b59a7635e42218d9a91132224a57435986b2062a457ccc319c2110c669481183fe3a4a04ec04f01390bae452881105d51f363e692c0911f54dca4f43898e4a081c1c446918ee60df434847cd8f9a3432437c66f016a0bbc1698a1309020ab2253cadb0ade2b02176c2ed094d212e07384be87db20b41f6418981820622418c8e915bd208626b95148163158405847fd8dbe372a3f8c2d7140d1fbe02587f68fd30d9c596422da3e608b43b247598fe21d62353c6a70c911f465318ad08f9b1bbc37889b4838f2a7c0e38ae48ec754dc6a047599a7a19a45ba4755997a347c7798c2a8e33347467784431a0d1b86acc82e7036e0d520d9c353071a0d4c0d9923c8d9333841b58c668d6719a455d4147a34e43c40a390b28d5f3ed432590e88d5b030ca8b43d78d921b1c1eb41f59aa607d2355cd091f7e3f1233ec9ef055115862b08d5f07b60f7c69d456187ba0f7c69444cb8ac2132c2b346538e4e24f2325c42321d5192636f95208c5b1c744b8456d937a15b44df462587d610da30ac7231959180e480870a877b1df41de45fda2fa145a2fbc66319ad17660ca81970ffa4af441045d19cbe00a4af745bfa52600a422c45bb8b42167435145978a864052223c69f096a129416d87d51ea603120fbd57d03ee1c6422345778fea56322bad11d11c600b208bc0eb022e37a2291c9cf16b6148c4eb45578a02) (q (ReplayFast.packedGroup 6 0x26604c801b009e1ee22d7ceeb2749162e3358960880310042f489ea8b0f0efc1564317862e1812284c50914750efe39d8749077d102e719840b0a0915c62ed87fc8ad71c743244547840e19f2292cf5f09dd147678289e88a1315c451b44fb927e05ba27ac0071e71139605f80c10d2511c643583cf805652fa06bc22501ad0246048801681eb14842938ac681e700c45524091802603d404883cf0dd216040798675246e54f404880f30cea0f3c2c086e9246e03d427a84710bba1c7c58683d90e1622ec40280910b021b7c86d867b05fe29da238c09101e619d41e785810dd248dc27240f3879e02446a5847115fe03cc3788a2c81e713d42388aff079e28bc2ee865f01e61c2a238c4f5148e1f6c51543cf89ea13ec7cb847109ea197c38f88a314da0f3c53444fb88e213d432f871f13f2354c52344f594b629cc10d825e89cb297c07ad38f09ca03d41b080910cea230417a85470cee577a274c419275654b2272ca7314b64e3c45d8805156d03d69c788bb111617c447a94af01ea296a244ca6d0ad629aa238c4b1012110fe47a825e887700a40c5409180260242219c6f111a60ca2048c43301220ca4106825f14cd10ce0488a4e87b70e4400b409180260244194820d13b902460098a470de20ca41068a5b0bba02421e5c71d0c290af615e8c4e878f00c41b1432981ae005a193c7230c910abe2f8876283930724157410b8af2042a078c57901e10c5638e8aa6860300c433f42938e3e24aa119c0b31429085e33983ca84270bd424441f58af210fc90340d78026035a098c1f52581043637492a481af035c0868eb501b613f2086c10d0262084c5e741318262035c21d8059021a0c041098233042e0ca2119cafd0de234341948723042e1a52109c29309ca24da086c13101ae0c0402c86a1042604343788c33163a023c60086691271043602c86a1042604343508d0d0d6208ca086c6a1021a084e5858bbf170a2e5c334821286031c141bd835d0ee61c0478b84fd02660edc351833303b60eea098c13101ad08ce3918b28821b24cc3858301117620148f68a3c81af004c06b40f3961a22ec45c83d91305035e06b810d01e613ec561410d878e035e08683270e0a1ecc75a82330666470c20c923301ae1eda119c0f3062a2f3c18a8233271e22ec402866501e63d5455b8bf8862b08cc086938f1176206c02c86a11c46016419387b304c22a14220831484670c9c086938f11762014376871d01e610cc37495bd0ad211c419380f3021a1ecc75a80d508661ba4ade856911ce09b49c788c3110622e48f186ed0e3a343417a8e290f66080402c8685046634e46968c330f0e1624ae5864706ca3feca96920322bd08ce3308c5b1aee1624ae583db06ca344c119952c88674e3c45d88050dda1c749f8843308e3343432f8665156e30d2219d3f10dda1c7402c8d0d2a662baa086c0f3064e1ecc75a847109d213d428484330dda26ec28e8525021a086c50e451d9eaa3242284c4f501e613ee3328bce89eb0c9c07987b31d6a11c427480590866503ca0b8a8489d31c14136833323860764255875a88e33ad406a87b303ba54b416988d5135605aa079c0f314bd10ce1b0866f05ea1ecc75a87112732035423840f380260c9c07984328467075448140f3846610ec079423386c219bc17a87b31d6a03541198711276211c659388b0846708cc079c0f3149d10ce02c8a5686531a0c3538d0c864f004c02c832708660ca43ac848f08e21a0c5bc85ff16250ca602c8327065210cc9c788bb0fca1c7421d88d6865301641938433271e22ec40282930e3a0ca42e68b04865301641938433271e22ec40282930dda1c744e283291aea2c22219c4e9271e22ec40284f508662d2a27ad38f11762014376871d09ea19a44e2832917b654fc62744f596d215cc58e871d169a354a275d3c128e90c9e19384eb148a11c62388cdd14bd11c645d847089d70c9c02c84e997d6317c4ad8b7489cb1bc49ab44718e162bfc96d4327864e01649c788bb100a139451e829308e2388a272d38f11761c74272847111ad139656486b31c4511c65e8823288672efc7ab8c3287b7149c2e043c780b22bba193c327271e22ec40282930efe388c5e7858713210c9e02c938f1176201453784eb14ad0c1607091b68527199c49b8665156e2c12147ceb91dca09246f142199c462bba0f9c7f7136d05fe267858a822b2af49038d35079a2482087cb490a4e25da074cea72a5902e610a9562815b19843e6406389360dc202cc06300b229a49e580632b5e090433580170dce045475a80d5015a15a49f8828f246a08d442040ad81d2005c08a8eb5021e035417a8361015a01649e580632b5e090433580130dce1c1468783330172388c0bf8d2a817348dc05c81dd02ba08642c1417fa79619ac3738d671ad632ec11a86531a9e38a4221864481d3004c9e5806300b24e3438588b9101e230444b8017022a3ad408780d505ea02b407495af04821c14687833302fe19846738d250a4e271c69081311a5505fe1498d55064e4d2208ac0ad01d24f2c0318059271a004c4de8a3681d301649e580630cd6005c3738705179a2eec07483611d6a043c5d692d10ca62f1c52d81310cc2110c5af8bd281d3018c02c8bbb04664f2c9c68013160e19a41e38a5a815b56bc00b80ad1d6a03549e5801705ea) (ReplayFast.packedGroup 6 0x4fc0a64125a296453c94e8fd3084e4a747e98fed20a2015409f8f2b0f3a1e8c985886703c2138409280f701f2142485241e1a29e00142db813f0a5d052694e8fd2825b44e4404913c823f430c00285b7027e10b479587a30fc63a343e590d680473cac0648e60800b008c0f08005095e080ca9340fd892650ba002d14f000a03f4828400588be001418d81491fa645248a6813f0f5503f602681e1281200168a78005008e014c7bb4005a14a453407e813f004610748a589a3108648b46ea90c3029245240f0811f02c2435c0cb934b000a04b40cec45d08c20354828412d804610744d1884310ce20fc41a814922920f1409f837307ca14dc048812d0a6606d419240fda14a008c20e81e1027e03f43ce930b1baa067207ecfd3027e3cac07e41498046107409f84351fa6452c4cc914d1fda052482841cb8942031207ed051199e4b4c7bb40d181222ac2011d14f0046078438b86ab25a2086c27a91028047078438b914f25a204240f08717229e3b340e58023126a117c6ec92b722060a2482840238cba03f48a4914f05463f4c21681e10e2e14a409f827d01a230e418c861109720e6401190508633453c0f087170a520424765820d0632200c4078f390ab203ec25c9515142e37f465d40d181fa45248a782a31fa610b401b81e10e2e14a409f82f5238644f40aa80d1214a52a403785390f3a38c486141cb807e4f5450b40fd81fa0784276419da84e430a07ed14b03c204fc76580fd01ee03e492890a5218611740ce8dd50f8e1f2491687a90fc2453ca54851712e214542c286fd142e32ec96885951fa648c486b847f20a23d0c06594f1039516563d1813f084e3cac23f90508a7303e429c42a388be169a0f0c45f03c20a8c8a48595229a0f14338917d22a2452c270813f229e107c188951921ad19c61518595229a10748a483c509c23a147069051007a11841f1883325da268c8a5459583c20a8c69a8e288547266415184351fa607848a5914f00aa453409f814d22d64142151c1e108be452c8a78055027e51f472a885f229a45ac828814d00ee3f4a0f0d14b12aa453c09f847f08e641448a682a303c2055c17142a388e645341ff83f50546435c8a7845d09c242940a783c9027e097418889a306e645444218537093216d491681b50a13375486142a3a29e04fc4aa847f07ea11cc828914d246207860a68fd2829f10948a9414d884e05261e4848b28da3caa09fc45f027a04fc86b814d1fa605240d581e1029a3f4c0a4914f029e420409e80f70545141e34c913c829b04fc86b814d0b9e45448a7813d05c645248a9914b199220fc41a8dad1bbe4204aeb9102829b04fc86b814d1b5a42020a6d14f027e435c0a19217214904fe09e845f0a0e3f4c0a690a5027e36a4840414d8a0e3f4c22f914f029a0c6c840450782a2453a22fc0e701c244f479d8fd2873b10c48a943258b7a4542161c3512271096e2fa8782847738b4715874c81730854886403f93f202e42ca93f1095e141c45186411f2e00fa05cc2c327e219c43738569017230543bc94031aa22cc439389f908be142412d87d1114600fc11d881d24ca3d5a05cc2c30ad22cc4393877d08220d8428493f10ce227e437392ad1aa2096c3e8801301710b0e161801718290b0e12d87d111462f141b589f905fe0c94427850906be354416182df121219dc45f8216864b4fc42b48b310e4e538a161d3f10ce2228c70e82c3041a52b41ce425b8ede15a45988727064a165420890ff073a27e49f884af0a0e228c11a863b0dea0d7c1ae850904b62f1237ac5691ee62cc2192c9f927e219b40488c151d820e7459887270ad2538c39686f50a120d7c1928d508deb228c17f93f10cda3b041ce803f0c6a3b4a165c5690e5a0b2c3ab46f38d9a52cc339860b07ee11fc39b86f300ee44ec05a875305591bce23984c68bb317644114367802e33846338367196518bead8874c8a6b0decaef849b2b0d119613682ac88c71bd41b7853485c3503c04881a485571bdc3798c6a84c72f0c10a8b4e84231eb42318465091a020c06582ab15ae072c108826305c247aa045d4ff01150cf624c88f084d31bbc31790f8847b150c4a240a9847a02a410d8b10849f004c467423d81522dca117c01f29f608bc263801f005200ac3fb8973122610843f5422f803e53ec118801f29f61ca40158731108208f4117873a847b007ca7d802b0e921cc442086cd0d8a1c94394824f25fe08f43f9884d12e609a419e862b0c3e0bd440c82651681093e3a4801f29f6093c45847318e621ccc62495c7260908be1178f1e8e93007ca7d87ea8e772fdc11a8c8885cb09ac2ba425b9eae0b9412d472b8cc65042388c6b108311ace172828b842a0a2c3da95728d630ccc19781db2a591a9e53a823515e51a96110821f005909467fa914704a2463a0dec1d503791a863ef835a8d2b0d8c7d9835a8d0b19aca25468383fa37da33fd52d06c217ea29dc53b174a085459942938ade0a4a125c24b28ed19ee1c380728c931b8c85b450d8e063602285c50b0a1a07fa323c0b51cdd1136a4d8ee2872711341c98f828c8b50a4a93406b8cde3134035807a8c5b1a643c7417582ea0162311d2450e7a4d62248d14b09224542310cb232b120d4a30ad5b5005a08843dc45ff8ce617a410f86108bf72cec50945cd83fe151a2e0ceeb1059))))) (q (q (q (ReplayFast.packedGroup 6 0x210c423922d0f4a028c6f4400d88ba452c00490d708be3fb4828800d1fa610d428b80378b9e45f2006c02303c24532004c03d0046453401c9149001212340cd8083000a42048a780371fa6016c861805d0a6e0184a70800c80c3008c8a6803922920024002908109e20f1409f841d0622452a02ed14f0046453400480392292020c246819b007a00dc7e983c5128621d4a0a819d0891016e0768543181a472c4d0403d80b64294002908100ba03b486181b1007a3b0a02ec039229200240029081027e452c08f914e80b7008c8a680392292001484080091ef6016c7e9805d20a20114002908101d6008c8a6848d027e1074037914a80b748b43d180a50072452409f8e2522a500f622f82b3018a126c8aa82c705820b0c8a340398512453c004819b000a42042de814900662ffc95c8f2c8013008c8a680090916452a006c0052102453c27881bf0046453409f90a502da03ac872809d20a100268a78009073a3f4c006929d229100368a7803d001300248aa800d228e453c002908100723f4c0198bff0f461f8c02d4039801245540069147229e45440df8023229a0014840845f00ea018401c82b9057e44f443980c7036a06e488190c302da03b41719153229217e41e28c0d07ce20ec3e1406180c2452a03ac0d30a0d00e60049155001a451c0cc8023229a020c44287dd0071016e0cc8039827e04942834009801a451c0cc914f00464534041800521020b1c004914900ea414401c80cb011a052402d8088811b453c0a7914a81134aec5ff407580123fb48a44009801a451c1638199229e008c8a68083000a420409f84f1006e3f4c03a8009013a41440468089004645341e280052102010409f83e310721f04089409d88c2470203ac023229a020c8a7800d228e066416380371fa600148408075011a4144065846120964f32046c41d008901d68a7800d228e01d406580d320a244f48a9808d10664bb419c914a811b008c8a683c5000a4204278804107ce0f8c2fc845d013a440a03ac023229a020c0cc82c7006e3f4c1e28005210213c40209327106e06741f1403780b610b406792bb006d00368a8845f001a1c348aa400d801a45440dd845f09321e6c03a408988ba035203ad1390582008c8a686512292454c8a583390c3613ca006c149229e0e740678005210200cc8a881bb08be12643cd914f17fe1e7c3d48fed20a20224269800d22a501be1d787cf108e3902011c02320a2117c24b84770136007c22a4023a29e0014840813f0072008c86b80cb00de454424b80752186156c8fe914909e2261c85280eb0f0247042db845d13161c040b340758046435c0379151229e07140dc80750f7e0b6a03ac7e101f9008e8a78005210204fc03a8fd30192452c2138f2b0046430c3de808d05464522011c0751fa604fc8a7914b084e3cac3d188670f3e20d43ce92ed0872008c8a880052102156c8fe914909e20f0ca1784170a620f9c249863104d101d600281952296453c08b8075214a107c055915280eb453c0029081027e117c0ad8075009645248e98a00822f452c8a78005210204fc20e83212292454c27880ab214a056c08b9151199220fc965925f2b32430a08bc5cf242d02ae8a583c3000a42042788061037e00e403e813f08be3b2476680eb022245440d7812d285e105c05584e71bd2045c70a88730f8e1f3c1819139106a21a40f783e7077214c2096c4f1007220fc421883510ce0f8c297857308d21712088cdbb245e3322037c439004600148a7813f0196066c2de81cd06421f848a493250259008e7e980c9229a453c00290811fa600cc09f845f092e044401184bf083a01bc3ce92ed1332453c8a4812d9992452a011c005210200cc09f845d08ee11cc8289149085a008a088c4b1092e3f4c002812d23fa481c088412d8b6e453c0029081006604fc8a4842d09e22762088c3cd096e51cc88c84070c0e3dda006c149027e3cac468879d25da044489e869922aa26648a6914b07920032088c27d00ae0a049e79138811b001484080ed0f3a1e7c16e87a902f6117c0d0819f22a2451c24e87b70f2e04b202ec197000a4204075805d019600e4041813f08be3b247668f7b011a1f1c3e4922d0b6e1ea496587e106ea044c088845d08c213848a4804b086a10248be83c122a208443c542db800a4204076813f229e0c646fc8fd3032b0c848a440fd800a420407681950fae05ec29b845f10be0b6c8aa914f23fa4524002908101da04fc6fc87bb25da03f48a542db827e0b3c16d913d024a451a190c3cd009610d48084319800a420406787bd229247f48a58537084e30120e2c195000a420407690a5038a3f4c0678dc10f7a1f5c8a4817b054714dc8fe41c5837e00140b690a5210203b409f82e3229237e471887ba824b034c190411f999250cc6fc403d8856454a002c005229500de01b8bfe800b001401e8125294100f601e84b1000900f608f914d0916117c4229051024a4524230803d0786453c20f80050b6e04fc720883f108620d443383e5012214ca08fc45f108a414400285b7027e047c85282a30922173c86b81c51c5e430a0e2c1c51d19047e8a781252292107c09f8e3b1fa63cac3ce92ed199245444c3811e8547453c0929149083e00142db813f1c82210c91688671baa14cc861832901f23ce2144d14b229e109c0a441e1a29e) (q (ReplayFast.packedGroup 6 0x1dec25884ab0ba618ba027c04f0862109c8d8404f952a4012011c379287d002e005877500ba1df4063857b0ede19b404a801d01fa008c24386970d3a4da404c804f1232266c983811e8047002c3bd876f018e025400f801d0eea1df400b941d00ba1cfc06494a3007e05f42c28e831ac20bf436a80230662215c452926511ba02a4189812515f645fc5d440fd816a02cc4a540238cda25ec0118610812b031c02e800b012a068a064c0c9001615ec06384d1028a1cfc02e866d095a03f400e801f0246013436a84ef1d063582064c00b018e051402e877d0eea03f402382a5019103f6063805d0cda025429240c78016031c02e83ff07ea1df43ba8225096a44bc064c69d0191031e09f80c700ae012c4cc800b0efa1dd402e857b0ede1cfc39c87270bda1a6c34b894b01fa047c19782d7199d03f61688918818f04fc063802b22b1031e02e800b0e7e052409f857b0efa1dd401681f3044e0fa4063826b01f9031e005873f00ba05243bd876f0efa1dd439c85850b1a218400b8331018d05260138b90827f0174005873f07ee0fc420187df027e10345c987b8827f002c20183f10fbe01743be87750e7e19b44648187005a17d434b8629002e0cbc075411389ce11e204ac00b0ede1df439f809502f9032619788f5222e44ac12c8fc0812b16ac2288e830fbe0b9a005c57b07c2025402e857b0cda089408980c90dce4ab402b82231ca20ffc25884af253a376411286e709ae1c9c0ff86fd1ab2005c60881a50015044e2bd8727012a0174336822508221b9c95692a11d060f4c0894023802e3ea41978af3024a08d40114113844a3ecc0778695025a00f4089412d8dce547a077c1fb17bd03269978486812b025406480ee824b005c53a40ef812a19b478786130da6266477340c9830e1ee204ac0c9089e03bc04a93010cda1a7c25a858e812b017447a80948157123c5ba821517d50256077866d0af60254064817d08a23a0c05592ad095e252c092835b0d961b54608912b0e2a2fb430b41259b9e044e35c869e81df03242d5817c819302542bd80ef096a02fc0c280c9067a158a077c09500ba15ec4a580ef022618fc1ae9365068e1a2c08f86fb24d5047e00b832f0152449489386c915f5044e04a87270af619b402e94e30e9a034c1bb832f002e02a474e40ef8e4e15ec336936501de1b0c1a4874c81df025425a84a501de1fd426040ef8cda15ec02e84af01de005c089926b0c2d044e0898c112255044e93580a881df1aec95686fd182203ba07ec32f01df185c00b80a92255034e3a686c306a503260c294d30945031ea0e803f1196478c57988ad15ee369c2368cba81571d14361923c812b017404a866d02fa2f7c13880d2812b19b42bd8727012a1d341a59364812f00d475940958d8215ec2af84a3094a12d43d0887312350176336857b0e4e0d7c06385ed00ba1d3400a8095012e0aa204ac0c70cda15ec1af872700ba1d3420880210bda083ca71820d012a025e136894a812b005435f86c306be161433682ad0b2202541b2870d096212bc252894b0fea1dc416b8eb101dd01762bd835f018e17b439c80ab012e03240c380fd02261dac3d8805d0c021a9202ec35f01fa1ce4063857b015617b410781130ed61ec404b80c91d7e19b4393805d0e06104a077c017007e047c28d80ee823f00fc00b8af30556507408f8d9f1b4235b468f86330cbe090a08fcc63251223745f0909f18a90176393857b06be538c3b7877d01fa1ce406380ab0bda044c00b8af30ed61ec404b832f04523ea400281fd12fe017208bc41b1391044e2bd80c71da103f6063857b0e7202ac1af85ed012a09b476880c481930d7c77386d71cca1372063c20f06be19b42bd87270ab6113c06380c90e99031e1af86c312b2031ca1840c9889e083c06485ab0ed503ae00280cf80ba2bca064c0c908a2083c2ad835f0cda033c92786a509f209b4069c5ab1295033e1af82b10b92025c137802c8193083c228844f0ab60d7c013801b061a20f44ac80c7a47a12d43cd40ab8af60d7c2f6866d0e4e1a6c232894a814f1c0caf98914814b0a4c52d40a3846a001204ecf23199d0236714877d0cd6016490c8a5d14862b6c1328443042a444a044c6f3128d01d6371827480df24646b4806f00ea4074129913680eb096412a8fcc80df46147f982572245010602094610dce360c78793cb07fa1b4c36686c7295220b409a920d06664bdc06f827680830104024882d086a51c2030c32f00b72bcc28f805a80bb541414b4041886a010202dc3b5231d01066e28135295251c201cc51f21cd00ce11a8a74801b02d416788ec801303b411e4005801a452c00490d7004645340029081027e00cc2db85cf229e454401c815b1fa60534213905113463fb4421914910ce4bc201cc023229a04fcacc8ea52186150c4df40338012435c0068023229a452c1e48005210204fc22f92171fa600cc8a7814d084e41444d180a71fda210c41a914910ce25f4278845d0a622f9c194400d801a4294011914d229600e44d1814f229d00f625087612b0d00e6002908101d6008c8a683c90916002486b813f08be3b2c41f8843282a48b422583af1baa3f948a890c3228e1c349f1879111023bc41a883a70ebe0e22006c00521024294011914d2296122c09f845d001a4524230905101aa3f4c9f280411c82) (ReplayFast.packedGroup 6 0xd520d0c4eb2a9906660cc8120833f009c00d92611055067622a8f6083371c341dd4199899e36020cbc72f0ffa203435a4195aa5a2434954809a832742ec8d38159212d061630083ce83030fbc06a417b8bb62adc10d8635278504562688817022905de3a583bc822f045c4b641678ade059a01bc0e5006d05b6393852a820b0a1c08241678cc211aa0aec41d0a45054639485e50dce19ccada80c705c9052e393822f2b6d02ee0008aaa81131cf4ace88f280c70a44031869e801b0e1c356835f12fe0032014c77d06c219ccaef95b502960224014814f0de612d430086151c26059c0a84029929a0cac0ae84bb095e00a2044c14b2bbe126cada877d06c219cc044814f097607440b680bb0bc6054470940bb8ce656d40a58089029e12ecaef870d017505b6aef849b2b6a2534339947106661b34a88814102a3006c24d82f506c254b40c08e0510f50226aef849b129a0bd43be83610ce61b9c37984b50c020db430a808906660484a88947109021b4c36a86c7055a111c16a818117f5053eaef849b0efa3954a3e8d7f028e54b463d8535071d052e4a6814b17fa0cca0a5c94d02960cac572414b829e052c87f95df0cee0544a968365049e2b9a0a8c1d51051052e0a7870502962b840ae8151158e57f4014863926fa45820b3d5df09360502014c2f52bbe085c110849b2b6a1df41b086732a8246dc10981d105aa00a4062875302ee0754709952d0b060cf4431894082a356d44a6877d0e0a19cc25d86b1096a05440a3415dab6a0bd43be86730b1610048db81470e22054629a8c7b2551053e382814d86662532035c78900d5052e7d48b230f6503ce3b7872501e505261af82ef08c9051e1b082f5166d04fe59087e9166904967a784231e7d048e22e8328822f002c50f409f8ee65102046c57f1c2d017610092a70551012ea0e8bf302462ea48608b9c800312c4373866b0002194c75280310956568a006c2450d3d00063bb809f096203f433584b12896027c046804b000201743bd8117001a04840d28f88822f19ac258944b013e0234000805d0ef6045c0068121034a41ea08bc77b09620004046809f0cd6512c4e4805d029605440068121212903f657b8adb08862b02067c8e3144d027e04f805d011a005c19991c2813f12ac00b84bd013e2054733409f8962016404685af096e012c00984b1011a000402e877b013e033c2eb89a70ad214b43c689771c45033e02e877b0019027e0678901096e12c402c820d011a00043bd8e0f002615b407e878d013e556a07ec0130e12138c45d88052a7e2c3c28e40cf8ef60004707866b0bca031c4bd84b100b212dc923409f8a7e388a046c66b011a027c063d59b0c19023625884b70cd61dec000805d0bae15f425e804b2b82027c30587771a66088c0e0816b02e60234197404f809e2bdc56d8ac1088646ca04fc00129c90236aef87d52a59012e25b80010962017433586e70ef60a6c3068d830d9a1b54363804b1d0e00362be85d68003167c07e84b1011a16140678013018e16ec02e859d001a0494ac394ab096e01642d0866b097a031416c86e70b964ab413c831d050e027c5468d5715f2000468d85df00022ee43958b44800307dc290800115a102363bb859f018e16ec25b86e70cd612c4a1a80fd001a172c956859d019e1dec57991f714ba1a7c1b8811715ee177c09f8655113a499404688f90c7645c2046cc1b041a0234131413f9516099452140c78b3e00342ce866b0dce1dec06386cd29524824a70813f0d3e561c7d583c6827f19ac37380c70d9a4824a5494e101fa1dec2f48bdf0daa12f497d835b078d031e25e84b101fa167c25b85a1286a00342ce866b0dce1dec306831d098e482409f869f25f6031a09fc66b0c1a561c063411f802e016a006c59d0b4219ac3bd85e50e060cfc345800d0d3d03f625e859d0b421dac258866b0dce1dec2e5811e819f19dc09f8147029205343bb86e7095612f42e5869b0d72053c3d093330ed60cbc33580fd000a4f2c067414f8b961b9c34d85a525ba0a741af82a12b6a4f2c1748060829b16ec09f4149896250d435c8072828f12dc258943500b2051c5b184c6828f051c2d0859d0ed5051e3bd814725ba12c402c866b0dce172c34d86b9018d051e2588059028e17944bd8057044607e4758414785e212c402c8b630992004ca1a805d0cd61b9c9a785cb0d521ae41d881b902e22e240a38f3513e104fe33b81258cd62832091ca5b0cf22fca08fc0310c5e1e6c5094117991a34745a18bb7014b177c39540958062284a02ec5cf0cd612c4a25805d014a064c33585d30dce12c4a25805d0e6e02941cf8095097a1dec34f829d25f5017633586e70ef6175402e8ef92b7e1a7a064c8f91965031e07780fc814b03240ee81d70cd612c43a5877b096e029404a80c70d3e132414e80fd94461a52063c4b7018e12f404a86990cd60c7412d8cce8193031c335877b096e12ac25e8095263e03240ec83ad0d3e031416c8cce819300c41b180950ef61d2c25b84bd263e031c25587770cd61b9c6d58a0303be03bc43881ab06b6302400b8116818f1ddc1d583370756025433584b10e961dec25b80a503ae057401883c713aa486c2dc80ef2aea127a052ce1b014902f62f38610814b512c05e409997862fcc0528bd6812b19ac2e794e50c190176373866b0ca6))) (q (ReplayFast.packedGroup 6 0x24c483871b03fe036408d811901ce11c206ccb630dd21c0439291d300ae21e4303810d0d060e5c0b540938e4a00c43b98aa501aa024c17980d9089a474a06ac7010e4a001c26786e90e8e19cc23e88790a01024e39280310ee62a9406a8701099e1ba42fd8a130552024c0ff84f901ce04d408c816a81cf1ba4016830f105a5142053c0310cde0bd4aa484fc80230ccc008404d904e10ec1ab40118e4a00c40088773154a1c0426786e900970edc1c4866f05ea17ec8e14011a7b21c040038031099e0cd40f180112b32029c079866f0ede01343d380f90b7e183c02540a780360136018866f0ede1e9c5cc819080234f640e381e3066a1c042678f1d0022029c00e803100a6013476d8133019300c43378f1703ad029e2e385bf01fa43b2008c6e9099e3c749ec8701000e00c400880798b022312008c1c703c60cd42df804b21da1c6403c943c800f001c0088b770e8e3b0400880070d02133c2869207014d004600880c9000e0532067d3d705610046018816d1246032400883f9019e005c57640cf9c8a032404880e70ffe00441fc80310cde001c19a950d07f60fac0b684cf0dd2078c0e390ef019e1cf427f907901d200e438085d10712012c33e814303fe23ec84d8101005903a60e381e30ffe19bc01887df01d21c040ef951481d30cd4370909b0286283c4fe89f3144228a43328314819f001c19a8e73012200441fc80310cde54341fd83eb02da39143748f670e9a04743b780fb01f2033c060942d21da00e43ec88af055e54a201cc3870071039e0488011006219bc003833507f60fac2bc92070f4e1dbc0fa81e3023a071c0d585ab01f6033e22982e70071032600393970dfa0cb2053c1fd014d0046003801123a6014c08e80f70bd60324742873d261e0cd4a5081e31a6a391422c804b1b8a08e2064d3970192001c74283330976188a064c2f523a634d400380110646014c742873d294239140f1930f066a17ac08e845901ee08e4025c33503c6005c06781c721d90046742873d000e012c98780070ea23a143a38e4523a6004406c89071646528402581cd01ce36a2025c2f5002300c474287471c8a1cf4003875105520ac459180d51a1e00449cb83331a1d00469878334800f391401884cf1cd6001c74291d31a6a1d1c7148011019205fc2ff804b1c1a3aaa064c747006207141e7804b9c1a0ac2008c00723a600440ab84368023133c7358e4513ce001c7428747006200448e98d351c521cf49dc85170a2a1bf438083d706160a7c17a8c11023d001e72280070192012c0748eb48097001c1f584cf1cd600c40838b01022a391425b8f45020e032400383f907b2133c735816d00621ba402582070cde19f2025c1c906521bac37e87010e06012c579410787d6133c4d683eb14f203241f583f9099e39ac72280310dd21d1c27f867d03de04d49dc812f033e041c37e8949039d04be3a393b504f602d42424107826a00c42678e6b1c8a041c46c81d68193001c1f583f9099e39ac01880c9280a209a064c16d07f2133c73586e91c32032409a81192b8a0da428b40c98e061c0437e86eb1c8a04547a2812f000e08341f583f907b2133c735802d031e07eca868161094e223c579804b036206542d081bc8097223ca86851f065e012c8c488b5049603220d8c7030dfa2bcc72284a70e020fe41ec8031032a07743bf82ed077506562b8819482ab19bc0aa419598ba36246bc8d9f08c632aa0b0c12f0122005c00989811a1a19740aac2f50cfd001e1fc84cf1cd605b437480070e0238640038f910e020fac2678e6b0a2a04d4a708155005a1f7c66f4155800e1c04267850f0eba16c428a89d31cd6391401886e9071219f43a38f670bc249040ca864725fa407a003ce4513a6001c0aa82bb041d05561f589d3000e055408c84ff13a60fac2678e6b02da391401888650fbe09bc3fc88ab0cfa05842f0924103620ddc1df819505e6217c76841b1a25a555c80f4195903e0efa0b0d4a91cfe082a0aac4cf1cd639140188f670e8e19f4778834d05a60e3c13795ad0059001e1f584cf1cd605b437480070e064ee40ff94e681d74aa415d838726563b8c3cd8586800f274c1fc84cf1cd6391401880eb1ece481c3a380070a2e53841148e7b03f64aa49958a12800f481c9d989d3099e39ac01885b5057608a400381b081d7084438b89d307d60fe42678e6b1c8a00c427f92a3045207ec0aa816100e2035418d8517282600f40ca82cd055a0efc00b80ea832b0e3c0628ed106150556108898d02aa145c0b8803d2bbe39420aac3f9099e39ac114811913a60fac0b68e4500621ba40aa850b1c363a8c185819508a5084610889d307d60fe42678e6b1c8a00c49d98f67240e08f428b815f29c2402c1138452847b16d448786ad1dc6089e1d08eaa84230fe42678e6b0062059464b900b0a2e1ae4609420fa5524cac771879b054d05b67228031099e1ca439987250d8a1b3436887270e6a1b647428f4500e60aec955816d108a274c6ad416d8e4e3d1403987250e5205b44e9932a83fb480472d41efa3a60fec01641e1a1de2ac487884311f69077e2f78811003a151a0ebc76b0561073619481e3066e071c00290d104923ed20e5c1a520f1071e0e389c8838b179cab341c18ede1a7a0dfc1af039506c60fe81fb06b2493a0d5cebf08fa543c28141a38fea) (q (ReplayFast.packedGroup 6 0x304438a80c8805319ac309860b0dce1b4c36380ed010e00b43b78001014202d4014866b0c161b1c0508fcf21fe1dbc02686a309761a7c33b8aad155e29ec52680a5146500a600b8c110e2a00a40b9881300dd02867e7876f018a202c34f82cd0ec9021e3358701253a1c9437386130c161b4c043406f88ce1a7a025c66b0bea1dbc87f899c805b19ac07e802d07e602f2016c701099e03f4a30806f005a36044328511240a13fc1e381e6805b03cc07e841500de000400b84cf0e021c94373832f23a6516c28784050142041c09a802d040e4814086887d24da012a086d29d1d41041e8e9832f2b92078c0e381e081fb133c38087250dce07fc77580ed0456474a079c4cf0e021b9c8f080ed09a903ae5b1913b0c250386335860d00022d8c182406f8e0203cc33584050ede133c87f84fd05f21a7c33b80e10e4a1b9c075806e81e719ac39286e70e02133c8e98e970c2503b602980eb8e4a3f6a074ce0709ee22dc96040e786fa1a3c72740dd8962035a06cc8132bbd035637481ff2a5649cc282404d8ee61c041ae8d271d5e0dec06e84b30b66062c37c804c81974944699830e8043008440040c9a89e05a44e440a7a33a3ffc21381928127135c096408b86ba3ecc1a940858cce08749e1953e81071db4412408189fa029c06d92ef019101fe721809e80f31dbc347807880f756d43358209073601e6177869e80ef024456a4047a0ae02141419116805f038403d8077225e011c8cb908d005e46a48ce91a7078604f4278841f02220c44859815b21e100be8ce8077008e42348979197005e006c00e807b008a418c1e1807921e2032c03f90cb036a062c18485372346122c230808b089101fe022906300f601dc00e912f232e011c846807921e20c7409e80ed234e13c420f87172382048c5584079806e469c1f7817880ab033c2ae40518af61f4a027d2a11dd60672026c18d0316006c0264029866e04840f181c70395008602783db009e0084028801300523da44b540518042013c02a80132796014202ac021009e07c449885e510b246e43458fd480a31c2c37789308043245c010892d00530244027402180a201e401080290016013c02c80010cd61df402a8299028d0156373866b0efa500c03e80550b2501f62a7817c80ab19ac02780130efa1b9ca01808300fa15548344029809e002c009805900fe01f425d81d117ce061c8214021917621b4373866b0efa500c2b4800100f200a4049804f06ba1ca402a802100b20834040409380fe020c4a9854b0b121614693895e810321b4402807f010654fc4b294d90a99015645d80790dce19ac3be9403000221b440280550b06242ca80877d0dce19aca0184811d6901e6027866b0efa01e4040809301de0162049c77d0dce19aca01804f00f2004c041807d090241a2040c04f0026020c040917080f304ac08b4051922222ec40d805080ab01fc041894f1dea254a028cf091209013e49d8775115224ea025caf714863eec545402b86fe133200fc00109620026004801f0f960e2a00fc32f0012001c025804f09fe2d9c00f801100621ba449189250cf5007e003800909fe004426786e9003e00ac02880170f262bec5768ac104e62bca028cb6107a2015463c87032772055c11888791caa36ac34b828c809f012c0048007099e528400f811b1a6a00ac12381570a2e48ec03b404b801200440038e7100962d9ca50804f155621fc02880910cca1d52027c00716ce43a4a508497097e03843258fb4809743b402590450012001c018804f1cea00c4491404f809e4fe40ab80e10bf9013e3748fb5009e13fc87486af08c20146555809119dd013e73a869b21c20964878400980a2145c00391d32c0e481c26793b300a251f40c5850318f20044018813b00f2252428786cb05ce013c00487ef02e5013e32c86ad016e057c23a80170a3e013a03cc32f23a6481ca16800727660144a3e89690013001c8e99607240e062c0088031099e143c36582e701d6054c863918b21ce46348c490870b7a12340044051a40e00449d9890f000e45f2025c8d51fda474a015c0d11555007e0e38091124d00468ae84cf0e021c940188011002e1dcc552801f0dd20ccc025401f81aa024a008c01100f23e4400f82f70e0200c4267802b01e611f439e84b301d100ae38084cf0a2616cc2d8876a803f004403c802b1f2201443808031099e007c06c80f30a2616cc07383a481e71c04018813701ce03a61d2850e81cf0e04136804c81b319bc008805100f200ac00f80d907de3e4405b845701ce00c4a3440e78056007c09a802d07e6071206cc70128b5007e01884cf003e11f40bf874727ed035638080310ee6349c2d485b30b6212cc40f83a503b6027a028c01100f200ac06a801f00a205fa06ac01100f200ac1f7916a80571c0400384cf003a00ac902840b1f220c2a03cc0110e021c9401884cf0dd2035406c801d00f2173206cc09301ce03641f780e911aa474a074c3ef03021c0439286e918e2014475388652b21039e3808725099e1ba410383890e7a14046388a7881b303543808725000e00c426786e9120e0ab40ff8b6301b2474ca4d805710f2181c197810d1f4a0c3a06ac67501a9036608d87010e4a133c37481ff04521ba426781190e021c940ff811b01cd024e3808725000e00c426786e90ee62a941c480d5246e) (ReplayFast.packedGroup 6 0x8941998dcd1d3a0924002404d801e005437386e5044a013430b828e809b013400786e7002a08943728699095e035c57980a91d223ae430e8ebc809b003c00a87430d761d1435e87390dca1d0434c80b3011212dc02882cd0592034c02640518dca1ba401f84af0dce1aec36187450db61b044818fcb026e05ac28981090b0a16ac4ac801706622bcc28f809929aa0142044c6e70dca185c0e9408181da1cba032d4611562019404880ba80cb034455580651562004c53286f10e1622ec402803f149a21fc5ab949080cb0204558801300ca29943788d0d0e1622ec4028a330cc63d5c52d408181a200cc555407f812200fc098407d8122295a03dc029002d011e82b804704fe416a015d1cd239e150c86740298052006c01540798cc647b452d4029805200ae35b802b06c219bc17a95df00f2126c031807b2a5a0dfc40a894b097a0ca4774954280f700ac33780790ee6081406c40638ee60dec3fd809f00fe10f2015c0dd0122295c3b9802b012201ec383825d00c649e445e8643087e3e4404886dd188e2d1c043406381221c1c52a863d00c501ee12e87050e4a281435585270e02133c31e80d50652526c91c8109025227dc0ab80a680c72da44dc8c4e80573b043368c1706f61a4437f832901ae4bbc1b0866f05ea5524015405b8ee61d9425a8814809f15e426892a11dd6013c0c480f080a32fcc5be8da126a632da020c23125fe052a01cc01b002d00ce00d8033001a56d4339803900820e1c323876f0e02028403786d309b61364352860c80830cbc12080172a12016a01cc01b065e005c019800d2b6a19cc37385e512f64f2c41287030d12031c10683870a3e178c8c68c710d4a15d426d810301f6040417e93450ace431c84390af2312150c54f8bd7284a201a019c00d2b6a006c33986e70072010401980bf018206ec2d594ef00e6518400b851f065e4c14002918f00a21794063857480a31394579861d232100ce0208039000200cc2f286890b6a1c9c0494033a8c200cc0208031001a56d400d8673002e0e1c11f80608067518400d8032808300c4006801b0ce61dbc03c807b0b663c5c60883850e26305c3b58033055100e6028800d0072018c33980790daa580402080110b66252c06540638ce61b54341860c80a31b5494e9600808319cc03c876f003652740e88903002e0cbc07d81af019100e600d9461065e00e436a9601001a56d4020830f026a03ec27d404183a2010409a80fb02dd00e6028801b066e003400081e3002e071c01c40518d96006c196400d80a2003436b86cb061a397a006c00d06be25640288001003656d401e87290ce6054431084990b6a1dac4bf800b09ae23cca2585652442061c19b81d112ba333a028c00d00fa0144ada806280fb006c728405180a225bc01e946106be006c3398041008a03ac1588017065e0c745798fe702250146a30803d06be56d400d8673065e3ddc667817102e6088417780512b86080a006d5b5001a018e0a88240801b0034a728be880a31e14ac9400d8ce6054402880b5017e09b40a4800d0bce06147719600801b088400d8017007a0d7c39486730dce1f7c352882708a6003407f80f90eea120c5f3832f095e38d40644051807a026c0a8867300fa018c3ba805080fb0544110803d06be56d400d80010ce61b9c0d980810dae1b2c36a830d030a58040e880890a3201f43c294e106ad026e1af801b05de0a440d986d70d96143a040c1b30daa1b2c415407d8cae07ca01ec0010ce61b9c3b78079008600f403e86d50d8e026c3b383830101026e1af86e7008619cc03c800112b202064a5808080fb006c339876f2c0230440998f170be61a1c3b5929d013900f637380430ede01f404d86e700861dbc36a86c7007a50c42a88766807b19cc36380b30b5a17942f386d3070600f43b584cb030e1a9410b40b38ede1a7c09c876481372264410834f26f10206008858280673ea40194051803600ce197801700650076509839b003a026c067401b80a2577c16a808105ea1df41b086730dce085c14c87530e9a006c23d894b12f6139200dc67300a2577c00d95b5000203cc0a74067808a3ad2028c01b0ce60d8417a82ad0efa00043738067028d006e25d84af04260204aef849b03a2006c25d805105ea1df41b0867305aa12bc00086e701361d4c3a6858329ae1a4a028c2f50efa0d8433986e70e4e01443a680b310de03f40e884bb120656d4aef84df14260de4ac180e681fb1df433986e706c21c9c0288001028e577c07e93cb09ae039a07ed5df0442087c26e80e701e70544ac140e7810202cc778803d0ace125cac340b38efa0d8439386e700a200040598e5501661df41b087270dce0144a96800128fa0362059c77d06c21c9c373805102aa54b425d86852bbe0b5449781bf1f5902063be80b311320df41bf837b010102ce27e80b30022000407386e712ae252c2c140678de6019a076c36b05fe20bc4068799072a371ca9f40878e423962037c5b310ee2652025c029002e1c043b78c110e2a012c87f803395e600cc002404d802e0cbc5798251000a0d9c09f8235171630643598c06805300a4043866b12a2012c01687250dce1c0427e80b5016612ec17c894b1d0e015c48c4029810e19ac37386130c161b4c3638fcf01da01340fb8028809b1dbc05f80b3132a081427e8e6d002e)))) (q (q (ReplayFast.packedGroup 6 0x27630188c1112e00fc04e80ad123e2d4204ecb2f138e2c5204dca3f2bb200fc00987cd119a2cf2045c015001a005c00a866b005202643be805901de022c1bb83791205024600080158122005403d8aef15d6004c59f8e23013602744c084b110610276267938f1172478c45d889b01220b2c574870311d60ca40058a8514ae23d4ab1409b802601ec048809b043201ec04d809d0122223204ec013007e024410c409b802a024451e866315d5005603d801501222bba00ac01501222baa00ac66f00264e3c46088970122005400b8a6f06c20bd44e38ae9095e577c25d868b003a0c044814099895e00a204bc10b0289024e336877d0075023e3a389788007000c285408d80061912044c0030ca5010e0018042810f000c1a140818006249203fc00312ad01f60018e6280f3000c6394077800656f2038c0032ad101be00187c480d3000c956406180060ec2028c00303fd013e00185d48077000c3a640398c924f54047402fa55e17d41009305044602d41b08a12805b15ec0074029802a1c1401980130052019400080f50cd600bc9e5897b1dd6015c7d983d9007200b4387403980062182017c0150e0a00cc009802900f6019400080f512021c244608897005e296c52c8a5f138e291a017c0f5002601ec48087091182225c01780f5002601ec48087091176201401f8f5715b21f343318a72805f29045228a3f138e28b2016c8bb10b6201445e80f50dba003c2a28ac7010e00b4331807914b60bfc61f402d80f623dc5ae4029802a00bc335895100521794701801700261df407087eb0f2900a600a866b005e00b40328175002e00e4014831d0c0e07da014c0150cd600bc0168175002e00e43be80ef00260834480800100ca27ac8db82df0052022c02795d9039203a42938a83021e29547118b6f0516364a014c3a10052469a01cc77d05f2567a017c039002900a600a8065005e00ea00ac017012200a4030801500a215ec03e8f670212265c537402980c20054048807d00ca149c90381090026069c15e401580c200540288a09167e00a4048800b079612c403f406180ca00a4048806100de2bbc07a806911ee003a037c4b100a1018602884b100a2160403e80651ece02442cc8d4b02120244014899718be07b4600405181ae005603e809100ca01440308329041a01bc2938015189d01be0488329041a51ec537406981222b7a030c0290122014403e806500c21604037806918bd01be032806f00a2018403888e7001d01c629388f680df019403e805100c216040488c4f00d3190c5aa406181222b7c07a802901222bbc7a388c3110622e48f1867506c229bc030865b001d018600187270af63d02028c09100522bbc03e8013012229bc57582ff271e22ec45c91e30866000c40d86ed0efe0d8436e8675004a24f4542800f275a3d741b784410c9e1502017c0650026000407a8175063a1e2403d802f02be0594903890f0a2d00ee01d8a7f084a10c47fc40498e3a1b8c040403587be0192007d461001e005c56d402580060232007d39715b601dc9cb8adb14a6003c194820d14d60056009825e801f00a456e86ed0e3a294c00d8001095e0194009800f002612246228b1b1896149c2fb400f84be085451c400380de00543a08745004a00d4373822500923b74360800f019e1ebc35d8513002a00943a08745006a1b9c11280491dba07ec47481650fce01c4001403580a2003c37387450dca1d0401a8eb300c202a410082a8806b00d403440619dbe3d9435f86bb0dca3d24315806080d31ba403481210e82003c3a280930562014437386e50111024e0348c4d002901a601280150d761b040af85148007005400787450e8201a40e1800280d30cec00a4003802a011400a802500d2059402880930006264c04b4003801e387c71082850005024e3728a4280e30054038802502be003c3a287390dca066c0e740518026014401a8f6480d30c1c00a4051804a1d0c3a287390e820144009823a80a3005437481650241009601280150d761b049d381ea804b005435d86e90d8207acafd80f70a29005600a806900a2009200ac437002901be00787390e821a7a034c069002a12ec35d87390d8201bc3f8890280d3005425b84bb17ca126400786bb0e721d0436085150372571c7dc4015812601a4258801481271aec04986c100ca01a42138515006a1ba437285291c4e056478c4069812602646db8069006a36d40ac8dcc813304a42a440938126377200ac0650dce1ba4203801481273d2403284291ec901a60078dc90e8a1b943748741006a36d407b94bb261a36c41588dbf050a0a540ae84b700c9009603480251b7e0934748402584a60092034c00f1b923a641248ec480c3187c579405180ae003c37387450dd21d0411283cf1dba103c23f80ce802b01a40928015085e375a00ac4210852374a007c6e7002a0894372800f1e4a3a7400980a8801f014417c82f10d7e003c34480c50dca1b04326833280a3005447e86e5065e1b9c1128e9d015214ec047807b2aae02ac1b58f12809b038c0f2400f809a037c00787430d761d1435e87390dca1d0402880a1012602644ff86a30f420b34069801700c1026624c82368127013406f831b00a21aec37286c10a1e12643518266811302a470f4051802a15243a286e5026e0ccc1ea404d802a003c02686e50dce) (q (ReplayFast.packedGroup 6 0x10e46c5889d24ca4e1403d403181aa035c005801301aa00fc048807b1c8a01943208bcb002d0096002808a801b0f740324005801a001200ed4610065006631a8012801b04cc00687012495003600e80190ede240c4a58065004a19bc01e8043001a46dc34f80db0cee3fa40478261041a45740788017002618cc444400d8ede1aa434c862d001a1da2012c76f293a00644818065129600740788017009603540098633015252f2002d15d0009008e028830e800b00743b780052bee39fc75d400580460054197801d01f20012011c07b002e1c0405f801d01e2008c3318025013a1acc05280ab0cee0d1424c805a804b0074078817b0096004a011c01d01e21dbc01180cb013e034c01280a3065e00540688f571006203c4778365002e1c049e380a4804b007429e4023804600cc0254023803a03c4009950d0cca008c05480150062086c05680b301761c8c17540238026199400e80f1063e004c332801d01e2176c00c802314aa02cc2b98635064d008e0098ab71836027200ed15d0c321dbc343802320aa02a41128c17004a1a441bd801d0dfe20943928087002e08b44d2808d098a1bfc39294f300f223fa012c76f0d0e008c82a80250cde1a7a018c01901a900960118c1701060894012803112060b5c13b4031804a019460780a900260894320912a804b45741974023982e1ae4412401d982e0074166808312950076336868703810066258915d018e457400c800f002e110c8ae80170002004c25b954b1b66019400e80f10cee18cc24a401d802e01942f880191b66552c9ec800f0cee03c4319801d096203ac2cd802181960874068401d80ca552c07886330032003c9ec87010b3e399c2f8866f0062003403e81050aa603ac20381a88037117421c8443001e236c04b400d803a006c07d801d002a0034004401d86be19bc00e802305520b7c010801b06ca005c00680ef0049008e1068021002e003400980c712520152010c4af00ca006c010401d8036005c00e800b001e03ec006801300aa130c01d806500462244060403b895e007600680ef003a0b7c00b801b06ca009600a871f2a1a03548eb809880471904009401d802e0d44130801b003a00340098023001e0354346944d0cee10e447993648047007400680130036005c130853701b24414063401d8036007403280218016003c06b80170e3e003407d80132a1a197c42b885d0182004ca688054803b12bc00b800d0026177432f950d06a20b4c130801b01aa005c4b38f6b0cee23cc25d833d0306003c22180c68037006c1af808110de1fb200dc01b0cde0d7c044800f0002004c394892301021dec0128015070608cc1308017096e02c447986771fe2228444f885511c2059c06480d324e2029a00dc35f0e52248c3bd80250036005400e81b7065e000425b80b1080e24748ca80f522420b840908392803b00741af808110de00541c6401d87061dac38085a2803706b400e8021002a4b9c00d804c804300740d6801525f9007600e866f01ca12ac25887b7012900760d680152505006e337835f009d00563378361002a0bd43be95df0962550c25584bd05aa03140ec802300390056008801b00c60054058801305ea1df4337801700521774aef8147236e19dc13080db0caa189c75a40158cde0d84031801505ea00ec01084a5096a0ab406785772a5a075421e95de807712941b0877d0cde11dc240807f00761c9c0578073001e26a4459401586c2006c337801500cd0086008806300ca0d8407a852900d6038c090806d1f15004647383610cde00442be89230c6e01dc00b806309d208bc007836105ea0e44337827d25e60aec02e804508b608c4458884112ea0e8c15b805f088a4d042ec802080230d8417a801b0efa19bc00880db01ca3ad4067890d03d20f3c02b817f0665004617a806306c219bc3be88e701fe00440808d4b236d040600782bb255226a425f8aa5015e4bcc9628045116503fe20c952d06c21df4199816301fe2a943678e3281ff1064a9680630666076c17a877d0cde46da031c4af2bbe03fc1b082f50cde12a425d81412a5a17ec00e826d00c60dc207fc77d0cde12ecaef868b0952031417a84af096e25341b0801d0fea008c49789850e9e27540d140fd818e160402a40fb8066005c00985811d0a002c06b8e4500ca0f6432082b48027004c57640f980261a9a07ac013139103ce00981c681e3004c57940a9802602a2077c013111d03b600984a68163004c05840eb80261582074c01308dd039e009834081c7004c0d240df8026507206ec01323ed036600987fe81af004c6b740d580261e4a069c013186d03460098b4e8197004c5e140c98026330a063c013158103060098ae4817f004c52140bb80262ea2059c013173902b60098b8a8157004c60c40a780263512050c01318d5027e0098c9a813b004c603409b80262fca04cc013153d02460098a8a8117004c57d407b8026297202cc01314e901560098ace8053004c00d888e802f004c57b4015808a2d8c02a4013802600a40038015002600a4722805907f2474c1fc947100a61702009c01500261794335885904b625ba009c09900f6022caec8091007e005c00a80130036026c04e809f0cc61f3204fc03f2bb22404009809f19321f3204fc0131a1a350c334898f18690276aec8013013a2dec58f898f1655) (ReplayFast.packedGroup 5 0x493c01e8685002e03f401580270036010c8e34003800648ac0184021800a3c3c2f484b92952539491581370061006639e866b003200849e595c906663c8c7bb4019866a0062010c73d0c0e038407a801506661d2c20d8eeb02760f540bb400fa8c2133c0078023004200042808333003200542d7401983c603cc00c90f0804300040028023001e3a143048607082a014c00380390efa01a401780e1004246dc667947d016e05640938685004a145a010d461000e00e420a800f1d0a008c30480690c0e1df40708053005e0104010806101e21a6408940398046003c74283f30232001ca30832f0072030c05b86a51faa0bec8978cce8073000420a8007009612fc0038137082a518419787cb00720014011800f1d0a0fcc08c8053016a44b44328fd50d0a25bc08f800303f63a8c350404ba8c20cbc00080050046003c74283f3000e145c0268865016a07e402580f10d26044a011c0231311013689793a302e1012e26793b880734b7c0a54023804603dc20288a680473a14007c4cf0e8e13fc0078557017a1b1c2f488650331003e00780f709fe1d1c029882d0c15003ea54800e8043133c381879500e2008a007c4ff0e8e182a003c00723c2170c26a82c50bd2014ca2d80f707d9001e00284cf00724ee472d81b9000e4ecc7b38029095200c2003c0391cb6133c9dc81b90e06518400986df1c8a001c07380050a1a03dc1d48e6b096e189421b84a913320f6427f8021004a003c5084039a8c200140788e45000e039c00980a90016013c025871d009a237c01c404f8152004c2ed8e4501ce001404d86350ad5012e0bd80a0808b12dc1d993970002005400980a9017e199c01d84b101621814449880d00b254fc03d4027a036165c7d7401183420162007c00f00dd002600880088043005c2ee872100161ff4443802110a6059a00cc3d90032011402583fb1c8a004c94e80051fda011c01380e701be002c03d804d8dbe065a013c011004d011e009821b00f5009e197802704523ddc6248201054e011c05f4027865e08c413580271155012e022803b0025011600080192bb60ffc72a93cb253a01147ea86290d323f7a022c0190cd64f2c2f2929d002a3ecc4cc84c71eb10066a3080f1007a518407883f90031010e2138064807b18ec032403b8c820192018c5370b69003e0c3800e805315e40074025a6ca16d200fc02901b9002e00584b1003e002c06680ec803f0094005801f034e03b200fc025082a00947228065003e03c400985db0c6602fc03d808500b1007e012800b002a007a012c0e90962002e01880d701aa00fc00b84d123ce0424012872d0016380c04888db01e2))) (q (ReplayFast.packedGroup 3 0x2fa004c059000a01ec17f80bf0132022c1b5884e800f005c33180be800751840018013000e00ec00494610016000c009895507b20ad400b4009a8c2000c0048013000e031c05f800d002201ea004c00328c20022001c00f23a6101433595c3000a003ca4893b3000e51847b3873d00520064010860701c2000c38186891cae00c40d7958a8007003c7b3873d000e52449d9866b2b86101401494610032008430380e1000605ac01b85168007001c00793b30cd6570c2028f6700525184a48801900421cd40028135026e000c00d80051caa212c34988f2803700a484c873d0cd6570c078860701c21d2c20284e12456) (q (ReplayFast.packedGroup 2 0x4c0028045096e002c01d8035062d001604c800d00f602fc002808b0012003a006c0050019001e00380130cbe005a003c01d000d003e05c8090801b00cc00980170cbe01ec02c800b013201240454009801e002400f807b000a016406f800c801f01ec0048059000e0d743948093005a1c84006c00b00ea) (ReplayFast.packedGroup 1 0x5184001807b000a00540008215017d00060008005002a002401f800712720242000c001008e015403d80070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39601 : (runProg 6 (evenMask 217) (s39601,get4 s39601 0) p39601).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h28 h30 h64 h69 h78 h84 h90 h91 h99 h104 h107 h108 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s39601 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3550,(R Z6849 u99 99),(R u1 Z3 1)⟩,⟨(R u65 Z849 65),Z4839,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1756,(R Z5425 u91 91),Z1756,Z1756⟩,⟨Z2584,(R Z6062 u28 28),Z2584,Z2584⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3760,(R Z7097 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,(R (R Z4971 u14 14) u78 78),Z1079,Z1079⟩,⟨(R u104 Z1965 104),Z5522,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R Z2848 u56 56),Z6328,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4055 u14 14) u78 78),Z7490,(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R Z5195 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2183 u108 108),Z5681,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6488 u116 116),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z637,Z4506,(R (R Z7716 u99 99) u116 116),Z637⟩,⟨Z1594,(R (R Z5317 u90 90) u91 91),Z1594,Z1594⟩,⟨(R u126 Z2391 126),(R Z5834 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3317,Z6731,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3610,Z6885,(R u65 Z25 65)⟩,⟨Z909,Z4887,Z909,Z909⟩,⟨Z1821,(R Z5446 u91 91),Z1821,Z1821⟩,⟨Z2632,Z6126,Z2632,Z2632⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z3808,Z7204,(R (R Z298 u69 69) u78 78)⟩,⟨Z1116,(R (R Z4990 u14 14) u78 78),Z1116,Z1116⟩,⟨(R u71 Z2023 71),(R Z5562 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2935 57),(R Z6364 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z4089 u14 14) u78 78),(R Z7520 u116 116),(R (R Z489 u78 78) u90 90)⟩,⟨Z1359,(R Z5220 u91 91),Z1359,Z1359⟩,⟨Z2256,Z5710,Z2256,Z2256⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6555 u28 28) u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z720 7),Z4674,(R (R Z7755 u28 28) u108 108),(R u7 Z720 7)⟩,⟨Z1637,(R Z5344 u90 90),Z1637,Z1637⟩,⟨(R u107 Z2434 107),(R Z5871 u117 117),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3353,(R Z6760 u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,Z6926,(R u1 Z44 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z4933 u14 14) u78 78) u117 117),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1877,(R Z5471 u91 91),Z1877,Z1877⟩,⟨(R u20 Z2682 20),Z6212,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u71 Z331 71),Z3862,Z7309,(R u71 Z331 71)⟩,⟨(R u7 Z1145 7),(R (R Z5010 u14 14) u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,(R Z5604 u117 117),Z2083,Z2083⟩,⟨(R u121 Z2952 121),Z6402,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z548,Z4206,Z7582,Z548⟩,⟨(R Z1469 u30 30),Z5253,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2308,(R Z5748 u117 117),Z2308,Z2308⟩,⟨(R u126 Z3204 126),(R Z6624 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z764,(R (R Z4744 u14 14) u78 78),(R Z7812 u108 108),Z764⟩,⟨Z1659,(R (R Z5369 u90 90) u117 117),Z1659,Z1659⟩,⟨(R (R Z2475 u40 40) u64 64),Z5976,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3417,(R Z6796 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3715,(R (R Z6997 u28 28) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R (R (R Z4952 u14 14) u78 78) u91 91),Z1023,Z1023⟩,⟨Z1931,(R (R Z5499 u91 91) u117 117),Z1931,Z1931⟩,⟨(R u62 Z2780 62),(R Z6288 u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z3884,(R Z7434 u28 28),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1184,(R (R Z5037 u14 14) u78 78),Z1184,Z1184⟩,⟨Z2136,(R Z5648 u117 117),Z2136,Z2136⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6436 u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z583,(R Z4314 u91 91),(R (R Z7628 u108 108) u116 116),Z583⟩,⟨(R u126 Z1541 126),Z5286,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2344,Z5778,Z2344,Z2344⟩,⟨Z3257,Z6670,Z3257,Z3257⟩⟩,⟨⟨(R Z806 u78 78),(R Z4792 u90 90),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1729,(R Z5401 u90 90),Z1729,Z1729⟩,⟨(R u57 Z2522 57),Z6020,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3471,(R Z6822 u99 99),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3568,(R Z6859 u108 108),(R u1 Z9 1)⟩,⟨(R u65 Z856 65),Z4847,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1760,(R Z5430 u91 91),Z1760,Z1760⟩,⟨Z2605,Z6072,Z2605,Z2605⟩⟩,⟨⟨(R Z268 u14 14),Z3775,(R (R Z7130 u28 28) u99 99),(R Z268 u14 14)⟩,⟨Z1095,(R (R (R Z4975 u14 14) u78 78) u117 117),Z1095,Z1095⟩,⟨Z1977,Z5527,Z1977,Z1977⟩,⟨(R u120 Z2857 120),(R Z6342 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z440,(R (R (R Z4062 u14 14) u78 78) u91 91),(R Z7497 u108 108),Z440⟩,⟨(R u57 Z1253 57),(R Z5201 u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2188 u108 108),Z5687,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3092 u64 64),(R Z6508 u99 99),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R Z646 u69 69) u78 78),Z4546,(R Z7735 u28 28),(R (R Z646 u69 69) u78 78)⟩,⟨(R Z1602 u91 91),(R (R (R Z5323 u90 90) u91 91) u117 117),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2404,Z5841,Z2404,Z2404⟩,⟨Z3322,Z6742,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3615,Z6889,(R u65 Z32 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4903,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1828,(R (R Z5450 u91 91) u117 117),Z1828,Z1828⟩,⟨(R (R Z2662 u99 99) u116 116),Z6148,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z314 7),Z3824,(R Z7241 u99 99),(R u7 Z314 7)⟩,⟨Z1124,(R (R Z4995 u14 14) u78 78),Z1124,Z1124⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z5573 u117 117),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u57 Z2940 57),Z6372,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z493,(R (R Z4094 u14 14) u78 78),(R (R Z7527 u28 28) u108 108),Z493⟩,⟨(R Z1365 u28 28),Z5229,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2260,Z5715,Z2260,Z2260⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6576 u99 99),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z733 71),Z4702,(R (R Z7766 u28 28) u116 116),(R u71 Z733 71)⟩,⟨Z1643,(R Z5350 u90 90),Z1643,Z1643⟩,⟨(R u107 Z2439 107),Z5906,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3373,(R Z6769 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3656,(R Z6949 u28 28),(R u65 Z64 65)⟩,⟨(R u20 Z973 20),(R (R (R Z4938 u14 14) u78 78) u90 90),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1893,(R Z5483 u91 91),Z1893,Z1893⟩,⟨Z2723,Z6232,Z2723,Z2723⟩⟩,⟨⟨(R u7 Z335 7),Z3868,(R (R Z7358 u28 28) u108 108),(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),(R (R Z5015 u14 14) u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2100 57),Z5611,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2956 121),(R Z6409 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z555,(R Z4266 u90 90),(R Z7589 u28 28),Z555⟩,⟨Z1479,Z5261,Z1479,Z1479⟩,⟨Z2318,Z5762,Z2318,Z2318⟩,⟨(R u126 Z3208 126),(R (R Z6638 u99 99) u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z778,(R (R Z4749 u14 14) u78 78),(R (R Z7827 u99 99) u108 108),Z778⟩,⟨(R u1 Z1672 1),(R Z5375 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2480 u40 40) u64 64),Z5986,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3425,(R Z6802 u108 108),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z141,Z3732,(R Z7025 u116 116),Z141⟩,⟨Z1046,(R (R (R Z4956 u14 14) u78 78) u91 91),Z1046,Z1046⟩,⟨Z1943,(R (R Z5505 u91 91) u117 117),Z1943,Z1943⟩,⟨(R u62 Z2792 62),Z6300,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z387,(R (R Z3974 u14 14) u78 78),(R Z7445 u28 28),Z387⟩,⟨(R u20 Z1199 20),(R (R Z5042 u14 14) u78 78),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2143,Z5655,Z2143,Z2143⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6446,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z593,(R Z4346 u91 91),(R (R Z7648 u28 28) u108 108),Z593⟩,⟨Z1557,Z5292,Z1557,Z1557⟩,⟨Z2348,(R Z5784 u117 117),Z2348,Z2348⟩,⟨Z3261,(R Z6700 u108 108),Z3261,Z3261⟩⟩,⟨⟨(R Z810 u78 78),(R Z4798 u90 90),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1739,(R Z5406 u90 90),Z1739,Z1739⟩,⟨(R u121 Z2542 121),Z6036,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3503,Z6830,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3574,(R Z6868 u99 99),(R u1 Z15 1)⟩,⟨Z869,Z4861,Z869,Z869⟩,⟨Z1764,(R Z5436 u91 91),Z1764,Z1764⟩,⟨Z2611,Z6080,Z2611,Z2611⟩⟩,⟨⟨(R Z272 u14 14),Z3782,(R (R Z7154 u99 99) u108 108),(R Z272 u14 14)⟩,⟨Z1103,(R (R Z4980 u14 14) u78 78),Z1103,Z1103⟩,⟨(R u7 Z1995 7),Z5532,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2869,Z6350,Z2869,Z2869⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4067 u14 14) u78 78),(R Z7505 u99 99),(R Z461 u14 14)⟩,⟨Z1296,(R Z5206 u90 90),Z1296,Z1296⟩,⟨(R (R u107 (R Z2237 u99 99) 107) u108 108),Z5693,(R (R u107 (R Z2237 u99 99) 107) u108 108),(R (R u107 (R Z2237 u99 99) 107) u108 108)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6532,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R Z651 u69 69),(R Z4574 u117 117),(R Z7740 u28 28),(R Z651 u69 69)⟩,⟨Z1606,(R Z5328 u90 90),Z1606,Z1606⟩,⟨(R Z2423 u43 43),(R Z5848 u117 117),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3328,Z6749,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,Z6893,(R u1 Z36 1)⟩,⟨(R u20 Z919 20),(R (R Z4924 u14 14) u78 78),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1838,(R Z5457 u91 91),Z1838,Z1838⟩,⟨Z2668,Z6172,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z319 71),Z3835,(R (R Z7253 u28 28) u108 108),(R u71 Z319 71)⟩,⟨Z1128,(R (R Z5000 u14 14) u78 78),Z1128,Z1128⟩,⟨(R u120 (R u104 Z2070 104) 120),Z5580,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u57 Z2944 57),Z6380,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4103 u14 14) u78 78),(R Z7553 u108 108),(R Z519 u43 43)⟩,⟨(R (R Z1443 u90 90) u91 91),Z5240,(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R Z2266 u43 43),Z5732,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R u126 Z3195 126),(R Z6596 u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4735 u14 14) u78 78) u90 90),(R (R Z7780 u99 99) u116 116),(R u71 Z742 71)⟩,⟨Z1650,(R Z5356 u90 90),Z1650,Z1650⟩,⟨(R u107 Z2444 107),Z5954,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3384,Z6780,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3672,(R Z6961 u28 28),(R u65 Z68 65)⟩,⟨(R u20 Z980 20),(R (R (R Z4942 u14 14) u78 78) u90 90),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1902,(R Z5489 u91 91),Z1902,Z1902⟩,⟨Z2735,Z6248,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z340 7),Z3876,(R Z7401 u28 28),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),(R (R Z5020 u14 14) u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),Z5616,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2960 121),Z6416,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z564,(R Z4282 u90 90),(R Z7594 u28 28),Z564⟩,⟨Z1487,Z5267,Z1487,Z1487⟩,⟨Z2325,Z5768,Z2325,Z2325⟩,⟨Z3228,(R (R Z6648 u99 99) u116 116),Z3228,Z3228⟩⟩,⟨⟨Z783,Z4773,(R (R Z7851 u108 108) u116 116),Z783⟩,⟨(R u65 Z1695 65),(R Z5380 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2490,Z5996,Z2490,Z2490⟩,⟨Z3439,Z6807,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z185,Z3738,Z7038,Z185⟩,⟨Z1060,(R (R (R Z4961 u14 14) u78 78) u91 91),Z1060,Z1060⟩,⟨(R Z1950 u40 40),Z5511,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u126 Z2815 126),(R Z6309 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4006,(R (R Z7451 u28 28) u116 116),(R u1 Z396 1)⟩,⟨(R u120 Z1217 120),(R (R (R Z5047 u14 14) u78 78) u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2151,Z5664,Z2151,Z2151⟩,⟨(R u57 Z3022 57),Z6460,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z597 u108 108),(R Z4366 u91 91),(R Z7676 u116 116),(R Z597 u108 108)⟩,⟨Z1574,(R Z5299 u117 117),Z1574,Z1574⟩,⟨(R u62 Z2360 62),(R Z5819 u117 117),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 Z3293 126),(R Z6712 u116 116),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z4809 u91 91) u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1744,(R (R Z5414 u90 90) u117 117),Z1744,Z1744⟩,⟨Z2560,Z6044,Z2560,Z2560⟩,⟨Z3517,(R Z6837 u116 116),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R (R Z6879 u108 108) u116 116),(R u65 Z19 65)⟩,⟨(R u20 Z878 20),Z4867,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R Z1790 u43 43),(R Z5441 u91 91),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2618,(R Z6096 u116 116),Z2618,Z2618⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z3801,(R Z7184 u108 108),(R (R Z294 u69 69) u78 78)⟩,⟨Z1108,(R (R Z4985 u14 14) u78 78),Z1108,Z1108⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5538 u117 117),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6358,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨Z470,(R (R Z4074 u14 14) u78 78),Z7513,Z470⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5211 u91 91),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 (R Z2241 u99 99) 107),Z5700,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z6542 u28 28) u99 99),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u7 Z713 7),Z4650,(R (R (R Z7750 u28 28) u99 99) u108 108),(R u7 Z713 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5335 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2429,Z5855,Z2429,Z2429⟩,⟨Z3339,(R Z6754 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3637,Z6898,(R u1 Z40 1)⟩,⟨Z935,(R (R Z4929 u14 14) u78 78),Z935,Z935⟩,⟨Z1871,(R Z5466 u91 91),Z1871,Z1871⟩,⟨(R u20 Z2675 20),Z6188,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 Z327 71),Z3858,(R Z7279 u108 108),(R u71 Z327 71)⟩,⟨(R u7 Z1137 7),(R (R Z5005 u14 14) u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z2074 104),Z5588,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u57 Z2948 57),(R Z6394 u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u107 Z532 107),(R (R Z4114 u14 14) u78 78),(R Z7568 u28 28),(R u107 Z532 107)⟩,⟨Z1447,Z5248,Z1447,Z1447⟩,⟨Z2299,(R Z5739 u117 117),Z2299,Z2299⟩,⟨(R u126 Z3200 126),(R Z6614 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4739 u14 14) u78 78),(R (R Z7799 u99 99) u108 108),(R u71 Z749 71)⟩,⟨Z1655,(R Z5362 u90 90),Z1655,Z1655⟩,⟨Z2455,Z5964,Z2455,Z2455⟩,⟨Z3390,(R Z6791 u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z88,Z3707,(R Z6978 u108 108),Z88⟩,⟨(R u20 Z989 20),(R (R (R Z4947 u14 14) u78 78) u90 90),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5494 u91 91),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2744,Z6264,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z363 71),Z3880,(R Z7416 u99 99),(R u71 Z363 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5032 u14 14) u78 78) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5636,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2964 121),(R Z6424 u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z575,(R Z4294 u90 90),(R Z7608 u108 108),Z575⟩,⟨Z1498,(R Z5273 u117 117),Z1498,Z1498⟩,⟨Z2334,Z5773,Z2334,Z2334⟩,⟨(R Z3233 u64 64),Z6662,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z794,(R Z4785 u90 90),Z794,Z794⟩,⟨Z1712,(R Z5396 u90 90),Z1712,Z1712⟩,⟨Z2507,(R Z6004 u99 99),Z2507,Z2507⟩,⟨Z3446,(R Z6814 u108 108),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3754,(R Z7072 u28 28),(R Z191 u84 84)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z4966 u14 14) u78 78),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1959,Z5516,Z1959,Z1959⟩,⟨Z2836,Z6318,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z418 65),Z4030,(R (R Z7472 u99 99) u116 116),(R u65 Z418 65)⟩,⟨(R u120 Z1228 120),(R (R (R Z5053 u14 14) u78 78) u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2161,(R Z5668 u117 117),Z2161,Z2161⟩,⟨(R u121 Z3045 121),Z6470,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z620 u14 14),Z4422,(R (R Z7693 u28 28) u108 108),(R Z620 u14 14)⟩,⟨Z1582,(R Z5308 u117 117),Z1582,Z1582⟩,⟨(R u126 Z2380 126),Z5826,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u126 Z3303 126),(R Z6721 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z840 65),Z4825,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1752,(R Z5420 u91 91),Z1752,Z1752⟩,⟨Z2576,Z6052,Z2576,Z2576⟩,⟨Z3524,(R (R Z6841 u28 28) u99 99),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3563,(R Z6852 u108 108),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),Z4842,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1757,(R Z5426 u91 91),Z1757,Z1757⟩,⟨Z2585,Z6066,Z2585,Z2585⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3762,(R Z7114 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,(R (R Z4972 u14 14) u78 78),Z1082,Z1082⟩,⟨(R u104 Z1966 104),Z5524,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z2849 u56 56),(R Z6334 u108 108),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4058 u14 14) u78 78) u90 90),(R Z7491 u28 28),(R u65 Z430 65)⟩,⟨(R u57 Z1244 57),(R Z5196 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2185 u108 108),Z5682,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6492,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z638,Z4514,(R (R Z7728 u108 108) u116 116),Z638⟩,⟨Z1595,(R (R Z5320 u90 90) u91 91),Z1595,Z1595⟩,⟨(R Z2396 u78 78),Z5837,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3318,Z6733,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3611,Z6886,(R u65 Z26 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4889,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1822,(R Z5447 u91 91),Z1822,Z1822⟩,⟨Z2635,(R Z6130 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z304 7),Z3809,(R Z7211 u108 108),(R u7 Z304 7)⟩,⟨Z1119,(R (R Z4991 u14 14) u78 78),Z1119,Z1119⟩,⟨(R u104 Z2058 104),Z5564,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u57 Z2936 57),Z6366,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4090 u14 14) u78 78),Z7521,(R Z490 u90 90)⟩,⟨Z1360,Z5222,Z1360,Z1360⟩,⟨Z2257,Z5711,Z2257,Z2257⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6560 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z722 7),Z4686,(R (R Z7757 u28 28) u116 116),(R u7 Z722 7)⟩,⟨Z1638,(R Z5345 u90 90),Z1638,Z1638⟩,⟨Z2435,Z5890,Z2435,Z2435⟩,⟨Z3355,(R Z6762 u116 116),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3647,(R Z6930 u116 116),(R u1 Z45 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z4935 u14 14) u78 78),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1879,(R Z5472 u91 91),Z1879,Z1879⟩,⟨(R u20 Z2686 20),(R Z6220 u108 108),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 Z332 71),Z3863,(R Z7322 u28 28),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),(R (R Z5011 u14 14) u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),Z5606,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2953 121),Z6404,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z550,Z4230,(R Z7584 u108 108),Z550⟩,⟨(R Z1470 u30 30),Z5256,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2310,(R Z5749 u117 117),Z2310,Z2310⟩,⟨(R u126 Z3205 126),Z6626,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z768,(R (R Z4745 u14 14) u78 78),(R (R Z7813 u108 108) u116 116),Z768⟩,⟨(R u1 Z1663 1),(R Z5371 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2477 u64 64),Z5978,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3420,Z6797,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3725,(R (R Z6999 u28 28) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1024,(R (R (R Z4953 u14 14) u78 78) u91 91),Z1024,Z1024⟩,⟨Z1933,(R Z5501 u91 91),Z1933,Z1933⟩,⟨(R u62 Z2781 62),Z6292,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z368 71),Z3885,(R Z7440 u108 108),(R u71 Z368 71)⟩,⟨(R u20 Z1187 20),(R (R (R Z5038 u14 14) u78 78) u117 117),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2138,(R Z5649 u117 117),Z2138,Z2138⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6440,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z584,(R Z4326 u91 91),(R Z7633 u28 28),Z584⟩,⟨(R (R Z1547 u78 78) u90 90),Z5287,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2345,(R Z5779 u117 117),Z2345,Z2345⟩,⟨Z3258,Z6672,Z3258,Z3258⟩⟩,⟨⟨(R Z807 u78 78),(R Z4793 u90 90),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1734,(R Z5402 u90 90),Z1734,Z1734⟩,⟨Z2530,(R Z6022 u116 116),Z2530,Z2530⟩,⟨Z3472,(R Z6825 u108 108),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3569,(R Z6861 u116 116),(R u1 Z12 1)⟩,⟨Z859,Z4848,Z859,Z859⟩,⟨Z1761,(R Z5431 u91 91),Z1761,Z1761⟩,⟨(R Z2607 u116 116),(R Z6074 u99 99),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R Z269 u14 14),Z3776,(R (R Z7133 u28 28) u108 108),(R Z269 u14 14)⟩,⟨(R Z1098 u30 30),(R (R Z4977 u14 14) u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1990 7),(R Z5528 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2858 120),(R Z6344 u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z450,(R (R (R Z4063 u14 14) u78 78) u91 91),(R Z7499 u116 116),Z450⟩,⟨(R u121 Z1279 121),(R Z5202 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2228 107),(R Z5689 u117 117),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6512,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z4562,(R (R Z7737 u28 28) u108 108),(R (R Z647 u69 69) u78 78)⟩,⟨Z1603,(R (R Z5325 u90 90) u91 91),Z1603,Z1603⟩,⟨Z2409,(R Z5843 u117 117),Z2409,Z2409⟩,⟨Z3323,(R Z6744 u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3616,Z6890,(R u65 Z33 65)⟩,⟨(R Z915 u90 90),(R (R (R Z4921 u14 14) u78 78) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1832,(R Z5452 u91 91),Z1832,Z1832⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6162 u116 116),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3825,(R Z7244 u108 108),(R u7 Z315 7)⟩,⟨Z1125,(R (R Z4996 u14 14) u78 78),Z1125,Z1125⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5575,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u57 Z2941 57),(R Z6374 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z514,(R (R Z4098 u14 14) u78 78),(R (R Z7529 u28 28) u116 116),Z514⟩,⟨Z1439,(R Z5231 u117 117),Z1439,Z1439⟩,⟨Z2261,Z5716,Z2261,Z2261⟩,⟨(R u62 Z3181 62),Z6580,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z736 71),Z4706,(R (R Z7768 u28 28) u116 116),(R u71 Z736 71)⟩,⟨Z1644,(R Z5352 u90 90),Z1644,Z1644⟩,⟨(R u107 Z2440 107),Z5918,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3375,(R Z6772 u99 99),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3661,Z6953,(R u65 Z65 65)⟩,⟨(R u20 Z974 20),(R (R (R Z4939 u14 14) u78 78) u90 90),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1894,(R (R Z5484 u91 91) u117 117),Z1894,Z1894⟩,⟨Z2726,Z6236,Z2726,Z2726⟩⟩,⟨⟨(R u7 Z336 7),Z3873,(R (R Z7360 u28 28) u116 116),(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),(R (R Z5016 u14 14) u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2102 57),Z5612,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2957 121),(R Z6410 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z557,(R Z4270 u90 90),(R (R Z7590 u28 28) u99 99),Z557⟩,⟨Z1481,Z5262,Z1481,Z1481⟩,⟨Z2319,Z5763,Z2319,Z2319⟩,⟨(R u126 Z3209 126),(R (R Z6640 u99 99) u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z4750 u14 14) u78 78),(R (R (R Z7828 u99 99) u108 108) u116 116),(R Z779 u14 14)⟩,⟨(R u1 Z1678 1),(R Z5376 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u104 Z2482 104),Z5988,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3427,(R Z6804 u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3733,(R Z7031 u108 108),(R u20 Z157 20)⟩,⟨Z1049,(R (R (R Z4958 u14 14) u78 78) u91 91),Z1049,Z1049⟩,⟨(R Z1945 u40 40),(R Z5508 u91 91),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6302,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3986 u90 90),(R (R Z7446 u28 28) u99 99),(R u1 Z389 1)⟩,⟨(R Z1206 u56 56),(R (R (R Z5043 u14 14) u78 78) u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2145,Z5657,Z2145,Z2145⟩,⟨Z3018,Z6448,Z3018,Z3018⟩⟩,⟨⟨(R Z594 u108 108),(R Z4347 u91 91),(R (R Z7650 u28 28) u116 116),(R Z594 u108 108)⟩,⟨Z1560,(R Z5294 u117 117),Z1560,Z1560⟩,⟨(R u62 Z2351 62),(R Z5785 u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3263,(R Z6704 u116 116),Z3263,Z3263⟩⟩,⟨⟨Z811,(R Z4799 u91 91),Z811,Z811⟩,⟨Z1740,(R Z5407 u90 90),Z1740,Z1740⟩,⟨(R u121 Z2547 121),Z6038,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3505,(R Z6832 u99 99),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3575,(R Z6870 u108 108),(R u1 Z16 1)⟩,⟨Z873,Z4863,Z873,Z873⟩,⟨(R Z1787 u43 43),(R Z5437 u91 91),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2612 u116 116),Z6090,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z285,Z3783,(R (R Z7156 u99 99) u116 116),Z285⟩,⟨Z1104,(R (R Z4981 u14 14) u78 78),Z1104,Z1104⟩,⟨(R u7 Z1996 7),Z5534,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2877 u117 117),Z6352,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4069 u14 14) u78 78),Z7506,(R Z462 u14 14)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5207 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z5694 u117 117),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R Z3119 u116 116),(R Z6534 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z705,Z4582,(R (R Z7741 u28 28) u99 99),Z705⟩,⟨Z1614,(R Z5330 u90 90),Z1614,Z1614⟩,⟨(R Z2426 u43 43),(R Z5849 u117 117),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3331,Z6750,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,(R Z6894 u99 99),(R u1 Z37 1)⟩,⟨(R u20 Z922 20),(R (R Z4925 u14 14) u78 78),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1844 u40 40),(R Z5458 u91 91),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2669,Z6176,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z320 71),Z3837,(R (R Z7255 u28 28) u116 116),(R u71 Z320 71)⟩,⟨Z1129,(R (R Z5001 u14 14) u78 78),Z1129,Z1129⟩,⟨(R u104 Z2071 104),(R Z5582 u117 117),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z2945 57),(R Z6386 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z520,(R (R (R Z4105 u14 14) u78 78) u117 117),(R Z7561 u108 108),Z520⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),Z5241,(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R Z2267 u43 43),(R Z5734 u117 117),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R u126 Z3197 126),Z6600,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4736 u14 14) u78 78) u91 91),(R Z7783 u108 108),(R u71 Z745 71)⟩,⟨Z1651,(R Z5357 u90 90),Z1651,Z1651⟩,⟨(R u107 Z2446 107),Z5956,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3385,Z6782,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3675,(R Z6967 u108 108),(R u65 Z69 65)⟩,⟨(R u20 Z982 20),(R (R (R Z4944 u14 14) u78 78) u90 90),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1919 u69 69),(R (R Z5490 u91 91) u117 117),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2740,Z6252,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z342 7),Z3877,(R Z7407 u108 108),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),(R (R Z5029 u14 14) u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),Z5630,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2961 121),Z6418,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4283 u90 90),(R (R Z7595 u28 28) u116 116),(R Z569 u28 28)⟩,⟨Z1495,Z5270,Z1495,Z1495⟩,⟨Z2326,Z5769,Z2326,Z2326⟩,⟨Z3229,(R Z6650 u99 99),Z3229,Z3229⟩⟩,⟨⟨(R Z784 u14 14),Z4774,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R u65 Z1703 65),(R Z5381 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u104 Z2495 104),Z5998,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3441,(R Z6808 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3739,(R Z7043 u28 28),(R Z188 u84 84)⟩,⟨(R Z1070 u69 69),(R (R (R (R Z4962 u14 14) u78 78) u91 91) u117 117),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u104 Z1951 104),Z5513,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 Z2816 126),(R Z6311 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4010,(R Z7457 u108 108),(R u1 Z398 1)⟩,⟨Z1222,(R (R Z5049 u14 14) u78 78),Z1222,Z1222⟩,⟨Z2154,Z5665,Z2154,Z2154⟩,⟨(R u57 Z3029 57),Z6462,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z598 u108 108),Z4369,(R Z7682 u108 108),(R Z598 u108 108)⟩,⟨Z1577,Z5301,Z1577,Z1577⟩,⟨(R u62 Z2362 62),Z5821,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u126 Z3294 126),Z6713,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4811 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1746,(R Z5417 u90 90),Z1746,Z1746⟩,⟨Z2567,Z6046,Z2567,Z2567⟩,⟨Z3519,Z6838,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R Z6881 u116 116),(R u65 Z21 65)⟩,⟨(R u20 Z879 20),Z4881,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1791 u43 43),(R Z5442 u91 91),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2619,Z6098,Z2619,Z2619⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z3803,(R Z7192 u28 28),(R (R Z295 u69 69) u78 78)⟩,⟨Z1110,(R (R Z4986 u14 14) u78 78),Z1110,Z1110⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5540,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u120 (R u104 Z2920 104) 120),Z6360,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩⟩,⟨⟨Z481,(R (R Z4081 u14 14) u78 78),(R Z7515 u99 99),Z481⟩,⟨Z1352,(R Z5214 u91 91),Z1352,Z1352⟩,⟨Z2253,Z5701,Z2253,Z2253⟩,⟨Z3124,(R Z6546 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R u7 Z714 7),Z4654,(R (R Z7751 u28 28) u99 99),(R u7 Z714 7)⟩,⟨Z1633,(R (R Z5336 u90 90) u117 117),Z1633,Z1633⟩,⟨Z2430,(R Z5858 u117 117),Z2430,Z2430⟩,⟨Z3341,Z6755,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,(R Z6899 u116 116),(R u1 Z41 1)⟩,⟨Z943,(R (R Z4930 u14 14) u78 78),Z943,Z943⟩,⟨Z1873,(R Z5467 u91 91),Z1873,Z1873⟩,⟨(R u20 Z2676 20),Z6192,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u71 Z328 71),Z3859,(R (R Z7288 u108 108) u116 116),(R u71 Z328 71)⟩,⟨(R u7 Z1139 7),(R (R Z5006 u14 14) u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5591,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u121 Z2949 121),(R Z6396 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4115 u14 14) u78 78),(R Z7576 u116 116),(R Z540 u91 91)⟩,⟨Z1459,Z5250,Z1459,Z1459⟩,⟨Z2300,Z5741,Z2300,Z2300⟩,⟨(R u126 Z3201 126),Z6618,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4740 u14 14) u78 78),(R Z7800 u99 99),(R u71 Z751 71)⟩,⟨Z1656,(R Z5363 u90 90),Z1656,Z1656⟩,⟨Z2458,Z5968,Z2458,Z2458⟩,⟨Z3412,Z6793,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3708,(R Z6982 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R (R Z1923 u69 69) u117 117),(R (R Z5495 u91 91) u117 117),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2745,(R Z6268 u99 99),Z2745,Z2745⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z3881,(R Z7419 u108 108),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1175 71),(R (R Z5034 u14 14) u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5638,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z2965,Z6426,Z2965,Z2965⟩⟩,⟨⟨Z577,(R Z4306 u90 90),(R (R Z7614 u99 99) u108 108),Z577⟩,⟨Z1499,Z5275,Z1499,Z1499⟩,⟨Z2336,Z5774,Z2336,Z2336⟩,⟨(R Z3234 u64 64),Z6664,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z801,(R Z4787 u90 90),Z801,Z801⟩,⟨Z1723,(R Z5397 u90 90),Z1723,Z1723⟩,⟨(R u57 Z2509 57),Z6008,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3447,(R Z6816 u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),Z3756,Z7076,(R Z192 u84 84)⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R Z4967 u14 14) u78 78),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u104 Z1961 104),(R Z5517 u117 117),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2837,Z6320,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z421 65),Z4042,(R Z7475 u108 108),(R u65 Z421 65)⟩,⟨(R Z1229 u84 84),(R (R Z5056 u14 14) u78 78),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2162,Z5670,Z2162,Z2162⟩,⟨(R u121 Z3046 121),Z6472,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z621 u14 14),Z4474,(R (R Z7695 u28 28) u116 116),(R Z621 u14 14)⟩,⟨Z1583,(R Z5309 u117 117),Z1583,Z1583⟩,⟨(R u126 Z2382 126),Z5827,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6724 u99 99),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u65 Z843 65),Z4826,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1753,(R Z5421 u91 91),Z1753,Z1753⟩,⟨Z2579,Z6054,Z2579,Z2579⟩,⟨Z3525,(R Z6842 u28 28),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3564,(R Z6854 u116 116),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),Z4843,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1758,(R (R Z5427 u91 91) u117 117),Z1758,Z1758⟩,⟨Z2586,Z6068,Z2586,Z2586⟩⟩,⟨⟨Z247,Z3763,(R Z7124 u108 108),Z247⟩,⟨Z1088,(R (R Z4973 u14 14) u78 78),Z1088,Z1088⟩,⟨Z1968,Z5525,Z1968,Z1968⟩,⟨(R Z2850 u56 56),(R Z6336 u108 108),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4059 u14 14) u78 78) u90 90),(R Z7494 u99 99),(R u65 Z431 65)⟩,⟨(R u57 Z1245 57),(R Z5197 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2186 u108 108),(R Z5683 u117 117),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3071,(R Z6496 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z641,Z4530,(R Z7732 u116 116),Z641⟩,⟨(R Z1600 u91 91),(R (R Z5321 u90 90) u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2401,Z5838,Z2401,Z2401⟩,⟨Z3319,(R Z6738 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3613,Z6887,(R u65 Z27 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4896,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1826,(R Z5448 u91 91),Z1826,Z1826⟩,⟨(R (R Z2660 u99 99) u116 116),Z6136,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z305 7),Z3818,(R Z7217 u28 28),(R u7 Z305 7)⟩,⟨Z1121,(R (R Z4992 u14 14) u78 78),Z1121,Z1121⟩,⟨(R u120 (R u104 Z2059 104) 120),Z5565,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u57 Z2938 57),Z6368,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4091 u14 14) u78 78),(R Z7522 u28 28),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1363 u28 28),Z5224,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2258,Z5712,Z2258,Z2258⟩,⟨(R u126 (R u121 Z3151 121) 126),(R (R Z6562 u28 28) u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4690,(R (R Z7763 u28 28) u108 108),(R u7 Z723 7)⟩,⟨Z1640,(R Z5346 u90 90),Z1640,Z1640⟩,⟨Z2437,Z5895,Z2437,Z2437⟩,⟨Z3359,Z6765,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3649,(R Z6936 u28 28),(R u65 Z62 65)⟩,⟨(R Z969 u91 91),(R (R Z4936 u14 14) u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1885,(R Z5481 u91 91),Z1885,Z1885⟩,⟨Z2720,Z6224,Z2720,Z2720⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3864,(R Z7351 u116 116),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5013 u14 14) u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2091 57),Z5609,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2954 121),Z6406,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z551,Z4234,(R Z7586 u116 116),Z551⟩,⟨(R Z1472 u30 30),Z5257,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2313,Z5752,Z2313,Z2313⟩,⟨(R u126 Z3206 126),Z6628,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z775,(R (R Z4746 u14 14) u78 78),(R Z7815 u116 116),Z775⟩,⟨(R u1 Z1666 1),(R Z5372 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2478 u40 40) u64 64),Z5980,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3422,(R Z6799 u99 99),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3727,(R Z7005 u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,(R (R (R Z4954 u14 14) u78 78) u91 91),Z1032,Z1032⟩,⟨Z1934,(R Z5502 u91 91),Z1934,Z1934⟩,⟨(R u62 Z2789 62),Z6294,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z3886,(R Z7442 u116 116),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u20 Z1193 20),(R (R Z5040 u14 14) u78 78),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2140,Z5652,Z2140,Z2140⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6442 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z586,(R Z4339 u91 91),(R Z7636 u99 99),Z586⟩,⟨Z1553,(R Z5288 u117 117),Z1553,Z1553⟩,⟨Z2346,Z5781,Z2346,Z2346⟩,⟨Z3259,(R (R Z6694 u108 108) u116 116),Z3259,Z3259⟩⟩,⟨⟨(R Z808 u78 78),(R Z4794 u90 90),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1735,(R Z5403 u90 90),Z1735,Z1735⟩,⟨(R u121 Z2535 121),(R Z6024 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3473,(R Z6827 u116 116),Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3570,(R (R Z6865 u99 99) u108 108),(R u1 Z13 1)⟩,⟨Z864,Z4849,Z864,Z864⟩,⟨Z1762,(R Z5433 u91 91),Z1762,Z1762⟩,⟨(R Z2608 u116 116),(R Z6076 u99 99),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z270,Z3778,(R (R Z7135 u28 28) u116 116),Z270⟩,⟨(R Z1101 u30 30),(R (R Z4978 u14 14) u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1992 7),Z5530,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2859 120),Z6346,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z456,(R (R Z4065 u14 14) u78 78),(R Z7502 u28 28),Z456⟩,⟨(R u121 Z1280 121),(R Z5203 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2234 107),Z5691,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6524,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z649 u69 69) u78 78),Z4566,(R Z7738 u28 28),(R (R Z649 u69 69) u78 78)⟩,⟨(R Z1604 u91 91),(R (R Z5326 u90 90) u91 91),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2415,Z5845,Z2415,Z2415⟩,⟨Z3325,(R Z6746 u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3618,(R Z6891 u28 28),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z4922 u14 14) u78 78) u91 91),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1833,(R Z5453 u91 91),Z1833,Z1833⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z6164 u116 116),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z316 7),Z3830,(R Z7246 u116 116),(R u7 Z316 7)⟩,⟨Z1126,(R (R Z4997 u14 14) u78 78),Z1126,Z1126⟩,⟨(R u104 Z2067 104),Z5576,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u57 Z2942 57),(R Z6376 u99 99),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4099 u14 14) u78 78),(R Z7530 u28 28),(R Z515 u43 43)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),Z5233,(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2262,Z5726,Z2262,Z2262⟩,⟨(R u62 Z3191 62),(R Z6588 u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z739 71),Z4730,(R Z7772 u108 108),(R u71 Z739 71)⟩,⟨Z1646,(R Z5353 u90 90),Z1646,Z1646⟩,⟨Z2441,Z5930,Z2441,Z2441⟩,⟨Z3376,(R Z6775 u108 108),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3663,(R Z6955 u108 108),(R u65 Z66 65)⟩,⟨(R u20 Z976 20),(R (R (R Z4940 u14 14) u78 78) u90 90),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1897,(R Z5487 u91 91),Z1897,Z1897⟩,⟨Z2731,Z6240,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z337 7),Z3874,(R Z7375 u116 116),(R u7 Z337 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5017 u14 14) u78 78) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2105 u43 43),(R Z5613 u117 117),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u121 Z2958 121),(R Z6411 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z559,(R Z4274 u90 90),(R Z7591 u28 28),Z559⟩,⟨Z1484,(R Z5264 u117 117),Z1484,Z1484⟩,⟨Z2320,Z5766,Z2320,Z2320⟩,⟨(R u126 Z3210 126),(R Z6644 u99 99),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R Z780 u14 14),(R Z4769 u91 91),(R (R Z7838 u108 108) u116 116),(R Z780 u14 14)⟩,⟨(R u65 Z1692 65),(R Z5377 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u104 Z2488 104),(R Z5990 u28 28),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3428,Z6805,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3735,(R (R Z7032 u108 108) u116 116),(R u20 Z161 20)⟩,⟨Z1051,(R (R (R Z4959 u14 14) u78 78) u91 91),Z1051,Z1051⟩,⟨(R Z1948 u40 40),Z5509,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6304,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z3990 u91 91),(R Z7447 u28 28),(R u1 Z392 1)⟩,⟨Z1210,(R (R Z5045 u14 14) u78 78),Z1210,Z1210⟩,⟨Z2147,(R Z5659 u117 117),Z2147,Z2147⟩,⟨(R u57 Z3019 57),Z6452,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z595 u108 108),(R Z4350 u91 91),(R Z7656 u108 108),(R Z595 u108 108)⟩,⟨Z1562,Z5296,Z1562,Z1562⟩,⟨(R u62 Z2354 62),Z5788,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3291 126),Z6708,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4800 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1741,(R Z5410 u90 90),Z1741,Z1741⟩,⟨(R u121 Z2548 121),Z6040,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3510,Z6833,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3578,(R Z6872 u116 116),(R u1 Z17 1)⟩,⟨(R u20 Z875 20),(R Z4864 u117 117),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1788,(R Z5438 u91 91),Z1788,Z1788⟩,⟨Z2613,Z6092,Z2613,Z2613⟩⟩,⟨⟨Z289,Z3784,(R Z7159 u108 108),Z289⟩,⟨Z1105,(R (R Z4983 u14 14) u78 78),Z1105,Z1105⟩,⟨(R u7 Z1997 7),Z5536,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 (R u104 Z2907 104) 120),Z6354,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩⟩,⟨⟨(R Z463 u14 14),(R (R Z4070 u14 14) u78 78),(R Z7508 u108 108),(R Z463 u14 14)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5208 u91 91),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R u107 (R Z2239 u99 99) 107) u108 108),Z5696,(R (R u107 (R Z2239 u99 99) 107) u108 108),(R (R u107 (R Z2239 u99 99) 107) u108 108)⟩,⟨(R Z3120 u108 108),(R Z6536 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u7 Z707 7),Z4630,(R (R Z7744 u28 28) u108 108),(R u7 Z707 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5333 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2427 u43 43),Z5852,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3333,Z6752,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,Z6895,(R u1 Z38 1)⟩,⟨(R u20 Z926 20),(R (R Z4926 u14 14) u78 78),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u104 Z1857 104),(R (R Z5460 u91 91) u117 117),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u20 Z2670 20),Z6180,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u71 Z321 71),Z3839,(R Z7261 u108 108),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),(R (R Z5002 u14 14) u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z5583 u117 117),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u57 Z2946 57),Z6390,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u107 Z523 107),(R (R (R Z4106 u14 14) u78 78) u117 117),(R (R Z7562 u108 108) u116 116),(R u107 Z523 107)⟩,⟨(R (R Z1445 u84 84) u91 91),Z5245,(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2268,Z5736,Z2268,Z2268⟩,⟨(R u126 Z3198 126),(R Z6602 u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4737 u14 14) u78 78),(R Z7791 u108 108),(R u71 Z746 71)⟩,⟨Z1653,(R Z5358 u90 90),Z1653,Z1653⟩,⟨Z2451,Z5958,Z2451,Z2451⟩,⟨Z3386,(R Z6783 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3677,(R Z6969 u116 116),(R u65 Z70 65)⟩,⟨(R u20 Z983 20),(R (R (R Z4945 u14 14) u78 78) u90 90),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z5492 u91 91),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2741,(R Z6256 u28 28),Z2741,Z2741⟩⟩,⟨⟨(R u71 Z361 71),Z3878,Z7412,(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),(R (R Z5030 u14 14) u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),Z5631,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2962 121),Z6420,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z573,(R Z4286 u90 90),(R Z7596 u28 28),Z573⟩,⟨Z1496,Z5271,Z1496,Z1496⟩,⟨Z2330,(R Z5770 u117 117),Z2330,Z2330⟩,⟨Z3231,(R Z6652 u99 99),Z3231,Z3231⟩⟩,⟨⟨Z790,Z4777,Z790,Z790⟩,⟨(R u65 Z1704 65),(R Z5390 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u104 Z2500 104),Z6000,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3443,(R Z6811 u99 99),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z189,Z3752,(R Z7049 u108 108),Z189⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R (R Z4964 u14 14) u78 78) u91 91),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u104 Z1952 104),Z5514,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u126 Z2818 126),(R Z6312 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4018,(R Z7464 u108 108),(R u1 Z405 1)⟩,⟨(R u120 Z1223 120),(R (R Z5050 u14 14) u78 78),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2157,Z5666,Z2157,Z2157⟩,⟨(R u57 Z3031 57),Z6464,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z599,Z4390,(R (R Z7683 u108 108) u116 116),Z599⟩,⟨Z1579,Z5302,Z1579,Z1579⟩,⟨(R u62 Z2365 62),Z5822,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6718,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4812 u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1749,(R Z5418 u91 91),Z1749,Z1749⟩,⟨Z2572,Z6048,Z2572,Z2572⟩,⟨Z3521,(R Z6839 u28 28),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,(R Z6883 u116 116),(R u65 Z22 65)⟩,⟨Z882,Z4883,Z882,Z882⟩,⟨Z1818,(R Z5443 u91 91),Z1818,Z1818⟩,⟨Z2620,Z6100,Z2620,Z2620⟩⟩,⟨⟨(R Z296 u69 69),Z3805,(R Z7198 u108 108),(R Z296 u69 69)⟩,⟨Z1113,(R (R (R Z4987 u14 14) u78 78) u117 117),Z1113,Z1113⟩,⟨(R u71 Z2018 71),Z5544,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 (R u104 Z2924 104) 120),(R Z6362 u28 28),(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4082 u14 14) u78 78),Z7516,(R (R Z487 u78 78) u90 90)⟩,⟨Z1353,(R Z5216 u91 91),Z1353,Z1353⟩,⟨Z2254,(R Z5703 u117 117),Z2254,Z2254⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6548 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z716 7),Z4666,(R (R (R Z7752 u28 28) u99 99) u116 116),(R u7 Z716 7)⟩,⟨Z1634,(R Z5338 u90 90),Z1634,Z1634⟩,⟨(R u107 Z2432 107),(R Z5859 u117 117),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3351,Z6756,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,Z6900,(R u1 Z42 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z4931 u14 14) u78 78),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1874,(R Z5468 u91 91),Z1874,Z1874⟩,⟨Z2680,Z6200,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z329 71),Z3860,(R Z7303 u108 108),(R u71 Z329 71)⟩,⟨(R u7 Z1141 7),(R (R Z5007 u14 14) u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5596,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u121 Z2950 121),Z6398,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z546,(R (R Z4118 u14 14) u78 78),(R Z7578 u28 28),Z546⟩,⟨Z1461,Z5251,Z1461,Z1461⟩,⟨Z2302,Z5742,Z2302,Z2302⟩,⟨(R u126 Z3202 126),Z6620,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z754,(R (R Z4741 u14 14) u78 78),(R (R Z7801 u99 99) u116 116),Z754⟩,⟨Z1657,(R Z5366 u90 90),Z1657,Z1657⟩,⟨Z2461,Z5972,Z2461,Z2461⟩,⟨Z3413,Z6794,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3710,(R Z6988 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R (R Z4950 u14 14) u78 78) u90 90),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1924,(R Z5497 u91 91),Z1924,Z1924⟩,⟨Z2772,Z6272,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z365 71),Z3882,(R Z7421 u116 116),(R u71 Z365 71)⟩,⟨Z1177,(R (R Z5035 u14 14) u78 78),Z1177,Z1177⟩,⟨(R u121 Z2126 121),Z5642,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6428,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z578,(R Z4310 u90 90),(R (R Z7616 u99 99) u116 116),Z578⟩,⟨(R u126 Z1530 126),Z5276,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2339,(R Z5775 u117 117),Z2339,Z2339⟩,⟨Z3247,(R Z6666 u116 116),Z3247,Z3247⟩⟩,⟨⟨Z803,(R Z4789 u90 90),Z803,Z803⟩,⟨Z1724,(R Z5398 u90 90),Z1724,Z1724⟩,⟨(R u57 Z2512 57),(R Z6014 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3469,Z6818,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3757,(R Z7078 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,(R (R Z4968 u14 14) u78 78),Z1076,Z1076⟩,⟨(R u104 Z1962 104),Z5519,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2839,(R Z6324 u99 99),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z422 65),Z4046,(R (R Z7484 u108 108) u116 116),(R u65 Z422 65)⟩,⟨Z1235,(R (R Z5193 u90 90) u91 91),Z1235,Z1235⟩,⟨Z2171,Z5671,Z2171,Z2171⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6480 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z623 u14 14),Z4490,(R Z7703 u116 116),(R Z623 u14 14)⟩,⟨Z1588,Z5312,Z1588,Z1588⟩,⟨(R u126 Z2386 126),(R Z5828 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6727 u108 108),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u65 Z845 65),Z4836,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1754,(R Z5423 u91 91),Z1754,Z1754⟩,⟨Z2581,Z6056,Z2581,Z2581⟩,⟨Z3531,(R (R Z6844 u28 28) u108 108),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3566,(R Z6856 u99 99),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R Z4845 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1759,(R Z5429 u91 91),Z1759,Z1759⟩,⟨Z2596,Z6070,Z2596,Z2596⟩⟩,⟨⟨Z266,Z3765,(R Z7128 u28 28),Z266⟩,⟨Z1089,(R (R Z4974 u14 14) u78 78),Z1089,Z1089⟩,⟨Z1975,Z5526,Z1975,Z1975⟩,⟨(R u120 Z2856 120),Z6340,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z436,(R (R (R Z4061 u14 14) u78 78) u91 91),Z7495,Z436⟩,⟨(R u57 Z1248 57),(R Z5198 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2187,Z5685,Z2187,Z2187⟩,⟨Z3079,Z6500,Z3079,Z3079⟩⟩,⟨⟨Z644,Z4534,(R (R Z7734 u28 28) u99 99),Z644⟩,⟨(R Z1601 u91 91),(R (R Z5322 u90 90) u91 91),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2403,(R Z5839 u117 117),Z2403,Z2403⟩,⟨Z3321,(R Z6741 u99 99),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3614,Z6888,(R u65 Z31 65)⟩,⟨(R Z913 u84 84),(R Z4899 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1827,(R Z5449 u91 91),Z1827,Z1827⟩,⟨(R Z2661 u116 116),(R Z6142 u99 99),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z306 7),Z3823,(R Z7234 u108 108),(R u7 Z306 7)⟩,⟨Z1123,(R (R Z4994 u14 14) u78 78),Z1123,Z1123⟩,⟨(R u104 Z2061 104),Z5572,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u57 Z2939 57),Z6370,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z4093 u14 14) u78 78),(R Z7525 u28 28),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1364 u28 28),Z5227,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2259,(R Z5713 u117 117),Z2259,Z2259⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6572,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4694 u117 117),(R (R (R Z7764 u28 28) u108 108) u116 116),(R u7 Z725 7)⟩,⟨Z1642,(R Z5347 u90 90),Z1642,Z1642⟩,⟨(R u107 Z2438 107),Z5902,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3372,Z6768,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3651,(R Z6942 u108 108),(R u65 Z63 65)⟩,⟨(R u20 Z971 20),(R (R (R (R Z4937 u14 14) u78 78) u90 90) u91 91),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1888,(R Z5482 u91 91),Z1888,Z1888⟩,⟨Z2722,(R Z6228 u116 116),Z2722,Z2722⟩⟩,⟨⟨Z334,Z3866,(R Z7353 u28 28),Z334⟩,⟨(R u7 Z1149 7),(R (R Z5014 u14 14) u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2093 57),Z5610,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2955 121),Z6408,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z553,(R (R Z4254 u90 90) u91 91),(R Z7588 u28 28),Z553⟩,⟨Z1476,Z5258,Z1476,Z1476⟩,⟨Z2316,Z5761,Z2316,Z2316⟩,⟨(R u126 Z3207 126),(R Z6632 u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z777,(R (R (R Z4747 u14 14) u78 78) u117 117),(R (R Z7821 u99 99) u116 116),Z777⟩,⟨(R u1 Z1668 1),(R Z5374 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2479 u40 40) u64 64),Z5984,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3424,Z6800,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3729,(R Z7023 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,(R (R (R Z4955 u14 14) u78 78) u91 91),Z1044,Z1044⟩,⟨Z1942,(R (R Z5504 u91 91) u117 117),Z1942,Z1942⟩,⟨(R u62 Z2790 62),Z6296,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z3895,(R Z7444 u28 28),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1196,(R (R Z5041 u14 14) u78 78),Z1196,Z1196⟩,⟨Z2141,Z5653,Z2141,Z2141⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6444 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z589,(R Z4342 u91 91),(R Z7639 u108 108),Z589⟩,⟨Z1554,Z5291,Z1554,Z1554⟩,⟨Z2347,Z5782,Z2347,Z2347⟩,⟨Z3260,(R (R Z6696 u108 108) u116 116),Z3260,Z3260⟩⟩,⟨⟨Z809,(R Z4797 u90 90),Z809,Z809⟩,⟨Z1736,(R (R Z5404 u90 90) u117 117),Z1736,Z1736⟩,⟨(R u121 Z2541 121),Z6028,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3501,(R Z6829 u28 28),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3572,(R (R Z6867 u99 99) u116 116),(R u1 Z14 1)⟩,⟨(R u20 Z866 20),Z4857,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1763,(R Z5435 u91 91),Z1763,Z1763⟩,⟨(R Z2610 u116 116),Z6078,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R Z271 u14 14),Z3780,(R Z7141 u108 108),(R Z271 u14 14)⟩,⟨(R Z1102 u30 30),(R (R Z4979 u14 14) u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1993 7),Z5531,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2860 120),Z6348,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z460,(R (R Z4066 u14 14) u78 78),Z7503,Z460⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5204 u90 90) u117 117),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R u107 (R Z2236 u99 99) 107) u108 108),Z5692,(R (R u107 (R Z2236 u99 99) 107) u108 108),(R (R u107 (R Z2236 u99 99) 107) u108 108)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6528 u116 116),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),Z4570,(R (R Z7739 u28 28) u116 116),(R (R Z650 u69 69) u78 78)⟩,⟨(R Z1605 u91 91),(R Z5327 u90 90),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2417,Z5846,Z2417,Z2417⟩,⟨Z3326,Z6748,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z35,Z3619,Z6892,Z35⟩,⟨Z917,(R (R Z4923 u14 14) u78 78),Z917,Z917⟩,⟨Z1834,(R Z5454 u91 91),Z1834,Z1834⟩,⟨(R Z2665 u99 99),Z6168,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u7 Z317 7),Z3833,(R Z7248 u28 28),(R u7 Z317 7)⟩,⟨Z1127,(R (R (R Z4998 u14 14) u78 78) u117 117),Z1127,Z1127⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z5577 u117 117),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u57 Z2943 57),Z6378,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4102 u14 14) u78 78),(R (R Z7550 u99 99) u116 116),(R Z518 u43 43)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5234,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2264 u43 43),Z5730,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6592,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4734 u14 14) u78 78),(R (R Z7778 u99 99) u108 108),(R u71 Z740 71)⟩,⟨Z1649,(R Z5355 u90 90),Z1649,Z1649⟩,⟨Z2443,Z5942,Z2443,Z2443⟩,⟨Z3382,(R Z6777 u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3668,Z6960,(R u65 Z67 65)⟩,⟨(R u20 Z977 20),(R (R (R Z4941 u14 14) u78 78) u90 90),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1899,(R Z5488 u91 91),Z1899,Z1899⟩,⟨Z2732,Z6244,Z2732,Z2732⟩⟩,⟨⟨(R u7 Z339 7),Z3875,(R (R Z7393 u108 108) u116 116),(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),(R (R Z5019 u14 14) u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5615,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2959 121),(R Z6412 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z561,(R Z4275 u90 90),(R (R Z7593 u28 28) u108 108),Z561⟩,⟨Z1485,Z5266,Z1485,Z1485⟩,⟨Z2323,Z5767,Z2323,Z2323⟩,⟨Z3211,(R (R Z6646 u99 99) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R Z782 u14 14),Z4772,(R (R Z7849 u108 108) u116 116),(R Z782 u14 14)⟩,⟨(R u65 Z1694 65),(R (R Z5378 u90 90) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u104 Z2489 104),(R Z5992 u28 28),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3430,Z6806,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z163,Z3737,(R Z7033 u108 108),Z163⟩,⟨Z1054,(R (R (R Z4960 u14 14) u78 78) u91 91),Z1054,Z1054⟩,⟨Z1949,Z5510,Z1949,Z1949⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6308,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u1 Z395 1),Z3994,(R (R Z7449 u28 28) u108 108),(R u1 Z395 1)⟩,⟨(R u120 Z1212 120),(R (R Z5046 u14 14) u78 78),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2149,Z5661,Z2149,Z2149⟩,⟨(R u57 Z3020 57),(R Z6456 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4362 u91 91),(R Z7674 u108 108),(R Z596 u108 108)⟩,⟨Z1566,Z5297,Z1566,Z1566⟩,⟨(R u62 Z2356 62),Z5817,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z6710 u116 116),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4801 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1743,(R (R Z5413 u90 90) u117 117),Z1743,Z1743⟩,⟨(R Z2556 u117 117),Z6042,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3512,(R Z6835 u108 108),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3579,(R Z6878 u108 108),(R u1 Z18 1)⟩,⟨(R u20 Z877 20),Z4866,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1789 u43 43),(R (R Z5439 u91 91) u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2614,(R Z6094 u116 116),Z2614,Z2614⟩⟩,⟨⟨Z292,Z3789,(R (R Z7168 u108 108) u116 116),Z292⟩,⟨Z1107,(R (R Z4984 u14 14) u78 78),Z1107,Z1107⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5537,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u120 (R u104 Z2912 104) 120),Z6356,(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩⟩,⟨⟨Z464,(R (R Z4071 u14 14) u78 78),(R Z7512 u28 28),Z464⟩,⟨(R Z1312 u28 28),(R Z5210 u91 91),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R u107 (R Z2240 u99 99) 107) u108 108),(R Z5698 u117 117),(R (R u107 (R Z2240 u99 99) 107) u108 108),(R (R u107 (R Z2240 u99 99) 107) u108 108)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6538 u28 28),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u7 Z710 7),Z4646,(R (R Z7746 u28 28) u116 116),(R u7 Z710 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5334 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2428 107),(R Z5853 u117 117),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3337,Z6753,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,(R Z6897 u108 108),(R u1 Z39 1)⟩,⟨Z928,(R (R Z4927 u14 14) u78 78),Z928,Z928⟩,⟨(R (R (R Z1868 u99 99) u108 108) u116 116),(R Z5462 u91 91),(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116)⟩,⟨Z2674,Z6184,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z322 71),Z3854,(R (R Z7276 u99 99) u116 116),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),(R (R Z5004 u14 14) u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5586,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u57 Z2947 57),Z6392,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u107 Z526 107),(R (R (R Z4107 u14 14) u78 78) u117 117),(R Z7566 u116 116),(R u107 Z526 107)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5247,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2295,Z5738,Z2295,Z2295⟩,⟨(R u126 Z3199 126),(R Z6604 u99 99),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4738 u14 14) u78 78),(R (R Z7792 u108 108) u116 116),(R u71 Z748 71)⟩,⟨Z1654,(R Z5361 u90 90),Z1654,Z1654⟩,⟨Z2454,Z5962,Z2454,Z2454⟩,⟨Z3388,(R Z6789 u108 108),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3703,(R Z6972 u28 28),(R u65 Z71 65)⟩,⟨(R u20 Z986 20),(R (R (R Z4946 u14 14) u78 78) u90 90),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z5493 u91 91),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨Z2743,Z6260,Z2743,Z2743⟩⟩,⟨⟨(R u71 Z362 71),Z3879,(R Z7413 u28 28),(R u71 Z362 71)⟩,⟨(R u71 Z1172 71),(R (R Z5031 u14 14) u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5632,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2963 121),(R Z6422 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z574,(R Z4290 u90 90),(R Z7603 u116 116),Z574⟩,⟨Z1497,Z5272,Z1497,Z1497⟩,⟨Z2332,Z5772,Z2332,Z2332⟩,⟨(R Z3232 u64 64),(R Z6660 u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z791,Z4782,Z791,Z791⟩,⟨(R Z1706 u99 99),(R Z5395 u90 90),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2503 u108 108),(R Z6002 u99 99),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3445,Z6812,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3753,(R Z7064 u108 108),(R Z190 u84 84)⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R (R Z4965 u14 14) u78 78) u91 91),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u104 Z1954 104),Z5515,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2825,Z6316,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z415 65),Z4026,(R (R Z7470 u99 99) u108 108),(R u65 Z415 65)⟩,⟨(R u120 Z1224 120),(R (R (R Z5052 u14 14) u78 78) u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2159,Z5667,Z2159,Z2159⟩,⟨(R u57 Z3033 57),(R Z6468 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z615,Z4418,(R Z7688 u28 28),Z615⟩,⟨Z1581,(R Z5303 u117 117),Z1581,Z1581⟩,⟨(R u126 Z2377 126),(R Z5824 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3302 126),Z6720,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z827 1),Z4813,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1750,(R Z5419 u91 91),Z1750,Z1750⟩,⟨Z2573,Z6050,Z2573,Z2573⟩,⟨Z3522,(R Z6840 u28 28),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,Z6884,(R u65 Z23 65)⟩,⟨Z897,Z4884,Z897,Z897⟩,⟨Z1820,(R Z5444 u91 91),Z1820,Z1820⟩,⟨Z2623,Z6114,Z2623,Z2623⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z3806,Z7203,(R (R Z297 u69 69) u78 78)⟩,⟨Z1114,(R (R Z4989 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u71 Z2019 71),Z5561,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 (R Z2926 u116 116) 120),(R Z6363 u28 28),(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4083 u14 14) u78 78),(R Z7518 u108 108),(R Z488 u78 78)⟩,⟨Z1358,(R (R Z5218 u91 91) u117 117),Z1358,Z1358⟩,⟨Z2255,Z5707,Z2255,Z2255⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z6554 u28 28) u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z719 7),Z4670,(R (R Z7753 u28 28) u99 99),(R u7 Z719 7)⟩,⟨Z1635,(R Z5342 u90 90),Z1635,Z1635⟩,⟨(R u107 Z2433 107),Z5862,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3352,(R Z6757 u99 99),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,(R Z6913 u108 108),(R u1 Z43 1)⟩,⟨(R Z966 u84 84),(R (R Z4932 u14 14) u78 78),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1876,(R (R Z5469 u91 91) u117 117),Z1876,Z1876⟩,⟨(R u20 Z2681 20),(R Z6208 u99 99),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u71 Z330 71),Z3861,Z7308,(R u71 Z330 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5008 u14 14) u78 78) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 Z2078 104),Z5597,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u121 Z2951 121),Z6400,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z547,(R (R Z4119 u14 14) u78 78),(R Z7581 u99 99),Z547⟩,⟨Z1464,Z5252,Z1464,Z1464⟩,⟨Z2304,(R Z5743 u117 117),Z2304,Z2304⟩,⟨(R u126 Z3203 126),(R Z6622 u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z758,(R (R Z4743 u14 14) u78 78),(R Z7806 u116 116),Z758⟩,⟨Z1658,(R Z5367 u90 90),Z1658,Z1658⟩,⟨Z2467,Z5974,Z2467,Z2467⟩,⟨Z3415,Z6795,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3713,(R Z6990 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R (R Z4951 u14 14) u78 78) u90 90),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1930,(R Z5498 u91 91),Z1930,Z1930⟩,⟨(R u62 Z2777 62),Z6284,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z366 71),Z3883,(R Z7430 u108 108),(R u71 Z366 71)⟩,⟨Z1182,(R (R Z5036 u14 14) u78 78),Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z5646,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6434 u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z580,(R Z4311 u90 90),Z7620,Z580⟩,⟨(R u126 Z1535 126),Z5285,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2342,Z5777,Z2342,Z2342⟩,⟨Z3256,(R Z6668 u116 116),Z3256,Z3256⟩⟩,⟨⟨(R Z805 u78 78),(R Z4791 u90 90),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1726,(R (R Z5399 u90 90) u117 117),Z1726,Z1726⟩,⟨(R u57 Z2518 57),(R Z6016 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3470,(R Z6819 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3759,(R Z7091 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,(R (R Z4969 u14 14) u78 78),Z1077,Z1077⟩,⟨(R u104 Z1963 104),Z5520,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2840,Z6326,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4054 u14 14) u78 78),Z7489,(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R Z5194 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2180,Z5680,Z2180,Z2180⟩,⟨(R u121 Z3055 121),Z6484,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z625,Z4494,(R (R Z7714 u99 99) u108 108),Z625⟩,⟨Z1589,(R (R Z5315 u90 90) u91 91),Z1589,Z1589⟩,⟨(R u126 Z2388 126),Z5831,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u126 Z3306 126),(R Z6729 u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z847 65),Z4837,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1755,(R Z5424 u91 91),Z1755,Z1755⟩,⟨Z2582,Z6060,Z2582,Z2582⟩,⟨Z3534,(R (R Z6846 u28 28) u116 116),Z3534,Z3534⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39601 ok39601)
