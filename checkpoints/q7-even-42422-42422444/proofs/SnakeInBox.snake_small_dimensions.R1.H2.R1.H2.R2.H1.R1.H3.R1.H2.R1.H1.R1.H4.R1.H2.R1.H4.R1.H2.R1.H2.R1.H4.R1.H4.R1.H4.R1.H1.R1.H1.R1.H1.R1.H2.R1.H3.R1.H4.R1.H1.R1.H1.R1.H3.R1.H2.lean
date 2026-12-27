import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s26472 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8486511163792654336024) (lf 90117) (lf 90117)) (node (lf 90067113590792198824411146) (lf 134700912541728) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1695823) (lf 3178765)) (node (node (lf 5167751181) (lf 12214681654) (lf 5167751181) (lf 5167751181)) (node (lf 12953460911) (lf 6124985639985762959368) (lf 12953460911) (lf 12953460911)) (lf 6510321749) (lf 3211591)) (node (node (lf 954846693886673028) (lf 8412616117599299239990) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35738356211759) (lf 855785093665898508) (lf 35738356211759) (lf 35738356211759)) (lf 16577847527) (lf 3449251)) (node (node (lf 53330676293657) (lf 8412724220483030745172) (lf 53330676293657) (lf 53330676293657)) (node (lf 8412670172896167502018) (lf 855785095410728998) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 2007267) (lf 105562445430848))) (node (node (node (lf 1597603) (lf 14227767336) (lf 1597603) (lf 1597603)) (node (lf 59926672416805) (lf 134702523793446) (lf 59926672416805) (lf 59926672416805)) (lf 16040845519) (lf 3277083)) (node (node (lf 81605370723245044590002182) (lf 125357211287616) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1396180759832092722) (lf 828759097586614280) (lf 1396180759832092722) (lf 1396180759832092722)) (lf 1576329145188204574) (lf 3244369)) (node (node (lf 10330573015638421438472) (lf 1026920779055136822) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 35738356162593) (lf 738671708655091732) (lf 35738356162593) (lf 35738356162593)) (lf 2040009) (lf 3441023)) (node (node (lf 11208532131) (lf 1103473177297993736) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177416278210) (lf 104465953390654) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 8523800679) (lf 9329164394))) (node (node (node (lf 13221601413) (lf 100067101294636) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488437388) (lf 1103489672657010736) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 121510330671253) (lf 3309863)) (node (node (lf 5435957261) (lf 126457528238156) (lf 5435957261) (lf 5435957261)) (node (lf 136901614297241) (lf 74772696924168) (lf 136901614297241) (lf 136901614297241)) (lf 15101313244) (lf 3342687)) (node (node (lf 837756402512576650) (lf 9150503900445091135552) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 869299194036617376) (lf 828755800259641370) (lf 869299194036617376) (lf 869299194036617376)) (lf 7315497005) (lf 819749699509993516)) (node (node (lf 94569074278532) (lf 1103475376589717516) (lf 94569074278532) (lf 94569074278532)) (lf 13490512009) (lf 1007723) (lf 136349643374616))) (node (node (node (lf 110511187435657) (lf 900814490588217388) (lf 110511187435657) (lf 110511187435657)) (node (lf 11745452199) (lf 1103490773510832196) (lf 11745452199) (lf 11745452199)) (lf 66526963769417) (lf 3522871)) (node (node (lf 1220755) (lf 15301689444) (lf 1220755) (lf 1220755)) (node (lf 105015911276715) (lf 8781316788803793485836) (lf 105015911276715) (lf 105015911276715)) (lf 13134604257418382426180) (lf 3359083)) (node (node (lf 6375858207) (lf 8412724213885960978504) (lf 6375858207) (lf 6375858207)) (node (lf 55530505183301) (lf 747687704002871332) (lf 55530505183301) (lf 55530505183301)) (lf 1958065) (lf 1138794)) (node (node (lf 126455515504802) (lf 1103489670777962516) (lf 126455515504802) (lf 126455515504802)) (lf 100344827939109294114947140) (lf 14093884496544365527102) (lf 864774698452910104)))) (node (node (node (node (lf 548875) (lf 1116976278928293912) (lf 548875) (lf 548875)) (node (lf 102815948431523) (lf 1103478676735262756) (lf 102815948431523) (lf 102815948431523)) (lf 7449747535) (lf 3162383)) (node (node (lf 112711552868493) (lf 109963645616186) (lf 112711552868493) (lf 112711552868493)) (node (lf 12953460881) (lf 828750301493461000) (lf 12953460881) (lf 12953460881)) (lf 761941) (lf 3342663)) (node (node (lf 1253523) (lf 8265060179407863906358) (lf 1253523) (lf 1253523)) (node (lf 96111964126363120197550110) (lf 7010456383720266088468) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 16577781927) (lf 3187075)) (node (node (lf 106113677861009) (lf 1008922873220038740) (lf 106113677861009) (lf 106113677861009)) (node (lf 8412670172895966150788) (lf 101166210482214) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1859763) (lf 1026932871938015243))) (node (node (node (lf 1409359877) (lf 868392) (lf 1409359877) (lf 1409359877)) (node (lf 103915728511147) (lf 134701315129382) (lf 103915728511147) (lf 103915728511147)) (lf 53331750363153) (lf 3440925)) (node (node (lf 1695889) (lf 12885934144) (lf 1695889) (lf 1695889)) (node (lf 105015777091751) (lf 909828288926007304) (lf 105015777091751) (lf 105015777091751)) (lf 15101321423) (lf 3391829)) (node (node (lf 10805780617) (lf 9150449853951027707962) (lf 10805780617) (lf 10805780617)) (node (lf 175926222913568) (lf 765693306419363860) (lf 175926222913568) (lf 175926222913568)) (lf 61030076604459) (lf 83565568262155)) (node (node (lf 11476983971) (lf 1103486371437723656) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 12348751952) (lf 40136939708425) (lf 40136939708425)) (lf 2040055) (lf 1008889885857480728))) (node (node (node (lf 73735) (lf 112161729380396) (lf 73735) (lf 73735)) (node (lf 4228259887) (lf 134701986283568) (lf 4228259887) (lf 4228259887)) (lf 1098999269653250196) (lf 3162411)) (node (node (lf 3288604689) (lf 123159530176596) (lf 3288604689) (lf 3288604689)) (node (lf 136351858475160) (lf 6051198665889813790732) (lf 136351858475160) (lf 136351858475160)) (lf 15101296800) (lf 3514795)) (node (node (lf 2214764557) (lf 1008911876761583680) (lf 2214764557) (lf 2214764557)) (node (lf 5033730115) (lf 828753601639006240) (lf 5033730115) (lf 5033730115)) (lf 15906676941) (lf 12214951990)) (node (node (lf 1026915284114751620) (lf 1103490769752735756) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 12175202411205714526218) (lf 1711434936395595868) (lf 7379517368183718068248))) (node (node (node (lf 109961364447364) (lf 8265096202707324796972) (lf 109961364447364) (lf 109961364447364)) (node (lf 16040452263) (lf 1103512763743715396) (lf 16040452263) (lf 16040452263)) (lf 12691792317210304249880) (lf 3522875)) (node (node (lf 1466515) (lf 136354877866086) (lf 1466515) (lf 1466515)) (node (lf 855787295844221098) (lf 7453178237092054122508) (lf 855787295844221098) (lf 855787295844221098)) (lf 15369789637) (lf 3506539)) (node (node (lf 14966595743) (lf 8486529204579442917448) (lf 14966595743) (lf 14966595743)) (node (lf 97926681079912863791333380) (lf 891813892295540772) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 958515) (lf 1032203)) (node (node (lf 26940786663461) (lf 1103503964429336596) (lf 26940786663461) (lf 26940786663461)) (lf 130305886871749) (lf 3252619) (lf 8265042148516679974936)))) (node (node (node (node (lf 1204357) (lf 900814488306286632) (lf 1204357) (lf 1204357)) (node (lf 837765199746654346) (lf 1103490771363348516) (lf 837765199746654346) (lf 837765199746654346)) (lf 6375989319) (lf 3293455)) (node (node (lf 7527046280383705464964) (lf 125356808634426) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388643) (lf 7305649318299359805448) (lf 12282388643) (lf 12282388643)) (lf 1810637) (lf 3195211)) (node (node (lf 1499283) (lf 8412670160794827784246) (lf 1499283) (lf 1499283)) (node (lf 105015911309487) (lf 7010483405318030360596) (lf 105015911309487) (lf 105015911309487)) (lf 1892581) (lf 3416479)) (node (node (lf 1008894837821472912) (lf 8486529217773582450784) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 98531217785703672605851654) (lf 882796791798988838) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 958565) (lf 116556688949259))) (node (node (node (lf 4630618117) (lf 1008906378532012072) (lf 4630618117) (lf 4630618117)) (node (lf 103915460059277) (lf 1103478677137915946) (lf 103915460059277) (lf 103915460059277)) (lf 12396644407632502259728) (lf 3244321)) (node (node (lf 1433759) (lf 125357748158536) (lf 1433759) (lf 1433759)) (node (lf 12819292339) (lf 7231979435594699227144) (lf 12819292339) (lf 12819292339)) (lf 53332690018385) (lf 3539285)) (node (node (lf 101715631349909) (lf 1008908579568877626) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115691389089) (lf 909808493958610964) (lf 106115691389089) (lf 106115691389089)) (lf 109412288167125515646877738) (lf 83571339624459)) (node (node (lf 15235113123) (lf 134699301928968) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852101) (lf 891820483728162884) (lf 48933703852101) (lf 48933703852101)) (lf 2023607) (lf 105563317338136))) (node (node (node (lf 22541129293829) (lf 126455380754476) (lf 22541129293829) (lf 22541129293829)) (node (lf 7449468971) (lf 134703463465030) (lf 7449468971) (lf 7449468971)) (lf 2023623) (lf 3326251)) (node (node (lf 10805715085) (lf 136353669906516) (lf 10805715085) (lf 10805715085)) (node (lf 34638576050203) (lf 828743704692031500) (lf 34638576050203) (lf 34638576050203)) (lf 7181492323) (lf 3457381)) (node (node (lf 1279072873453092876) (lf 7822338331533634011208) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 15235326147) (lf 891813892027105312) (lf 15235326147) (lf 15235326147)) (lf 69826438324327) (lf 13690830859)) (node (node (lf 56628003282983) (lf 1103503963892465676) (lf 56628003282983) (lf 56628003282983)) (lf 13758980291) (lf 1941725) (lf 8412535036313332006936))) (node (node (node (lf 221195) (lf 102266795671606) (lf 221195) (lf 221195)) (node (lf 35737416622121) (lf 16442392656) (lf 35737416622121) (lf 35737416622121)) (lf 14967087259) (lf 3408193)) (node (node (lf 5704458261) (lf 16644030584) (lf 5704458261) (lf 5704458261)) (node (lf 855786745484361882) (lf 7010483400919983849484) (lf 855786745484361882) (lf 855786745484361882)) (lf 1892455) (lf 3309935)) (node (node (lf 1564831) (lf 1117002667207360584) (lf 1564831) (lf 1564831)) (node (lf 125908377182403) (lf 7305793448880598712356) (lf 125908377182403) (lf 125908377182403)) (lf 974899) (lf 100064887128118)) (node (node (lf 1333091880732508196) (lf 1103473178908606496) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 121509793800333) (lf 3547567) (lf 900803496814116888)))) (node (node (node (node (lf 1335435) (lf 12482723880) (lf 1335435) (lf 1335435)) (node (lf 26941055131685) (lf 1103503965503078436) (lf 26941055131685) (lf 26941055131685)) (lf 14966972619) (lf 3490073)) (node (node (lf 385035) (lf 109964048269376) (lf 385035) (lf 385035)) (node (lf 837769598262853778) (lf 7231871349203642138632) (lf 837769598262853778) (lf 837769598262853778)) (lf 1826911) (lf 3457357)) (node (node (lf 18143619751945) (lf 8412724203990356328502) (lf 18143619751945) (lf 18143619751945)) (node (lf 864796144299262110) (lf 6125057704176870785044) (lf 864796144299262110) (lf 864796144299262110)) (lf 16711999689) (lf 3539325)) (node (node (lf 1335331) (lf 125352782151780) (lf 1335331) (lf 1335331)) (node (lf 13893181639) (lf 792726998811541546) (lf 13893181639) (lf 13893181639)) (lf 2007253) (lf 123154631475296))) (node (node (node (lf 11074084997) (lf 116555346772008) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488486564) (lf 1103492970789290026) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 51133264076821) (lf 3227941)) (node (node (lf 1187857) (lf 13422805064) (lf 1187857) (lf 1187857)) (node (lf 16577454263) (lf 882780299124572168) (lf 16577454263) (lf 16577454263)) (lf 12986944728738600517712) (lf 3162463)) (node (node (lf 1269787) (lf 9150485886046581620800) (lf 1269787) (lf 1269787)) (node (lf 106115288670369) (lf 7010483408616565243930) (lf 106115288670369) (lf 106115288670369)) (lf 7315742797) (lf 1138728)) (node (node (lf 10773096719422698307588) (lf 1103466580496564236) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12101460473106039095364) (lf 999906875724726340) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 1693419988264583256) (lf 123155503644696))) (node (node (node (lf 79791760533807327459983364) (lf 8264961094718503436332) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879702699) (lf 134705074077790) (lf 11879702699) (lf 11879702699)) (lf 53332287332377) (lf 3309873)) (node (node (lf 11879587985) (lf 15033253984) (lf 11879587985) (lf 11879587985)) (node (lf 11585104749883086422042) (lf 7453151215494289850380) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 15504007363) (lf 3408231)) (node (node (lf 4228128799) (lf 8412670170690432434248) (lf 4228128799) (lf 4228128799)) (node (lf 1017924579749298371) (lf 882793493264105504) (lf 1017924579749298371) (lf 1017924579749298371)) (lf 13503584176538181550126) (lf 15301959780)) (node (node (lf 88859811084653856798556166) (lf 1103473178103300116) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 44535388921869) (lf 69826438225983) (lf 837753102030815256))) (node (node (node (lf 1269899) (lf 116560447045686) (lf 1269899) (lf 1269899)) (node (lf 11215908654132681342992) (lf 134706147213400) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 14899970202) (lf 3178821)) (node (node (lf 117108257235077) (lf 9150449851752004452406) (lf 117108257235077) (lf 117108257235077)) (node (lf 105565801365676) (lf 828753600296828940) (lf 105565801365676) (lf 105565801365676)) (lf 13208400238163494748198) (lf 3252619)) (node (node (lf 4362346527) (lf 9150593979034708475980) (lf 4362346527) (lf 4362346527)) (node (lf 125908377247941) (lf 90165859713060) (lf 125908377247941) (lf 125908377247941)) (lf 811059) (lf 1026922976333217803)) (node (node (lf 1400875) (lf 134702523744288) (lf 1400875) (lf 1400875)) (lf 1062962225558880396) (lf 3227913) (lf 954846691000483864))))) (node (node (node (node (node (lf 286725) (lf 1008889886529028120) (lf 286725) (lf 286725)) (node (lf 90068884478223274941366282) (lf 1103503965234642976) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 5436465227) (lf 3195149)) (node (node (lf 81000834017446539126980612) (lf 136351656640566) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 106114751766673) (lf 6493920521460625080328) (lf 106114751766673) (lf 106114751766673)) (lf 6510321741) (lf 3227975)) (node (node (lf 116558232961156) (lf 9150485880549023481910) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823350956087) (lf 891789697402585100) (lf 69823350956087) (lf 69823350956087)) (lf 16040911047) (lf 3473785)) (node (node (lf 87046201075363972919787536) (lf 8486511196778003169364) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 7822338331541218279556) (lf 882806693175001126) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2007219) (lf 1008916274136809479))) (node (node (node (lf 873787397950750852) (lf 15033172008) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 11068532859376786292748) (lf 1103486373450989606) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 1071978770998051014) (lf 3293467)) (node (node (lf 1187979) (lf 126456722931776) (lf 1187979) (lf 1187979)) (node (lf 1396180759832092710) (lf 792708307113869320) (lf 1396180759832092710) (lf 1396180759832092710)) (lf 1843423) (lf 3260753)) (node (node (lf 10805780629) (lf 1035927978309894198) (lf 10805780629) (lf 10805780629)) (node (lf 175926223028272) (lf 8781388850795878055956) (lf 175926223028272) (lf 175926223028272)) (lf 136354878750920) (lf 3473791)) (node (node (lf 11476967587) (lf 1103475376321282056) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 107764488273988) (lf 1646665) (lf 1646665)) (lf 8523800631) (lf 136348771008632))) (node (node (node (lf 11074183301) (lf 102266124582956) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 1103490772168654896) (lf 1433647) (lf 1433647)) (lf 134155184283844) (lf 3326247)) (node (node (lf 2214731785) (lf 13691076684) (lf 2214731785) (lf 2214731785)) (node (lf 136902151184537) (lf 1071931485487562760) (lf 136902151184537) (lf 136902151184537)) (lf 123709958095008) (lf 3408225)) (node (node (lf 2214813717) (lf 8265096213702441074752) (lf 2214813717) (lf 2214813717)) (node (lf 869298094524989600) (lf 855785094605422618) (lf 869298094524989600) (lf 869298094524989600)) (lf 1941733) (lf 94567329153068)) (node (node (lf 125355869642914) (lf 1103478675124649996) (lf 125355869642914) (lf 125355869642914)) (lf 13490495625) (lf 1007675) (lf 10201579544))) (node (node (node (lf 83572548509828) (lf 8412634126500250615852) (lf 83572548509828) (lf 83572548509828)) (node (lf 12819226795) (lf 1103492972534120516) (lf 12819226795) (lf 12819226795)) (lf 53332287234073) (lf 3359035)) (node (node (lf 10403094675) (lf 136354743648356) (lf 10403094675) (lf 10403094675)) (node (lf 105015911276699) (lf 6051225687487578062860) (lf 105015911276699) (lf 105015911276699)) (lf 13134604257418382426148) (lf 3391851)) (node (node (lf 10805829787) (lf 1008916274808094792) (lf 10805829787) (lf 10805829787)) (node (lf 55531042054213) (lf 765702102512386084) (lf 55531042054213) (lf 55531042054213)) (lf 1941681) (lf 16643981323)) (node (node (lf 126456052375714) (lf 1103492969312894996) (lf 126456052375714) (lf 126456052375714)) (lf 100344827939109294114947084) (lf 3187075) (lf 9150449835259330035736)))) (node (node (node (node (lf 548899) (lf 11543085096) (lf 548899) (lf 548899)) (node (lf 102816082649251) (lf 134702523777060) (lf 102816082649251) (lf 102816082649251)) (lf 5302214727) (lf 3211535)) (node (node (lf 112711552835717) (lf 112162668904506) (lf 112711552835717) (lf 112711552835717)) (node (lf 864788446912544912) (lf 720650713075810312) (lf 864788446912544912) (lf 864788446912544912)) (lf 761933) (lf 3424585)) (node (node (lf 1302681) (lf 8412634131997808754742) (lf 1302681) (lf 1302681)) (node (lf 96114251527134608856825886) (lf 693635712381304852) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 15503777959) (lf 3219847)) (node (node (lf 123705863905425) (lf 9150611997831264501844) (lf 123705863905425) (lf 123705863905425)) (node (lf 8412670172896167501956) (lf 101166210547750) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 135256306630834) (lf 112157300195339))) (node (node (node (lf 2483101701) (lf 16643981352) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292621) (lf 134701315194918) (lf 97318390292621) (lf 97318390292621)) (lf 101553310987325458780586000) (lf 3490077)) (node (node (lf 1302667) (lf 112163608428616) (lf 1302667) (lf 1302667)) (node (lf 12819308727) (lf 101164197216264) (lf 12819308727) (lf 12819308727)) (lf 1827023) (lf 3424597)) (node (node (lf 12416458905) (lf 8486421110491804434490) (lf 12416458905) (lf 12416458905)) (node (lf 106115691421873) (lf 792714904183635988) (lf 106115691421873) (lf 106115691421873)) (lf 109412288176133265261609034) (lf 864774695634010119)) (node (node (lf 12013854883) (lf 1103489669972656136) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852103) (lf 7305793463174249873470) (lf 48933703852103) (lf 48933703852103)) (lf 16712130743) (lf 94568200896536))) (node (node (node (lf 319495) (lf 116559775957036) (lf 319495) (lf 319495)) (node (lf 7449485359) (lf 1103503966308384816) (lf 7449485359) (lf 7449485359)) (lf 16577716423) (lf 3195179)) (node (node (lf 5436088337) (lf 125358553464916) (lf 5436088337) (lf 5436088337)) (node (lf 1116998273120780440) (lf 6124985642184786214924) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 1859683) (lf 3375461)) (node (node (lf 6241394709) (lf 9150593972437638709312) (lf 6241394709) (lf 6241394709)) (node (lf 5033746499) (lf 747685504979615776) (lf 5033746499) (lf 5033746499)) (lf 15906676909) (lf 12482723851)) (node (node (lf 125355869642884) (lf 1103492968776024076) (lf 125355869642884) (lf 125355869642884)) (lf 99740291179273090748661770) (lf 2007277) (lf 7527091320773662916632))) (node (node (node (lf 109961364504713) (lf 9150611975841031946284) (lf 109961364504713) (lf 109961364504713)) (node (lf 16040583343) (lf 134703462613062) (lf 16040583343) (lf 16040583343)) (lf 12691900407449987383320) (lf 3277119)) (node (node (lf 12013756563) (lf 15436071014) (lf 12013756563) (lf 12013756563)) (node (lf 855787295844221082) (lf 693631314334793740) (lf 855787295844221082) (lf 855787295844221082)) (lf 15369789605) (lf 3539307)) (node (node (lf 1302683) (lf 1026930673317609544) (lf 1302683) (lf 1302683)) (node (lf 97926681115943860034904068) (lf 101166076264484) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 1007735) (lf 864791193341919286)) (node (node (lf 22542605918217) (lf 1103472078994309146) (lf 22542605918217) (lf 22542605918217)) (lf 112713566560397) (lf 3318163) (lf 8412616101106624823320)))) (node (node (node (node (lf 1335429) (lf 918828887084204072) (lf 1335429) (lf 1335429)) (node (lf 837764100167843978) (lf 1103492970386636836) (lf 837764100167843978) (lf 837764100167843978)) (lf 7449731143) (lf 3326223)) (node (node (lf 918828891648401546) (lf 12483117114) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12282388627) (lf 738665111048454152) (lf 12282388627) (lf 12282388627)) (lf 15101305045) (lf 3293515)) (node (node (lf 1499295) (lf 8486457137089800208438) (lf 1499295) (lf 1499295)) (node (lf 7084410014100092207262) (lf 720657309608706068) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 16711999717) (lf 3441021)) (node (node (lf 1008911880453079192) (lf 9150621011627589025888) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12027736542807803314182) (lf 882796792335859750) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 958549) (lf 116557561708628))) (node (node (node (lf 4630683653) (lf 954865381221548072) (lf 4630683653) (lf 4630683653)) (node (lf 103915728511141) (lf 134702523826218) (lf 103915728511141) (lf 103915728511141)) (lf 1744981) (lf 3277089)) (node (node (lf 1695903) (lf 126457259802696) (lf 1695903) (lf 1695903)) (node (lf 12282388647) (lf 7305766411889671651336) (lf 12282388647) (lf 12282388647)) (lf 53332690018337) (lf 3178841)) (node (node (lf 101715094446217) (lf 1116994970625966138) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115691323553) (lf 999880487445594132) (lf 106115691323553) (lf 106115691323553)) (lf 109412288176132714901618730) (lf 94567328481320)) (node (node (lf 8338730055520019054755) (lf 1103503963624030216) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120437257) (lf 891820484265033796) (lf 44535120437257) (lf 44535120437257)) (lf 2039929) (lf 109961363914776))) (node (node (node (lf 22541666230281) (lf 11543593004) (lf 22541666230281) (lf 22541666230281)) (node (lf 4228243495) (lf 134703731900490) (lf 4228243495) (lf 4228243495)) (lf 16510599366) (lf 3522861)) (node (node (lf 11879456909) (lf 14228111444) (lf 11879456909) (lf 11879456909)) (node (lf 11585104751532957909034) (lf 7010429357724455305228) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 15504023779) (lf 3506533)) (node (node (lf 1279072873855746060) (lf 8265060189303468556360) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 13624729795) (lf 909828290536620064) (lf 13624729795) (lf 13624729795)) (lf 69826438291503) (lf 14227767307)) (node (node (lf 56628540153895) (lf 1103512759985618956) (lf 56628540153895) (lf 56628540153895)) (lf 927853687049044106) (lf 1941693) (lf 819738703521300504))) (node (node (node (lf 352267) (lf 105565330604086) (lf 352267) (lf 352267)) (node (lf 35737416605737) (lf 134705073340496) (lf 35737416605737) (lf 35737416605737)) (lf 14832722075) (lf 3440961)) (node (node (lf 5704425477) (lf 8264979114614571089974) (lf 5704425477) (lf 5704425477)) (node (lf 12953559227) (lf 720652912099065868) (lf 12953559227) (lf 12953559227)) (lf 61029808136231) (lf 3342703)) (node (node (lf 1826975) (lf 8265096220299510841420) (lf 1826975) (lf 1826975)) (node (lf 117111747322053) (lf 882795692287361060) (lf 117111747322053) (lf 117111747322053)) (lf 1007715) (lf 1116992772475125814)) (node (node (lf 1333088032240467976) (lf 1103475377931894816) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 130305886822541) (lf 3383707) (lf 8265096191712208519192)))) (node (node (node (node (lf 1597579) (lf 12885426216) (lf 1597579) (lf 1597579)) (node (lf 26941055131661) (lf 1103512761596231716) (lf 26941055131661) (lf 26941055131661)) (lf 16040714443) (lf 3522841)) (node (node (lf 385031) (lf 112163071557696) (lf 385031) (lf 385031)) (node (lf 1499191) (lf 747672310303211528) (lf 1499191) (lf 1499191)) (lf 69825498701903) (lf 3490125)) (node (node (lf 48930482233365) (lf 8486511180285328752694) (lf 48930482233365) (lf 48930482233365)) (node (lf 864796144030826654) (lf 6493992585651732906004) (lf 864796144030826654) (lf 864796144030826654)) (lf 2040037) (lf 3359103)) (node (node (lf 2617548835) (lf 1103463281693196296) (lf 2617548835) (lf 2617548835)) (node (lf 15503794375) (lf 909828291610361904) (lf 15503794375) (lf 15503794375)) (lf 8523817079) (lf 125351439925259))) (node (node (node (lf 13221568645) (lf 1026943867054456872) (lf 13221568645) (lf 13221568645)) (node (lf 8707655931444491223180) (lf 134701583564842) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 48933972254741) (lf 3162407)) (node (node (lf 1140957193) (lf 116561923440716) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925158) (lf 882780299661443080) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 12986944728738600517664) (lf 3244383)) (node (node (lf 10404224882845061103626) (lf 8265060184905422045248) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 869299194305118384) (lf 720660608680460314) (lf 869299194305118384) (lf 869299194305118384)) (lf 7315742765) (lf 126453166161960)) (node (node (lf 10773348923200854310916) (lf 1103469879031496716) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12101460473106039078920) (lf 108857557385286) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 206716307144792) (lf 125354526933016))) (node (node (node (lf 79791760605864921497911300) (lf 8264979109117012951084) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879702695) (lf 134706147819630) (lf 11879702695) (lf 11879702695)) (lf 66526426865737) (lf 3359031)) (node (node (lf 792721505079361672) (lf 136354475212896) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 105016045559979) (lf 666609716033650700) (lf 105016045559979) (lf 105016045559979)) (lf 15504007331) (lf 3424615)) (node (node (lf 6375612447) (lf 954873079279550536) (lf 6375612447) (lf 6375612447)) (node (lf 1613893) (lf 882793493800976416) (lf 1613893) (lf 1613893)) (lf 16040911055) (lf 15435874315)) (node (node (lf 88859811120685952419553286) (lf 1103478675661520916) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 42336231399437) (lf 14093884496544902529118) (lf 7379562404179991855128))) (node (node (node (lf 1400971) (lf 123157516910646) (lf 1400971) (lf 1400971)) (node (lf 11215908654132681310224) (lf 5460866824533992112136) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 14765605018) (lf 3195205)) (node (node (lf 83572884127876) (lf 7527172402059630149686) (lf 83572884127876) (lf 83572884127876)) (node (lf 1564735) (lf 7453250294686092181516) (lf 1564735) (lf 1564735)) (lf 16040911075) (lf 3375481)) (node (node (lf 4362346521) (lf 9150611993433217990732) (lf 4362346521) (lf 4362346521)) (node (lf 117111747289221) (lf 828755801064947750) (lf 117111747289221) (lf 117111747289221)) (lf 679987) (lf 102261695397899)) (node (node (lf 58827026571307) (lf 1103489671583268896) (lf 58827026571307) (lf 58827026571307)) (lf 1062970472097464460) (lf 3260681) (lf 9150539907251877609496))))) (node (node (node (node (node (lf 548869) (lf 9150593950447406153752) (lf 548869) (lf 548869)) (node (lf 90068884532267569981440010) (lf 1103473179177041956) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 5436465223) (lf 3244301)) (node (node (lf 95117487743109) (lf 12214845494) (lf 95117487743109) (lf 95117487743109)) (node (lf 12953460909) (lf 666607517547266056) (lf 12953460909) (lf 12953460909)) (lf 794717) (lf 3260743)) (node (node (lf 116558434312324) (lf 900819989488533558) (lf 116558434312324) (lf 116558434312324)) (node (lf 69823216705591) (lf 6051225691885624573972) (lf 69823216705591) (lf 69823216705591)) (lf 16040911015) (lf 3506553)) (node (node (lf 123705863954585) (lf 1008922871877861460) (lf 123705863954585) (lf 123705863954585)) (node (lf 8412634141899923931268) (lf 891813892429758502) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2023651) (lf 1008916274136809483))) (node (node (node (lf 1089541) (lf 15301640232) (lf 1089541) (lf 1089541)) (node (lf 11068532859376786243596) (lf 1103489671985922086) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 53331750412361) (lf 3326235)) (node (node (lf 1302673) (lf 12885770304) (lf 1302673) (lf 1302673)) (node (lf 101717107957927) (lf 855785093397463048) (lf 101717107957927) (lf 101717107957927)) (lf 15101321423) (lf 3293521)) (node (node (lf 10268876937) (lf 1116992771602710582) (lf 10268876937) (lf 10268876937)) (node (lf 175926223028256) (lf 6494001592850987663380) (lf 175926223028256) (lf 175926223028256)) (lf 61030211084331) (lf 3506559)) (node (node (lf 12013838499) (lf 1103478674856214536) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453701) (lf 108863999836230) (lf 44535120453701) (lf 44535120453701)) (lf 7986798647) (lf 10200875032))) (node (node (node (lf 13221666949) (lf 105564659515436) (lf 13221666949) (lf 13221666949)) (node (lf 3288719403) (lf 1103492971191943216) (lf 3288719403) (lf 3288719403)) (lf 134155184283796) (lf 3408169)) (node (node (lf 3288473609) (lf 136353133035596) (lf 3288473609) (lf 3288473609)) (node (lf 105565532897432) (lf 5682263784414951669772) (lf 105565532897432) (lf 105565532897432)) (lf 123709958095008) (lf 3440993)) (node (node (lf 2214813709) (lf 9150539929242110165056) (lf 2214813709) (lf 2214813709)) (node (lf 1597507) (lf 101165405241370) (lf 1597507) (lf 1597507)) (lf 1941709) (lf 12214255623)) (node (node (lf 1026915284114751620) (lf 134702523580428) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 110514207752328) (lf 1007725) (lf 6863008534118911098904))) (node (node (node (lf 900803498022609028) (lf 9150503889449974857772) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16040452267) (lf 134703328395332) (lf 16040452267) (lf 16040452267)) (lf 66526963769369) (lf 3391803)) (node (node (lf 12013707411) (lf 15301853284) (lf 12013707411) (lf 12013707411)) (node (lf 105015911211163) (lf 6272586616372495335436) (lf 105015911211163) (lf 105015911211163)) (lf 107598678076771388835266596) (lf 3441003)) (node (node (lf 1319071) (lf 9150593976835685220424) (lf 1319071) (lf 1319071)) (node (lf 55531042086981) (lf 828759099465662500) (lf 55531042086981) (lf 55531042086981)) (lf 15973843120) (lf 16644137080)) (node (node (lf 126456052433063) (lf 134700107169812) (lf 126456052433063) (lf 126456052433063)) (lf 100344827939107644646129676) (lf 3195139) (lf 864774699795087384)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819749693805658152) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6862972516324592599178) (lf 1103486373316771876) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 6375989323) (lf 3244303)) (node (node (lf 774698310208405636) (lf 116560715481146) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3959873587) (lf 828752500516749320) (lf 3959873587) (lf 3959873587)) (lf 1843421) (lf 3490121)) (node (node (lf 1499289) (lf 9150503894947532996662) (lf 1499289) (lf 1499289)) (node (lf 106115691405495) (lf 6051252713483388846100) (lf 106115691405495) (lf 106115691405495)) (lf 131407143297191) (lf 3375485)) (node (node (lf 123708011454617) (lf 1035944470984310868) (lf 123708011454617) (lf 123708011454617)) (node (lf 1630279) (lf 999900283486847014) (lf 1630279) (lf 1630279)) (lf 2007157) (lf 1026937269984591883))) (node (node (node (lf 4630585349) (lf 1032232) (lf 4630585349) (lf 4630585349)) (node (lf 103915460059301) (lf 1103503965637296166) (lf 103915460059301) (lf 103915460059301)) (lf 12396576851988690042896) (lf 3522845)) (node (node (lf 1433739) (lf 116561655005256) (lf 1433739) (lf 1433739)) (node (lf 12416639143) (lf 101164197281800) (lf 12416639143) (lf 12416639143)) (lf 1826975) (lf 3473749)) (node (node (lf 12416393353) (lf 8265096210403906191418) (lf 12416393353) (lf 12416393353)) (node (lf 106115691421857) (lf 855785094202769428) (lf 106115691421857) (lf 106115691421857)) (lf 109412288176133265261609002) (lf 900803497686532120)) (node (node (lf 15235080355) (lf 1103490769484300296) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453641) (lf 882809985938522174) (lf 44535120453641) (lf 44535120453641)) (lf 2023655) (lf 100065759117336))) (node (node (node (lf 581639) (lf 123156845821996) (lf 581639) (lf 581639)) (node (lf 3154468903) (lf 134702926594110) (lf 3154468903) (lf 3154468903)) (lf 1827015) (lf 3260715)) (node (node (lf 5436219409) (lf 126458065109076) (lf 5436219409) (lf 5436219409)) (node (lf 136352328261784) (lf 6272559594774731063308) (lf 136352328261784) (lf 136352328261784)) (lf 6913040483) (lf 3391845)) (node (node (lf 1279072873855795220) (lf 1008911878103760960) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 13356277955) (lf 855785095008075808) (lf 13356277955) (lf 13356277955)) (lf 15906480301) (lf 12483387450)) (node (node (lf 1368103) (lf 134699570298892) (lf 1368103) (lf 1368103)) (lf 12175328513094792527882) (lf 2007261) (lf 7822239225953552613400))) (node (node (node (lf 1138699) (lf 1026915281496997932) (lf 1138699) (lf 1138699)) (node (lf 1450033) (lf 134703462678598) (lf 1450033) (lf 1450033)) (lf 103972048137830297449857048) (lf 3350935)) (node (node (lf 1220629) (lf 16643981418) (lf 1220629) (lf 1220629)) (node (lf 855787295844155546) (lf 6051252709085342334988) (lf 855787295844155546) (lf 855787295844155546)) (lf 15369543845) (lf 3244399)) (node (node (lf 12819095707) (lf 9150611991234194735176) (lf 12819095707) (lf 12819095707)) (node (lf 112713432342723) (lf 101166076330020) (lf 112713432342723) (lf 112713432342723)) (lf 974947) (lf 954863185889493046)) (node (node (lf 26940786663433) (lf 134702523695130) (lf 26940786663433) (lf 26940786663433)) (lf 121509793849485) (lf 3350935) (lf 900803495471939608)))) (node (node (node (node (lf 1597573) (lf 94566456066088) (lf 1597573) (lf 1597573)) (node (lf 837765199679471754) (lf 134701180911652) (lf 837765199679471754) (lf 837765199679471754)) (lf 7449862223) (lf 3195157)) (node (node (lf 918828891447050372) (lf 136351925076026) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12550824099) (lf 738665111585325064) (lf 12550824099) (lf 12550824099)) (lf 15101305037) (lf 3342667)) (node (node (lf 100066162573458) (lf 9150539923744552026166) (lf 100066162573458) (lf 100066162573458)) (node (lf 864796144299327662) (lf 720657310145576980) (lf 864796144299327662) (lf 864796144299327662)) (lf 2040039) (lf 3473789)) (node (node (lf 1008911880453079184) (lf 1035951068054077536) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12027736546106405347334) (lf 91265371340838) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 2040053) (lf 123152416636939))) (node (node (node (lf 9463472261) (lf 1008911876090232872) (lf 9463472261) (lf 9463472261)) (node (lf 97318390243469) (lf 1103489672254357546) (lf 97318390243469) (lf 97318390243469)) (lf 46734814781461) (lf 3326241)) (node (node (lf 1695919) (lf 13422641224) (lf 1695919) (lf 1695919)) (node (lf 12819292327) (lf 855758701360300040) (lf 12819292327) (lf 12819292327)) (lf 53332689952801) (lf 3227993)) (node (node (lf 101715631349897) (lf 7822320312737077985344) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115557171377) (lf 6051252716781923729434) (lf 106115557171377) (lf 106115557171377)) (lf 1941613) (lf 327687)) (node (node (lf 1351717) (lf 1103512759717183496) (lf 1351717) (lf 1351717)) (node (lf 48933166948361) (lf 107758045757508) (lf 48933166948361) (lf 48933166948361)) (lf 1693419988264583256) (lf 112160387203096))) (node (node (node (lf 40134926082057) (lf 136350985551916) (lf 40134926082057) (lf 40134926082057)) (node (lf 7449468967) (lf 16443179088) (lf 7449468967) (lf 7449468967)) (lf 53332287332425) (lf 3178801)) (node (node (lf 10805715081) (lf 125359358771296) (lf 10805715081) (lf 10805715081)) (node (lf 11585104751532957909018) (lf 7231790286609372577804) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 15369789635) (lf 3539301)) (node (node (lf 1302559) (lf 9150503904843137646664) (lf 1302559) (lf 1302559)) (node (lf 15235342531) (lf 101165807829024) (lf 15235342531) (lf 15235342531)) (lf 13503516619794991923246) (lf 15301640199)) (node (node (lf 56628540203047) (lf 1103469879568367636) (lf 56628540203047) (lf 56628540203047)) (lf 1679437) (lf 1810621) (lf 7084387477402337886232))) (node (node (node (lf 614411) (lf 109963377180726) (lf 614411) (lf 614411)) (node (lf 91880723694654925561987088) (lf 134706147213392) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 14966939803) (lf 3522881)) (node (node (lf 10182981044251920580612) (lf 9150422830154240180278) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12685107373) (lf 828752500785184780) (lf 12685107373) (lf 12685107373)) (lf 13208400242012121219142) (lf 3482023)) (node (node (lf 14966841503) (lf 9150539935839179931724) (lf 14966841503) (lf 14966841503)) (node (lf 112713432342661) (lf 882795692824231972) (lf 112713432342661) (lf 112713432342661)) (lf 1007699) (lf 100064887291958)) (node (node (lf 1333091880732508168) (lf 1103478676466827296) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 1062970472097464516) (lf 3178761) (lf 8412670144302153367576)))) (node (node (node (node (lf 1335443) (lf 13422362664) (lf 1335443) (lf 1335443)) (node (lf 24741897609229) (lf 1103475378334548006) (lf 24741897609229) (lf 24741897609229)) (lf 14966972615) (lf 3195163)) (node (node (lf 385055) (lf 116561118134336) (lf 385055) (lf 385055)) (node (lf 1396149973036711974) (lf 747672310840082440) (lf 1396149973036711974) (lf 1396149973036711974)) (lf 1576312652513787934) (lf 3178833)) (node (node (lf 48929945329673) (lf 9150593966940080570422) (lf 48929945329673) (lf 48929945329673)) (node (lf 860289795624386718) (lf 828752501322055700) (lf 860289795624386718) (lf 860289795624386718)) (lf 1876169) (lf 3383707)) (node (node (lf 2885984291) (lf 1103469878763061256) (lf 2885984291) (lf 2885984291)) (node (lf 13893165251) (lf 1071957878195994672) (lf 13893165251) (lf 13893165251)) (lf 8121147495) (lf 125352782102539))) (node (node (node (lf 10000375941) (lf 1035951066443415592) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488486540) (lf 134702523875376) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 102762974726248130400632900) (lf 3211559)) (node (node (lf 2214731789) (lf 123158993305676) (lf 2214731789) (lf 2214731789)) (node (lf 106115288719513) (lf 891787498379329544) (lf 106115288719513) (lf 106115288719513)) (lf 12986944727638820388896) (lf 3277151)) (node (node (lf 12550660251) (lf 8412634137495366893632) (lf 12550660251) (lf 12550660251)) (node (lf 869299194305118368) (lf 828752501724708890) (lf 869299194305118368) (lf 869299194305118368)) (lf 7315693645) (lf 9329000488)) (node (node (lf 125905692565667) (lf 1103472078054785036) (lf 125905692565667) (lf 125905692565667)) (lf 13490512069) (lf 136905708437688) (lf 126454038577176))) (node (node (node (lf 79791760605869319544422404) (lf 837764095804915756) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12819243183) (lf 134702925807678) (lf 12819243183) (lf 12819243183)) (lf 48933972287513) (lf 3408183)) (node (node (lf 1204243) (lf 15033417824) (lf 1204243) (lf 1204243)) (node (lf 103916399648923) (lf 666609716570521612) (lf 103916399648923) (lf 103916399648923)) (lf 1035953273856082082) (lf 3457383)) (node (node (lf 4228112411) (lf 9150539933640156676168) (lf 4228112411) (lf 4228112411)) (node (lf 46734412128323) (lf 8191237162221244547104) (lf 46734412128323) (lf 46734412128323)) (lf 16040911023) (lf 868359)) (node (node (lf 88859811120685952352403462) (lf 134702523645972) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 44535388872717) (lf 14093884496544902529086) (lf 7822284261949826400280))) (node (node (node (lf 1663115) (lf 125356540198966) (lf 1663115) (lf 1663115)) (node (lf 106114751783085) (lf 5903624711100845686792) (lf 106114751783085) (lf 106114751783085)) (lf 14899822746) (lf 3227973)) (node (node (lf 954846693886673028) (lf 7822320307239519846454) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35738356244535) (lf 765688908372852748) (lf 35738356244535) (lf 35738356244535)) (lf 15504007367) (lf 3408249)) (node (node (lf 6509830169) (lf 1026932873683042380) (lf 6509830169) (lf 6509830169)) (node (lf 125907840311429) (lf 828759099599880230) (lf 125907840311429) (lf 125907840311429)) (lf 111830139851395718072385586) (lf 900825483422728199)) (node (node (lf 58826892337187) (lf 1103492970118201376) (lf 58826892337187) (lf 58826892337187)) (lf 8707854107422429315212) (lf 3293449) (lf 954846692342661144))))) (node (node (node (node (node (lf 286731) (lf 1008889887871205400) (lf 286731) (lf 286731)) (node (lf 102816082665643) (lf 1103475378200330276) (lf 102816082665643) (lf 102816082665643)) (lf 6376005711) (lf 3326221)) (node (node (lf 112709673787525) (lf 105565599039546) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879686289) (lf 6125039683181291503624) (lf 11879686289) (lf 11879686289)) (lf 6241820749) (lf 3293511)) (node (node (lf 12282175635) (lf 7822338321638029361206) (lf 12282175635) (lf 12282175635)) (node (lf 69823216672799) (lf 6272586620770541846548) (lf 69823216672799) (lf 69823216672799)) (lf 16577781959) (lf 3539321)) (node (node (lf 123708011454623) (lf 9150593983432754987092) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670170696942895236) (lf 909828290939273254) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2023603) (lf 1008916277022687304))) (node (node (node (lf 872488965) (lf 15435874344) (lf 872488965) (lf 872488965)) (node (lf 97318390292645) (lf 1103490771497566246) (lf 97318390292645) (lf 97318390292645)) (lf 53331750395977) (lf 3391773)) (node (node (lf 1433745) (lf 136352327729216) (lf 1433745) (lf 1433745)) (node (lf 12416639155) (lf 891813890416492552) (lf 12416639155) (lf 12416639155)) (lf 15101321375) (lf 3342673)) (node (node (lf 12416393365) (lf 8265006138411358617658) (lf 12416393365) (lf 12416393365)) (node (lf 1441187619047604256) (lf 828753600833699860) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 59930564976683) (lf 3539327)) (node (node (lf 15235063971) (lf 134702523547656) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964805) (lf 108863999901766) (lf 48933166964805) (lf 48933166964805)) (lf 16712130791) (lf 864774695634141208))) (node (node (node (lf 13221798021) (lf 109962706092076) (lf 13221798021) (lf 13221798021)) (node (lf 3288719399) (lf 134701986218032) (lf 3288719399) (lf 3288719399)) (lf 134154714382484) (lf 3522857)) (node (node (lf 5435957257) (lf 13691240524) (lf 5435957257) (lf 5435957257)) (node (lf 136352328261814) (lf 5903624713299868942348) (lf 136352328261814) (lf 136352328261814)) (lf 15101313184) (lf 3490145)) (node (node (lf 1812111373) (lf 8412724209487914467392) (lf 1812111373) (lf 1812111373)) (node (lf 4765294659) (lf 828752502127362080) (lf 4765294659) (lf 4765294659)) (lf 1941677) (lf 12214255627)) (node (node (lf 125355399856260) (lf 1103489670241091596) (lf 125355399856260) (lf 125355399856260)) (lf 1663051) (lf 893021) (lf 7084369463003828371480))) (node (node (node (lf 109960827576452) (lf 918828890439909420) (lf 109960827576452) (lf 109960827576452)) (node (lf 12819226791) (lf 134703328460868) (lf 12819226791) (lf 12819226791)) (lf 66526426767385) (lf 3473723)) (node (node (lf 1269907) (lf 15435907174) (lf 1269907) (lf 1269907)) (node (lf 102816351084699) (lf 7010456379322219577356) (lf 102816351084699) (lf 102816351084699)) (lf 13134604257418382180388) (lf 3457387)) (node (node (lf 12819112095) (lf 1008916276150272072) (lf 12819112095) (lf 12819112095)) (node (lf 97926090784102505085681668) (lf 792723700276658212) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 974965) (lf 1032199)) (node (node (lf 1035927981531652258) (lf 134700107235348) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 100344827939109294114897932) (lf 3227907) (lf 7822320290746845429784)))) (node (node (node (node (lf 1138821) (lf 837764092583575592) (lf 1138821) (lf 1138821)) (node (lf 783720904639398026) (lf 1103489671851704356) (lf 783720904639398026) (lf 783720904639398026)) (lf 7449731147) (lf 3260687)) (node (node (lf 918813498284261508) (lf 123157785346106) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550856883) (lf 7231862342004387381256) (lf 12550856883) (lf 12550856883)) (lf 1810645) (lf 3162443)) (node (node (lf 12282224787) (lf 8265096208204882935862) (lf 12282224787) (lf 12282224787)) (node (lf 106115691405487) (lf 828750302298767380) (lf 106115691405487) (lf 106115691405487)) (lf 9076870067985174806694) (lf 3391869)) (node (node (lf 864779649745617040) (lf 1117009264277127252) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12027628456416746422278) (lf 1071957877524906022) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 991349) (lf 116555346771979))) (node (node (node (lf 2483134469) (lf 954863182198259752) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 1103512761730449446) (lf 95119232770189) (lf 95119232770189)) (lf 12396644407632502292496) (lf 3178785)) (node (node (lf 1695883) (lf 123158724870216) (lf 1695883) (lf 1695883)) (node (lf 16577405111) (lf 1071957875511640072) (lf 16577405111) (lf 16577405111)) (lf 1843297) (lf 3490133)) (node (node (lf 88520954912905) (lf 9150539925943575281722) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115691389105) (lf 101165002588180) (lf 106115691389105) (lf 106115691389105)) (lf 109412288176133265261412394) (lf 1008889888743620632)) (node (node (lf 12013887651) (lf 134699301863432) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964745) (lf 891817185193279550) (lf 48933166964745) (lf 48933166964745)) (lf 16577781943) (lf 102264782405656))) (node (node (node (lf 1122313) (lf 125355869110316) (lf 1122313) (lf 1122313)) (node (lf 4228243499) (lf 134703329247300) (lf 4228243499) (lf 4228243499)) (lf 2023647) (lf 3309867)) (node (node (lf 9731940489) (lf 14227947604) (lf 9731940489) (lf 9731940489)) (node (lf 1531963) (lf 6493920523659648335884) (lf 1531963) (lf 1531963)) (lf 7181475939) (lf 3424613)) (node (node (lf 1279072873855795212) (lf 1116998269160849472) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 13624713411) (lf 882806692772347936) (lf 13624713411) (lf 13624713411)) (lf 1957999) (lf 12885426187)) (node (node (lf 30239724216359) (lf 134699570364428) (lf 30239724216359) (lf 30239724216359)) (lf 13893214411) (lf 2007229) (lf 8264961083723387158552))) (node (node (node (lf 106507) (lf 94566456573996) (lf 106507) (lf 106507)) (node (lf 26941189365801) (lf 134703731048522) (lf 26941189365801) (lf 26941189365801)) (lf 14967087307) (lf 3375425)) (node (node (lf 5704425491) (lf 1032298) (lf 5704425491) (lf 5704425491)) (node (lf 846779546229620890) (lf 828750301761896460) (lf 846779546229620890) (lf 846779546229620890)) (lf 9003074083391570215076) (lf 3285391)) (node (node (lf 14966579355) (lf 1026930674659786824) (lf 14966579355) (lf 14966579355)) (node (lf 125907840311491) (lf 1071957877390688292) (lf 125907840311491) (lf 125907840311491)) (lf 974931) (lf 1008906381418037302)) (node (node (lf 26940786647049) (lf 1103472079396962336) (lf 26940786647049) (lf 26940786647049)) (lf 130305886871693) (lf 3514795) (lf 9150485864056349065240)))) (node (node (node (node (lf 1204363) (lf 12214255656) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 134701180977188) (lf 1417261) (lf 1417261)) (lf 13893198023) (lf 3424537)) (node (node (lf 253969) (lf 12483280954) (lf 253969) (lf 253969)) (node (lf 12550824083) (lf 828753600028393480) (lf 12550824083) (lf 12550824083)) (lf 14832804045) (lf 3391821)) (node (node (lf 1253401) (lf 954863185017077814) (lf 1253401) (lf 1253401)) (node (lf 864796144299327646) (lf 8191075026037589147668) (lf 864796144299327646) (lf 864796144299327646)) (lf 1892553) (lf 3506557)) (node (node (lf 1008911880453030032) (lf 1117015861346893920) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 12027736546106338197510) (lf 828759099868315690) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2007269) (lf 123153758814219))) (node (node (node (lf 10000343173) (lf 1008916274136809512) (lf 10000343173) (lf 10000343173)) (node (lf 6936768500368374268044) (lf 1103490771766001706) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 51133264076869) (lf 3195173)) (node (node (lf 927837191354318986) (lf 136352864600136) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 135802505322663) (lf 7305793433487435923464) (lf 135802505322663) (lf 135802505322663)) (lf 53332287299617) (lf 3277145)) (node (node (lf 828750302635262088) (lf 8265042170506912530496) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 106115557105825) (lf 6272613645666841002010) (lf 106115557105825) (lf 106115557105825)) (lf 7315742821) (lf 327691)) (node (node (lf 55528357437477) (lf 1103463281961631756) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933703852041) (lf 999906875724660804) (lf 48933703852041) (lf 48933703852041)) (lf 206716307161204) (lf 116558433779736))) (node (node (node (lf 79790579942186610048679940) (lf 11543756844) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7449600047) (lf 16443179096) (lf 7449600047) (lf 7449600047)) (lf 66526963769429) (lf 3244337)) (node (node (lf 11879456905) (lf 126458870415456) (lf 11879456905) (lf 11879456905)) (node (lf 11585104751532957843482) (lf 7305577262904345001996) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 15369789603) (lf 3359079)) (node (node (lf 2214846491) (lf 8265096218100487585864) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 101165807894560) (lf 15235375299) (lf 15235375299)) (lf 13503584176538449985582) (lf 15301640203)) (node (node (lf 88858040197222780681601030) (lf 1103472078591655956) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 44535388921925) (lf 134156258083004) (lf 9150422813661565763608))) (node (node (node (lf 1155211) (lf 112162400469046) (lf 1155211) (lf 1155211)) (node (lf 11215841098488869093392) (lf 134705073340504) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14899970250) (lf 3547567)) (node (node (lf 117108257235091) (lf 8265006136212335362102) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953559213) (lf 738667310608580620) (lf 12953559213) (lf 12953559213)) (lf 13208400242012121219110) (lf 3424627)) (node (node (lf 1318945) (lf 8412724216084984234060) (lf 1318945) (lf 1318945)) (node (lf 125908377215173) (lf 891802891542118436) (lf 125908377215173) (lf 125908377215173)) (lf 811091) (lf 918836587893719098)) (node (node (lf 1333091880732491784) (lf 101165808132128) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 990904631520952460) (lf 3211529) (lf 8486457120597125791768)))) (node (node (node (node (lf 1597587) (lf 13690830888) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 1103478676869480486) (lf 26941055082509) (lf 26941055082509)) (lf 16040714439) (lf 3244315)) (node (node (lf 647199) (lf 123158187999296) (lf 647199) (lf 647199)) (node (lf 11437512784544503578662) (lf 828755799051681800) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 12913288357932668928030) (lf 3211601)) (node (node (lf 48930482233353) (lf 1008906380545622070) (lf 48930482233353) (lf 48930482233353)) (node (lf 1581121) (lf 7305649324896429572116) (lf 1581121) (lf 1581121)) (lf 16711983305) (lf 3408255)) (node (node (lf 2886000675) (lf 1103472077786349576) (lf 2886000675) (lf 2886000675)) (node (lf 15503843527) (lf 104465953325118) (lf 15503843527) (lf 15503843527)) (lf 8121147447) (lf 8456585227))) (node (node (node (lf 11074117765) (lf 1117015860944044072) (lf 11074117765) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 1103486374122078256) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 102762974726248130400518164) (lf 3227943)) (node (node (lf 3288473613) (lf 125358016593996) (lf 3288473613) (lf 3288473613)) (node (lf 136902151184567) (lf 891787498916200456) (lf 136902151184567) (lf 136902151184567)) (lf 123710025212065) (lf 3318163)) (node (node (lf 12550627475) (lf 8486421113790339317824) (lf 12550627475) (lf 12550627475)) (node (lf 869299194305052832) (lf 828753601236353050) (lf 869299194305052832) (lf 869299194305052832)) (lf 7315693613) (lf 11543085067)) (node (node (lf 125905692565637) (lf 1103473177566429196) (lf 125905692565637) (lf 125905692565637)) (lf 110514274869385) (lf 1040507) (lf 10201415704))) (node (node (node (lf 79791760605869320014209030) (lf 8412616112101741101100) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 16040468655) (lf 1103503967247908926) (lf 16040468655) (lf 16040468655)) (lf 66526426865689) (lf 3424567)) (node (node (lf 1812111379) (lf 126459138850916) (lf 1812111379) (lf 1812111379)) (node (lf 103916399583387) (lf 8191020978444014092300) (lf 103916399583387) (lf 103916399583387)) (lf 1876069) (lf 3539303)) (node (node (lf 6375596059) (lf 954873080621727816) (lf 6375596059) (lf 6375596059)) (node (lf 46734412161093) (lf 828753601907441700) (lf 46734412161093) (lf 46734412161093)) (lf 131407076245678) (lf 868363)) (node (node (lf 100067236438178) (lf 1103486372243030036) (lf 100067236438178) (lf 100067236438178)) (lf 59928820162573) (lf 14093884496544902398014) (lf 8412580072309605793816))) (node (node (node (lf 1155085) (lf 126456051843126) (lf 1155085) (lf 1155085)) (node (lf 11879702701) (lf 6051198663690790535176) (lf 11879702701) (lf 11879702701)) (lf 1810525) (lf 3162439)) (node (node (lf 116558434312338) (lf 8265042165009354391606) (lf 116558434312338) (lf 116558434312338)) (node (lf 69823350956091) (lf 792710506137124876) (lf 69823350956091) (lf 69823350956091)) (lf 15504007335) (lf 3424633)) (node (node (lf 6510092321) (lf 1035940072937799756) (lf 6510092321) (lf 6510092321)) (node (lf 125908377182341) (lf 792724799788285990) (lf 125908377182341) (lf 125908377182341)) (lf 2023669) (lf 1008911876090232839)) (node (node (lf 58827831877675) (lf 134700912476192) (lf 58827831877675) (lf 58827831877675)) (lf 1062970472097415308) (lf 3326217) (lf 8412724187497681911832))))))
set_option maxRecDepth 524288 in
private def p26472 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b24357469b8d921a6a346c6c90d1918ae364862a8dcf1bd437346dd8dea1b7234cc6f50d311b4637a86d08dc31c7437046d78e3a1b5a336c66d0de51b0633686c08d4f19b435346bf8d7e1bc235ec6ef0d791ade37786b68c671bbc31945e58e16179233dc70b0cf518de38586368b931c642e447158e2e1722387c70f0b911c4e38a85c88bcf1c4c2e4400d8bce00322f2c5e5001906b62d481ac97eb01ec5fa4bf180f62fc25f9c07b17e508b603d822c812b01dc04a409180ee02421e9c07d07a5085603d8214841b01ec106420f80f6083a108c07b0421084e03d8212888b1664222408f80ee023a046c0770119024e03b809289df165c27744478b32111a221c599088511262cc84488b7b16542de414180f2050263bc12718ed2f4e01c8bd299ab15242eb4cd382ca04ac08a4cd182ca048c60f4ccf85ee08e2666c16502520452665c24901920c8413a4cb382ca04a46594c3d806a30f2326c1e904ed18862a683f4840b01c409d82050c9a188234ac66d0d2931a601b8c68999305a42604cc782ca0ab408a4cc5834209a4661c50503c1312601a8c489983059405b4cbf8026317a307c50b03c10286050860f0dde1af424e4cbd84ca157a65dc60f014130f60968c3c997300e45eb4cb78782019a31dc63b010532d6096806a996704540088c488d0700d461e460d8142183437c8683191d324661685f48c13028464886088bd7012403a85eb192532c61a583cc8d231c2c3484caf80f6096405b4cad8092028430487090bea016c00181ca99570a1c05b4ca981b20642653c0a10c12183438486f90bea1a0c02c8005071d19fe33f87090d3a10c2652c25b016d328e1d9842a8c6318c40c14ca1822e045264fc02701053276095818e8c2302843088c9b8d7e1bc42ac4c9984b2159264bc11705360452649c40300920d2c6494c958092324e1d68390991b32340504c918e121a742164c8f80920eb41ca4c8d8c1a17e402d46138c260282645c511038d0f3629483cc979b12d45e64c898bf21a82643c6090141321628881c29907085c13b41cb83960762640c04903d600ac02b4c7f8bf2195a63ec32104f531ee25a84308cd71bbc335462f814218bc0c14c29801a028461485e48c9f1afc3274c2f80f630ba33ec6f90cf931e60d1823c98ef038462346898cda1a2231dc63b0141182e30580a0979b02842188bcd0c1131d6631832898e70a1411e4c718bf21812100c2d104010c6612e831898df01cc1004c558b1e3152636c273065131ae38f86658e221992326c6ef0c9931a6092806298cf1a9c336860698cb034c11a828a984301dc06982351841318e37f867298c31efc07888ce98bf096c0ef4c5d8b6e316e2e486fd0e221c3a62cc25b1821315e5f684ba98ab166c2db42a1851a168c1504c538a2a239a37fc7010dfd314630880a08d531c443544c4f82da0c72626c28d060a0b52625c0d118291c6e38e871b1809312606a812900c517b606785ec988f05c415581148c931c243244c3d819e018a331c19f09e6077231fc6f90c7d18c631885f98df217e232ac71d0cc5180e38586028be7195413b45df8be6177a61dc58f0be6301261bc0730096067c61e82030c7a192e385864a8c83012c61e463b8c121c2430045ed80ee30da2f5c689014217b430945e38c7619042f185eb0bea1a1c61d4c458c1a028261dcc3b00b5310e1a380a107221834620c6f90d0530fe32086bf0d0d30f60cf81d88cb317ac32c4c3b800a0e4261cc55110a1305603b8c14986f00d40464c3580ae305e0508c170be930ce3778620983b307431d4c318e1218ea30ec70b0c3930be0d18214985b1c2433f45e9814218342f48683071d30ae050861d18531c2c3054c2786660c62317cc170c5d309618e825d0685308e052828a984300fc0464c1f81c2045260ec7090be918563858614983717ac3204c198e3e1b8e38886e28397190405085eb0c21070e0e18013039519560508655182f1c243044c15807a0232609c0a5014e0c72608c1a103bd303e2cd8c090bb9303600a80210381302e2d08bc38bba17ce38d85f30e1b1c342e443178b362f0a18ac31701620c52330c59906e6125c22145f18be219820d6c5990b7906ae0d581ad0b15302638d85f30df616d2355c4850d55301e2ce85b4980b166c37b42bf8b56165415f85bc9807069c0114c01834600fc0e24bff8b46177a32dc71d0cb51bde2df85de8d5705f425d457d8dee15f230cc7010d5517be2f7861897fb03641454bfb85d60bb414a820e97f30a2414080b697ef007400f84dc97eb06c4132820e97e7098c1064bf184c2083a5f7c4b917db1bfc38086c497d7004400f838297d30bac177807b0346098c107422d834608b41064be78246038407d4be585ea0bba5f1c2f70bad141e05480b3032113f61d084fd0a0e162a057c0af00452f862c884e717bf172436787010e25069e0d281a70b152f7621080b697b7100c2174bd981aa0594094819097af035409a80628d731c2435c41978246038407e4193832e02940c94bd5816206525e9c0d700cd2f461e18066979f10ac33f8bcd8e121a725e5c5c906461c3c38886709793163c2db84e3178f1bf4366c7110d992f1624a85d6978716dc2ee86fb17831c7438d4bbf8b1e11842dd45b98b1e167c2dc4bbd835209840f341f183a607c22dac58f0b69) (q (ReplayFast.packedGroup 6 0x1dc60ff87708f3301dc03d807915ca2cdc0a48b068f271d343b583128f031b9c2964775862637443a68c730ed71e043ba82ff0ed51dc63b883050f411db6588807d1a3e123c3b683050f261e626edc23f1b93003c00c81c69a9f353c2964c738baa174403b807b18e50c4e1898dd1015602b418e8dc89bb3170c3644dc9802e02ac08a8dc91baf17540938cd10679372600b8ae719a6371603b80791b8936f62e18dbc95e3370c5a14313815602b41898017022a028c03e80771a3e065457381271b8601e45a14ae780ee01e45788ae68e930a343a44b1180ee01ec1688afd028e2ca2578cdc91622051c578478185fa0c143c04b39831a1322573cae716711e4e22b87929bab17c43834dd38a761dc26e8c07d00f211ea3b7c02700b231c4380476d8eda115c3b74dcf85ee0a141a14dcd9ade10f26e5c58f0b6a1bf436686c90ae6138a584c5a90b792b9e584814915cd37260a1814515a52bce0a38af29b8f14f462e4dc596862c040a38b2c9b872c040a28b4c9b8309840d481e09b7f096c6dd4c0b8b7e14ec2a88c0a9b7b14ec0ff870d0caa0b4a0d7c1af0362162a6ddc1a103c1341e1a68d069b73036419c828a9b6f13cc1ca4db587a636ce2488478977301d4206868e837307ac0cd81b896bb12c424f4b5b96b612c425b8b5c96b72ee425a8b5a9b6305b417281409b5f16842ee4dad81b2059c05b4dab81b236a60b480b697472e8c1d98ba8841b068c1064da781aa331a38dc71b0df536965e385b69b47133c2724da187b20f5c56a4c5b98b616e26cfcd2b071d367616285bc8547034456d429d853a15c41514d9b808604026ccc25d0515365e36387148aaf14a42ab4d9580f6098c05b4d9385c60c526c8c04709da071a6c7c0470045363626c85af0b15362e14182f70a9a3626044823c9b0f02d405481e10026019a6b9c4171ae536161728bf29b0714b417d81f905d13606186828f05d135fe0c68493099135f626684e29af71b1c3924d798926175a6bbc49308850416071814081ff041400880fe9aeb098c18d4d7386a60e826b8c6cf0dc90e2e2a185d687030e0400a838a9adf1abc38a4d6d891e11126b5c5371a9535a635486cd09c215dc21e4d67890e0d941f242d785fe0b5a6b2c379089114be38686e10a5d358e38986e70a6135861bc84ee9abf126423c4d5d8c561c525f6cbed0b69356e38285b49ab3166c2da4d578dfa16d26aac4d709aa008a655c27f1955354e17a85d69aa3318c1924d4f8dce1c4a6a6c1a3041d352e03a80731a79352637f86e49a8f316c2da4d459a7e18a26a1c48500e201bc6a0c17f029d34fe37f85b49a7b133c2984c4f84c60b94627400780961a1c6208c1b188a001c0ec4d3b80ee034405b4d398022070269bc5d30baa0fd269ac49108f534ce020808e9a630e44648805a8613092419083089a5f165c0e34d2d805a0ea41c88d2b99220162694c035011d33360738ccc9a4f12ac23b4d2582d6039c0a04d2381ae2f4601d8bd09a43049c08a4d1f891a128c23b4d1d826e045268dc0e31a33058c0a04d17818200c41ee80829a2b00ac02d4d1381b2063a688c0b1031d0abe15382af06ab0d542c54d0f8d120e3a686c3370bad342e12e80d906660a2a684c165031d341e1de83a09a0b101c3474d0381a63052680c171016d327606c8c9c99ff0cd42eb4cfd876e016467dc5ff0d4e10c264ec165193933e60b98114993b0ce464e4cf7825a311c008806299eb05c412e832f05560c4a679c4090c1133c62008cc099df125c2eb4ced851e0bba675c17517b933a625b842a99cf0d1c1c74ce589e20e82671cc3f070d2f761358bdc99c313ac2c54cdf892e111266ec021038d336e34786130bea1a2402d8005071d336614b80fa8393069c0e44cd78bf2016a663c03900c532c619882c4994705c460f423b8cea172211bc23b0ba608da64fc34d077a0e1a64ac69d0855321e135831a98fb0b3c18f831298f70d341c34c4d8b9219d41924c3f86a2162a61dc15f0d1d30de34d8714981f049c07d4bff8b620aea38ecc3f072118ee037863a8397012c0e545df8b7e177a2f5c40b0bd5178e02685e2840301cc1004719818e328a38bc40718f51c461248c7c879b01d41e6470f80ea32c2331c04d0cc51c2e2df8c3a862f16fc18b4709880a3252380c06f193d1be61268c368deb170c62646f38b7e303a378c5bf17fd016e024805a80af012402b405d8092017202cc04900b1017e024805e8a671704299452f8b8214ba298c5c10a6114b62e0852c8a57170429544e58b2213920ebc04b03ad020e0378082840701cc101413b80e204ea1c9c04d07250e460268390879701d41e5438f809a0e3a1cbc04d072d0e56026839483bb012c0ee41d9809607620edc04b03b50f2603a83c8887f164c21f45b78b1e16da2edc5bf0bb50b4e2e182d285b3170c16c42d78b860b5a16ac5c305a916ee2c785ba887b164c21e45dd8b7e17722f0c5bf0bc1139e2c884e689c3164427044e38b22138a377c12b198d15f6380857c8db71c0436d468b8e021a2a32fc7010cbd185e38086168d9f1c0436746c98e221c3a34bc7110d2d189e3888626801b1be400646b58df21ad231cc6f90c711a3e3848c868cef1c2434746758cee19d2334c6770cd1194e33b86528c8f19dc323462d8cee18b230dc6770c351b1e36486c68d5f) (ReplayFast.packedGroup 6 0x71a767c57f0bad3b3620d85649d9716542eb423b84760c9a752c4911d4a11e238dc71b0b6914ce26885510a653b261ba83fe9d8f05fc22b8ec59aa216e2761c6ff18a93b062c7859311a13afe0b1818e9d7b0a142b24ebb8aa2144446b4eb98d923ade37e8c549ac717046b14d498b3615442688d490a653ad62cd8bc88fbf05f43ef4eb39196233c758c59116b53abe0bf814c9d5b159413285110abd3a967528d249d57058c0ca4ea98aca3a9e28b8cbc9d4b3a9424883cf07a201f417a813f04122edc01183ff008e0a1c1204ea5879e01f40448bb71a4931ae1328564976f081c09e80b68deb0c1437a8c6b0bb9280650084b1096e280a5adc5c10a6e133c6b14b598b7e166c6a34b17940229c2589cb13096212dc5ad843b162d2c4e5898bb709662d62751c59b0b3e2212750c8e30a6e23b274fc8a51d3b14dc4504e9b8b8617044494e999ab216e44424a01940212d453b452f8b8214ba74bc2c714ad3a5622a8457116d2cce2df85c111dd2c4e21d8b3309662c4a749c45708b21f026ffc0c71bfd1a4e20786929bbb122c6ee4d1d82e6347207ac03301e939ce0638e728ee3172c3b84e11818e38425aec40716b917ae06385ea97eb16245fa4af38a6e2bca5eec07717b939160178e448bcb012c2f24e9182be04ea6f0c5371bc13a3e2cc8de4837300ac0dc4db7882636da6d6c25d1b59080612782008e2f032c38b471181921c421e6c40f07991c3e205870e8cc7094433143178b1e0c5a738c0471ce1399e2018e669caf034c72b4da38a6e368a746c3030de1321e0ba8c8699ef035c67b4e8b81ae32da380c0bb0e01396627f8e58845b098c1164df5806a37d2744c013002a3a1e10780b507a5178e27985e29d0b17442604e83814e02a4107802107a53a062108e7f84ca02da6a5c28f05751d4e25184c08ea3375c66846e98ba214d43af85430eae352c374869b00ea01bc2a287511cfe0f941b2875306b6110a73fc54509161d4273ec1b70a7e35f26cfc25b03c907ce0db853f03e635f4322c6cd0c8903d621d80f4994f007400881c68013329c00080091b3d2fd617582f105ea2fd273dc0e10022007c1c38cdf070939e60d081e29cef00241c74d499a9216d2698c0c50bc50e4e1a383929997086466545e39a62178a0eec19f03b92cee021810295e70d946d14aeb95d62bcc59d4e7581b2131a5f4c2ef044e2fa25eec0cf17b939ce1db84b7086134a60678d2881fb00dc070812501f939c61138e6f89da068c0e24e6d82de0412735c58b187e39a626d80229813166c6044e6786920f5c1e44e658a0637f25f8c1a917e1398e0d782149cc30aac6274e5f81ce311a690c0e1054e348272ec1710635396e0d081e69cb316142c081ab04b6078272bc22b1cab01040464e5387620f7401880c1080a0d1c7028681188219ec350836708b210aa728cc41071d393e01d83c300c939365f1818e9c9714f42704de98b3a13346f485b69c0313cc7004e49892e1122604cc090bb5382e0cd8e0a9b2f365c25e422d85b608b20e0c1c109dd2bae0a4814315d5391e24883fa8bcb01cc0cf85e49c8b087c0414e438336075a720c17f09792ea61d68ba8974b0edc5d24e3f833e072a320c24d0c8138f638d8c549c1707a47054e3b83d62daa71cc497088538de267853709c52de65bc81eb17290e2e2cb838a9acb125c6b24e358b36176a719c485097538c617f8c049c5f0d2c1e44e2d890212ea698c00b000634c2715c3d5071131ce29f8c729c5317d4616838e9c4f152c2eb4d2d868e34b2551c1e903d62a8a712cc7f04ed388e18186f11c430c8c70fc6750e4d3876113828a9c370bcc19f4e1980aa2a225b2c1ed03d62d9270bc1cb1c2b002c1cb4e138a36071a3b8c5cf0ee138462fd8685075a383e1c78e0d800a0162184c1590611382e12381ca8bc7178c0ec4e09851e381e17a82ea9c0b0d1c1d3838e9c07066c700c25503b137fe2158cd799ae1a826fec41f074137ee05480a70abd37e60d581de8d270f2c2aa86bf0d2537de068808c83bb09340ee4d2789220f3c6934df5819e019a328c2030ca237ce33685548f331e642aa4df19aa216ea6f7c58b08360d5c1e94ded8e261b9c2954d8185e636026f5c7bb01e2232a00cc1e1003202da6f4c6fd0d9a13826f3c2f30bad37962d8858a8aef14f42bb4de3806e01a26f0c3631bbf133c270457786c2138221ac577086a13926eec54101020f9e389869907cd375e2d88452844b14fc0db82730449374e18183249b8b2dec5c38529171d370e2c78461090a351a6dec28d060a36f2639c1b709cd31766cb84ba960f12545834b41831a0d0a59bc6af08792c4636486fd0b752c1e2a2877295cf167c572c58f18b91e8e03b800f00f600640e3823e8f43124c22247998d7e31423c9cb0d028a2b223bac26d0ac91d662c78305062d1ce639c81b70eb11dce03e807707f51dae03e8079091e11ea3a4c17d16290c4e05680ab06260c7400b80ab022a1d2403b80791b8a2d0c6688dc28e9b13ec2c547498256049c57343138e9a1dac3a680ab002e045418987488ee334bc11f476d8dce199a3a4c7430ee60c143d1474385862c223a0c7130da21382189c7750e9a02ac00b8dd106260bec23f81150f26375c3a4876d0e820c143a1877100f601e45a0812b0f311d062c785c30e82374c2e4866905b2))) (q (q (ReplayFast.packedGroup 6 0x179c36785171bc222aa297c45716b10d5e2c988a1117e213c04085c90c5a3c946a0814f11aa05dc26242239ab617042c98b5b0a5e172445f884f0a9e194c0408775044502be05783571d0f122c45d4357891202be1e3807f03f23a1c05783571d653a2628a88e290c70bcc147830d05d5143e29d853910c50d5e03f83571d0e02bc0fc83c70a1d358e1458ecc8a1f164c5998d8b03822d6c28a8f1a86af01fc74380af078e3ac40fc83570b262fc459981c116b62354246847905be143a0e0c5930381143e5ad8f0f1ac63c6c2a784cb1d9e143a743c01d003e3a1a1abcb330b263a940e0c85311c2230c2a0836501021c5434d83e4815f3a24057802103630d5c1a781c0815f0f4c05781b1034634fa752c4570b263a9269fc4ef0a3a0e0a03fc07f090a34fc03f847f1c2713044644d3f891201fa4b9c489090a122c4b94c8b8a9e1dd2314c03f011d01fe17a86291a7e01fc765847305da0bbc14a828f1c263c7c645831a9c27029405983d3002a023c709823e98b705fc626407f98b6233c3148c5b05ea34fc64583c700fd3c6629b8eb899db0c0c626407f8b82227476088bb11a614e42e487130da201fc4648f230b2e232c2678ded0aee15444568517119901fe33a817f00fe0a3c6e9887898b718a462d8ced1d623c6446c4ced85ea18a469f8c8b1e3e33b42468f2308f2160c09e82e906363ac46eb4d5b8a7214dc45f4ced98b618a42e0859311b6237445e85391d71316e17a86291a7e322c2578c5b1ab60bd464588a511da05fc22b82f50b2e23bc77b8d53110211cc6764d5b85ea34fc3148c8b095e356a78fc0a7016a09fc1e9823d002a023a645c2851d9a08e411e83d3007e008404780a71d7a322c2af4d5b9a7e316c3148d5b114e22a444d85390b36115c2e085931a8d3c462a888a29ab7164c6ad85c111e2231429c85c90e1a01fc5e0828f0a22220c47485511de1356e22b817f0b82164c6ad85390b921b246cb86fd084e16e403f828f1d33147443a407f8c5a19d40bf82f517ca0ba409c82fb1a820c9c03f826d0479356e22b817f118e166c77b8877051e2f9409c8d5b0c563abc078810d0f69316e69f8629078e316c46c82f51d313b1629c853712ed3a662e0859311aa22f429b8e9898b718a462d88ed08ae164c7884c5b9a7e18a41e38c5b05ea17042c988e31d42231474cc7150e260d9434d86d107ca3c546d14c5b9a7e18a422b8c5b1152228444d84cf06ca2f1a62dc17f08ae164c17a83c718b604e42398d530b060ba417d8ec51d32166c2e08f27117d3b162e08593118e239429c83650b923c7c33a826d064d316e17682ef05f60a3c7628c5b1d3221f25e3ce4b178e356278ac1b500fe08fa62dc5c1118e221429c8c5a9dbb22fc46085511bd93ab62ce85b69a9323644528ec7110134fe78a86290a3634fc46785110a3607e41e38ec111763b744664d3f9e2a34fc2cb8f2311da23646a488a5050a3ab26a4c8ef0b363524756cecd1d593c9e0bf8d470b6a1bf438286270d8e35041ef84bc9e4b04e423c4d4984da3522791c48d1aa5352622b817f18e934fe78a859703f218a41e38d53091a352429c85931dba144447488d708ae34fa6a4c3c7118e231445e84571a9214444604f21827e11e26e3c5bf0b36371a78fc53d0e2a1a6c1f2807f048206d45f04f1d8a7a37a278dc8bf11c2237c76ec5391db935be6b7843e9e2b18a47588edf0c523ac478a8f19891a354c78bc57f08a53c4647088ef1e22230a78ac3c70c5207e46c58eb30b263c5446c88e111de230c22b8f109e2b164c5ad8ea508ae2352774cee911dd3c4629e8b589d4b3a945ad8b5911c93c3e752852e9d630d4c20b83d29ac7358c752c5391d6222fa6c5c8e31d6223b26c4c5370d9118a67528629092201f417a83d1079e11e409f813d19563c3c0de82388c53124426086289a8b1704267853716272f7c271462985ea12447658ec116663a946c58479027a04e41e7807d1a8a18a446588c9113a14dc65585c9047a18b403f8d408c5301f475283cf05ea124423c8d8b1a8a3b2c7608b33027a18a446a84cf0a6e32ac38982390da206d427146299d4a0bd403e83d1079e12447658479027e04f46c58f1105d23b0409c8cab1b1208e411e80a706222cec03f83eb1d562c4c78986291a813a6629b8b588c532ccc314862d0dfe172474c8ea09e2722a474f8b59114d3c4617a82951e1f32ac011808b0479351617a84911d96236447788ed119e22942cd845705ea124476588ed027204f4655823d00fe35146a04d8b89220f3c17a807d17c6362c2c1847905d204f418780b69bdb170426785371bd936266558d89016d3c3626985ad0b153c2e0bf817b0ffd34fe2c785c11ac6179c2b68d3e9df7125c77d4f0997da12ea783c07d08860d3c01180e308893c1617b8eca9e071b943678dde9e03163c2c888e29dff346c2614efd88c22d6277dc37908853be60bf8ef786063b125dbc13f0412125c5db802301120dec1ff4ef5980e23aa69ec5371a7931d663a85b49de70b345054ef18b460c0c2ee4eef99561592776c5ad0a1d3bae12c8c6a9d873b0c3904ee986062202773c4571a8d3b962df8eb89dc70bec2ee4ee19aba054a76fc5a908a53b762688d629db7008c14b858a9db30ad418d4ed785f638f276ac5510de52e8e5d18aac9da714dc4a34ed1802a) (ReplayFast.packedGroup 6 0x150c2a3848916660702079cbc70a5e170403f83c718a60d742a28543078e12240794c538a8a150c45f80810a8a150c45f84870a6a0f1c6e6869907ca0d7c28b88b0978f2f1c297c52f00fd2f1e2e0807f0a8a150c1e38c53078e01fc5e385c10a8a150c29a84d10a561b9437386cf1b9a39f41ae881e9b9b164c45f84870e252f1e2a285430b822f1c2a88c5391820d7446f4bc78b82231c472835d890e0d72297c5450a86151c1e3884f1092215c26783650a5e0d9428a851710aa211c22d8bc68a5f151c2a1884f099e15144248535187214ac76786e4864f1b5c37d40af8a6e14ec427407f815e1244260852f0a3614bc193807f0a3a212c59988cf11a6232446888ad0a76166c6e1452f815e1244260852e96b706dc410452f864e0f1c469852f119e232c4648591090a356a297c3c700fe0c9c469884b119e232c46488d11d8214fc2428ded0aa223345ac84611e3e22b2193c0af0922130403f852f064e2d6c6298dcd1d13146c47646178ce6185c0904dcd966612242c983c70a761c4c37381fd0a3614444744c538a3621525adc51b11e114be03f80af09220c9c28e84890b2e379c2c98b330a5e3a247548c5311b222bc29d8b5a98a701fc28e8ea908ae05fc77b8c531b9a2202629c53b18a53aa6426845702fe3bdc6e688409d132ccc2c9885711ba23bc29d84570bce1bfc744452f8912164c4548845114a227c29d852e98a7166c2c98c529d13301c28888ea9b9b14446b98dd69a230364688828a9a93164c6e64c5389023b9a193c0af00fe0c9a358c0ff13ad186e358861b02410c9e244859309220f3c03e8b33064e214c47788e10a7e179c3678c531a9223b42ca8ecb0a4222d41b185a908f20b742c584cb09c1352647788810b4612242c98b330d921c7c2488e89116a352445282f31bce160c23c813d17f21594754854f1dc60ba26a4c31f1dd213046a44e879dd22292629c8e10a7e12242c985e70d9e1bfc74388ed105239f46294e8789123a1c744851711693a262c98b5a9d0f239c603845f181704343df432796660f1c7438327181614dc244859309220f1c7448ded0bce1b3c76a85171e1a0bcc7658edc9e1b14544534ed59daa16542908de71e223c6a744c4890a6e164c24883cf00fa0f1c6f685e70a9e1bfc3678e890a2e378444c8479027a2fe42b24e899d12115c7864e89980e16e443f4c0b878e0c9c24485930922239442788a10a760bcc76588e30e261b9c0fe88df0b26145c4588b5b88b62d62193cc0b0a6e12242c9849116b637b42f385c90dfe1b3c3168e89064e13140bb8d451bc23ca410e8f25029d0c9e2c984890a6e172433a85e70d9e0c9c28b85150b26122429b85e70d9e3b766f088b6864f30e477a817f1daa148478d855110fe22cc1818363064e08646d14ed591e215444744e899dba145c76a84c1115e3c9c43d4c0b8912164c472884f10fa0c0c29d8c0b0bce237c37f851711623a24793c45b0b713c7e2d68f1e9d0f2ccc7434f239e2222a2743c491078e3a1c79185370912164c6f685e70d9e3cac7934f2d82fe05ec3dc4f2b8a2e164c6a28de11e5206dc40e4f2990aa14844234f2798723c9c2a888e90a4237844594f2791d639f44164c399872215a791c5370912164c2488ded0bce1b3c76e85af1daa13046f088af1e3f0e6c2294ed58b26122429b85e70d9e3b5428b8f1b9bc222e276ec5371dba3c362608ef591ba154446b4edd8b2612242f386ff08ae3bd476ac4890b2614ba743c4890b260f1c472884f0a761c4c37381fd11be3a1c7444eb982f631b2743c5b309823a1a759c35b1bbd3a1e244859311ca238c42788d50b3614ec77340ef836203ba057c0af07c7122474340ef87c60f4a057c0af119e02bc03f83c701de144428d88d306af17040fd88cd1d820d5a077c0af00fe03ba752c54f0ac9358e01f809481df0f1c07788d3119623442c88d5b9bda154428a88cc9853170457247558b1e3ae2077c58f01de170445d88d31196133c6f685e70aa21b3c466850f8aee145c456435d86ca14e42c987150bce2d6c34d86cf07ca087457940af80fe02bc2c983c71666230c42985410102070438a869b07ca0d7c28e88b486af1c4c37381fc81df14dc28740af8b2602bc03f80ef03620f4c1ab835d0baa11cc176851b0a220bec42a88f1181623a21aec5971bce0f8a1abc1fb0b82164c1e383570e2a1c4c34d86e70a2214741ae81fd16b2116c459435790ae0d5c2ea848d08e62134176851108ae0bec76a88508363008400a81b087c702d40548d6286bb0f1c463808107ca0d7c28e88b886af215c0fd85970b82164c1e387130dce175c23c82dd03fa3c3442841fd89a2154429541fb8a7614e442440ef81de01fc6ad85c1078e07ec2678d5b0b82164c2f386cf03fa088e1b28e4a83fb231c46285151db907ee2c983c711c622fc42780810e2a1a6c1f2835f0a4222c2077c3c701de12346ad81fb0b26239429788d481df02bc03f83c704460d5c1798de708f2160c09c82e905f603bc6ad81fb9e3603ce6ad85c11d4903be0398d5b0b82164c47288bf109e1d542cd81fb03fa02042ef85c90e2a1b24316869b0e3e053c0a883e507c617740ad80cb01e603bc1ae840918510d5e6ad85c106ae3acc78dc365099e17042c98f0f8bce3b3e3678e4a9d6717046ad8357078e3a962c988c71dba)) (q (ReplayFast.packedGroup 6 0x10741d04f8992660bf44924f8785fe0c927c2cf4508f53e0e47e88ff08ae240a7bec5af0526162a47ccf7d11f13d5601480589e730b345b2c10d058d1a4e294869295432a845468b6516bd25164a282ff125d3cc644a81ff11d90a4e148829295433cc455042938526008a4abcf390fce11944ab4f3988be115c3f4492989063cd247cc929060a23e279ac42709791fbe79c87ef1eaa261a791cf2311493cc60f781e9152d26262d882930b15259e7c189671311245679a8914926f24dc49c894508aa252a49bcf3108b6115c49b4f8392e2263c22a899692cf116c22b89669f030bfc16947d985fa1f62550cb7d16ca2a82004c04d00113dfe02281009efb0c0c17f88f49ef712b423c499381d2162a41fc83f03a6264a7bcc2ff10313cce2db8c551e653dde7618e34886f166c2c88da5086e3b927bac3631ab53dce67c84528637029c052831a8a57133c2954f7184ba0c6a191c30306453dbe1ad8de89edb0d947b64b5b96b6212a329ce1f0bb9089673e865304493db61b189549ed70d846394e6989a214b226cc4d91cd118d635386348a1f133c29b850e8e37166c38d4f698a8a0ffa7b3c0cd08593c0e7818f5e9a7b1b8c1e38d3c97e30a3c5f88d4a9ecb01f405b4f638b2631727b0c5451d953d7e267852c9ebb0b042de4d5b8b82356a329c6530da93d6e0db87a48f031c4c26787808d1b074c27b43bb8da61a341dd4f598b223512579c5c10b262f7c5794f57807a04027aac46312b93d4e22e88ae9ea319c46364f4f8b1e2d627a6c3c706b60fd26bac2ef1aea0baa7a5cc19078e11ea7a4c45718b93d1e364871f0bc13d1620c83d29e8717043644f4183463aba790c45506be109c21e83e10d321ab20fdc1fb1e42214a2d3c30d0b4d0e0e009802107053cfe2b78d489e733ce43f74f3d88ae116c22f87e89e77167c2ce89129e73116422e896493132624230895e9e6f262423287fc9e6b247422a89029e633cc44a14f338b3a23aa74ace95116e236c22a88d09d2b3ccc74a846111593cce457845b11913cc623089348ff7243c22d88fe8fdf20143f784550ff53cae14a82e89247166c2cf859d12453c862a088c29dfb0bac176807b05293b7e03c807b05d90a5614a829700453abe12c820e9c430d3c1e94d838b2e0a5426b858a8d3713442a88d831b5d169e2d88d4a8a6b38842ee40ef80fe123c26080ee829b05f40a640ef81de3b7c077807f0cc2145479840ef80fe123c23c813902a216641e385a701de379c29a85470a86230c78688531e022ccc34d40ef8b4e01fc24784790272054447688a511b23c3407788c311c214f42c78b331e55354e2a38d52976f121475745a782a201fc24784790cc20f3c1e8807d1df623642d383eb176e214c47788e111da3c0445a853f090a3bf25dbc545027a0bd46558bb70479169e77a807e82a305442d38edf9d623b7a2d3c07f02a2123c23c85990a8a175c16e86611e423bd41bd859900fa3cc42d38e6a9e6335cc76f44db8b5e136c2c5412180aa04825f8cbf105d13c9e17782eb04c6083a588c58f16213c662cc8545092e379a789c4270971351e2c78d469d0b163c2e08f189b17124c26041518b8201fc2cc83c7091e11e409c8d8b1bce14d42a385430a8a054478088c510aa122c34d41519b163a1403f848f08f216646f385450a86151c29a81390b820f1c0a88f1300fe16642478de70a8e150c2a283c70b8211e409c85351d0a05442cd844306b63692789c54710ae163c6a281b7105905462c78f31117e1c4c2e486990c5a0542742c07f091e16646f385451d0a3c32788c34f1e0f01141c24da381023502077c07f0a8603bc2a18f1a9b17368c6c58efb00fd3bd624784429b4701fc2478da31b153ace28888a29b47150c07785431e21362e03f8f271d66123c23c8139078e21542608f2f11c6229c7508f010b82236c2f387151b1605fc367862b029a053c076821d08920d6c6d14eb39d6601fc2478f130b8e121479b807f091e110c1bd84c1091e110c1ad84cf08f23c842cc807d078e3c1c14a8ddf0d961b842958ef50b5a39aa789c4c11e191a6e38a80810c561a6c0a84eb39e4e02bc03f848f08f23ccc759866111323c4c260889e9e27163c2308f129d67163c24785c10bce1b3c79a8f37091e3acc2214f378982235279ac58f0b821c54315848f08f204e479b4f33815e163c09c85c1078e130438a862b0d363cd47998f379d5e03b42224f3391363ccc4224f35909a22f4799c08102a30f940a8835b01da1122798c8bf0102213a797c48511b53cae38a862b1e563aba4bbc48512ed3cae0768d6c92771214245893a92ef122c4bb4f298b5e39aa793c54700fe3c6e2478f118b32354a786c485091622f2773c48b117d3b8e2478047008611220d8c54303613b761818bca9dab165414785ab0b153b3e29d86c89d7b151c75e4bef97de3562754c28f05e1369629b8da51bbd30660fe8c190a5d373629f86c8966f2cdc3694d5b97be377a629c45506c610f25e3c6cf0ce52c8e0238386963f05dc263452f8aa216842ed450f836e2f221aecb19164613cc58f435781e21f0a0e0c517117103ce24a84c080ff01fc2a3854501e6150c29a83c7166622ec46788d31196122c0e088d10a86232c2c888cf078e356a0e0c4cf0b2222ec24585b306ae179c367850e81e701fc1e380f30a8a) (ReplayFast.packedGroup 6 0x10e4709827d025604a44d38029022e295406380590bea17ec61686b709f20d6c21d8469096229641c985f1889a0f121c9c5970b2a148c22684f10726294227cc27d1c2604ac09489a7022e00a452a80c700b217fc35385f5185a40b452784f9203e31ea27cca550afe2944229840520423f0c2168a5307aa3d1221cc9a7076e295213ec5cd0992384c08686df0872301427c8e1301da405c1898595026e0b1c36f8439180a15fc2f88457021609f422945f18b2a405c70980ed062604dc16386df0872301446d882b0be2042c0f78915096e0a144fa49158b2a0b1c48a8a46980b165c2ca8c0508ae3376471882b036e2152602c59714e7208c46a81b7109910e636f843b1c26405c08b85970b2a166408684390386267c4f78a0f0052030c8178e9507460ef402c8a11142a17d42ff84b7080a30b435388db11aa0e5478e8ce8887340bc21c458d808e33741c344399c2603b480b8595026e0b1c36f84f908723f3c2bf84530932165446d82fb1c7a237213ec4990b2a236c2e784ab04fa237476b833e887310e422b90230b2a16346a288ec8be3267425b89ae89f3384c07690170b2a166474a8a7310f6236c2cf859711aa0e341898137058e173c411810b07320e6c13e88d7067e074c26682fb09f217c414e4a73889a29ca48ac5cd0afe09f42558477082e114a36fce130dbe166408688788dbf1b7c2c0857f0b06173c2ca859905362344229859f093216dc37d8bc12062234c60283051eee22342a782e91fc23bb448a88cea06316642ca88d105f638f446946dfa05e16642268a73119117c62f886dea02f384c80b843b20620f0c0968a4ea06317342648c7aa02f384c818902f202e384c25b812d14a940c609689f8a05f173426450178b322322709d02f202e117c23285cd0b32384c2cc84a31191405e0789016a05f16542cc87b71d261ee4816c4a30b9a1302648cc911f8540ae1da83b714c940a6044824094e7280453989fea04f30b433c4bcf880a2f3c7e14a73896612dc539502587d60e22811c5970b2a238a810cfc3068a0d3c1c7840514dd407e1de8a4ea03b031c6e6501b8606354280ac01b2029406607784769ab714dc6ad4d518b3e354263dc5950b323a524c1c5970b3231ea3fbc98308ca1fda80bc5950b322342400c45708be2002189c5830b9e0c4a80ac5cd0b2e16642e5800f00fa0fec1c44313986e0c4a809c38113553efe0198fbe8d1b16943464bcb8b862f2a808c2671bf1403e69a8d699cda11da6abcd691aad403601e8094a00340042224fab88423eaa6eac3050b3e3edc6ea8c5495fb05bc57e4fb783a63eda805c049018a091465d42759fd607bc13a50098b32123c2eb50078ba2175411e4091806a0242607c445181e110a802c59b1b49400e3d08493200301142214fff860a0a341694ffd81c611e20edc25303b5178e20985e29ff702ec02d4ff982b2032c3094ff784ca08527d9c5a503a63eca70fce1f1ba53fd62c984890d912c2e56e8b0b028a2c527f9c87d036e21027f5c02b1fd53fc601580589fdf007407d4c0f81c201146074fed8352330a13acc7f04e913fe27f858a9fd707bc02b4fe9804e01627f3c3c708ed3f9614682d49fc705bc0a04b038812104c5814fe1835209840ef4fdf806e04027eecfdd129a05f43f24fdd82fe05ec4034ce9875633a27edc34f1e89333e2a38cce9fb309a40f24e25818a389402d4fd7880610b27eac48901e210fa6e5c5911b9615b42b58b128bb716742a885da8c37186c21f4fd3892e0ffa391c6dd0e453f462a78ebc9f5f163c2458ee489c7133c36886e71f5e138a7e7c2f7050a0cfa57fc04715fd1e062c887809f9b151c6f34d31848e34c2613c167184d32360248c8c9f9706ac0f14fc98a16341a7e3c4111c093f1606a84c89f87102c1a5838e9f8305940958190865b0cb42eb4fbf868e0e9c7dec43b06cd3eee24784789f73031402d4fb7851a0a7a62bc46118ae301a784c48108ae3c227dac48f08ed3ece14682fd053d3ec629b86cd0dc635f47d7cf5d036a07e411c4f5f86b60f12708c4051c2114ae29b852a9ebb14dc7af4ddf8a6e377a6b0c5491ac12f760ba8bdc9c8b02fc7224f21891a3c821fcc5ab1eb90fde1fc85d107ed3eb6279871d1c0137361d9802d00b135be2c88dcc897312e46bd86f68507164c6b7427d850609f405b4d519aa216da7d5c25f1b5538ce0bf8e328f0f00ec03443fd80ee01f41fe4091819e0242397c2ff11111cb6397846108ca1cb2397c72f08ce1e1a48ac55111991f1617f87c48ff71fec48a4f898aba08524a7cf89129d2e6626b8b989f3308fc120827f04293c8625184789b2f0de41ff4d3f8b86225a61bc07900f60bba5ccc5431a7d0f8621384811e420f842ba8c3696c7150421384831b2d2bfe03e8f9895fb05d41754af795ee2e6457f821d16cd2bde57b8219043e2bf257bcaf704362d8a7d4c2ff05a93e9e24084bc815b028c056828a9f4b0aec08682cc9f470bf44424fa185263792108c25904213e7605a8f9c9f3f09cc0fb4c238162308a7cec0a905153e6e0b580e7022934e600e8d389f330d3c0114bed8b362fb269fc013004234fa7cbc28504813e566fd8564968b2cbc5a2814316ad3e4e1428239067e3e4613182149e633cc442a4f838a52080a3fdc7fb08c23e0a7c7c26703c13e36135855e9f17)))) (q (q (q (ReplayFast.packedGroup 6 0xa1450789b9022e0e244e589c71b9a17fc353842d0802101c6d589d09397022c11a82270ee21a4c507828513720e2408b80c70b2e166402381c7034226fc2b089d30812327c21689c90d4213cc62085f91c1a1c221c4c5970b320f544e580470711272e1ea8117018e271c1eb8dcd139617d42b08c2d13a63ac42048ce71391283e349808b046a089c3b885971b921b7c08385cd0b320a1c13f8547042e284c1ff8a0f07b20f7403f8a62941f031c5074a13818e165c2cc804707120f54507c7010c0e1a9c678842c8d27022c11a82270ee2041c2cb8599050a151c10b8a0f0d2640bc02383a307120f544e688f381761dba349c8f3046a089c04585cd0b2e16542a383a30a46158427887c7139a28ec1ff8a75075209443498a6a91e7022c4e68285020e08d45078217017623cc3b74a0f8b2a166408b82cd1b3640dc08e8a5691e7022c47989cc9373165416689c491e70f540458235044e1dc40838423884629bc1ed8a64884717342cc807f87a63d14059807f028211e211aca15011626f4013823501760a14300811700b217fc35382170ede0f5436f85970b320a1c1ec83dd1426283c1a7842307122844022840513ae10c40a384af1d5627aa300c5951de5108e1de8235011626f405d85970b32085c1c0856107aa286c3808409206108d604589bd017601bc2a385cf047e01242e685970b2a166414382170746148c2b08a1514360ecc1d68409141e28441c0850b07aa0fec5028701082e09543008caf02aa1a3a045c2351372108c04583a30766260c507408b884626e44798235045629840458041141e15845038a1b1d6210245098a6986922892530c423137223cc11a822b140e01cc36f80490b9a165c2cc828704fe151c04783d50ac2327c50d83f50812094420b860902aa34ea211c561137208d450883ad080a23cc1158a07050e286c2118a35142614a41a58d3307aa26ec2164a358082165c2cc9024884708d41158a07143609444dc8a11075a1014479807300ee1b7c13f8285141e00b41a38a251426108c20c8daa944b0f5c7eb852913771a7c34883ca884728644dd8a0d1b5a309c0778422937701242ca81610d1e17d482249b9846a2852479c235018e285236fc27f050a1b7c06180bb13de31944dd46df8b2e16542a3903d13720e8c2b0852311e608d45078a1513061b7a479c7c7142a0edc50b47c78746173410b822711e629941ff8a3514d20eb41288a610f8e142c7588601144a298c324819f1f0526e681e81070b2e166413f8285042e26e450a8a6513fe31941138047207e27343b88e2b0edd26e681e81070b32410482489b913f6271c0a48b3b13c126e611387710b2e16542cc8285042e011c1c483d5137226ec81d876e9373165c0238599044e1dc41c483d5020e0a1410b903f16761dbc4db802900b217fc353904b028626e2825c717085a2744200816f1bb541262cc89ef141e26f40a489d7208701140815041a07a165c2cc8235141e01048209025869e4092820d03d046a283c020828513de410c08385991426410402c80290206275a820c4030bfe1a9c7398a16a07b09fc1428217005a40f48208235142a0ecc82180590bf217fc35090491fae284a824c235142a041c3538717143211d482489eaa087165482150498b32050c4eb9047807a040a820c217050a09fc81e802d06b6041c2e685990a8e0ffc82089cd137a0ecc81f80590bfe1a9c38b89d11fae272c23a89b902862cec4db4fd787ae3f5a820c1070b2e1654142821720820e8c1d983a90a46158450a8a7514d613c41138a3b04a21a4e758869314dd410601685952082285468b86050bf2411602c9043822e3bca820c02d0b3240fc02c85f70292180c59d8d1713c940fe2cc81170232366c81b503d805a16544f789ff18ca0ecc4dd8d170c0a17e402c903b822e0b344fc469386920f6c3494ddb8b2e173c1438547195632bc03b8dda820f03840835039895e33f452a4107850a165408382cd2072295a083d039050a041c74bc5951d2d40e6142827d021240de2ca82cd13b933f60638cfca06b09f44ee50338b2a0b1c4d3503198ce10b24fec3d9029227f2817c5970b9e166411f8771164540b66e08dbf047d408e2ca82cd134d1dc601080150ee1260e020898291e717342cb85990702011c1fd834f070d1f1e1ff89c714c23ac438083d914c51f162cc811701fe063c16689f9023227722abc2510aad1ea63e287c68f4f1ea43d3483585fe0c0c47944b9860a12e23d4c17d02f620d23d3c7a902fe1e9a810c0eb02811f9e21d83a70fcd387e06b8ded8076019a585c0d700d50bb603e807b00f20bb42ea847a87fb15241fe4aeb95d62c2a1fec49706f20ff262dce1f1d192cd61bb8442961b16446f64b05890a316a3c9c79316092bb65768b35028e2c3280bcc411f8530de1478c369fc701ec03c828f17c93cae3448ff89dfb01ec03c8efc9e3b01ec03c82f505d93bf617982ec8533008400f82989d97151c7654ed78b8214e424586c8925b1214244892c9c27007c69a8d459fc611da4a1c485128531ee17a8c0504123caa602c023027e3bf2329c2ff0ca63e1a521c4850d9129062cb85991482327c521491586ca377a27cc4f911a11b7e1d68a1089f30d9446244398b9e172c1cd839917f20cec7c685648727031c0628a4684fb09f4709812b0252) (ReplayFast.packedGroup 6 0x4a414d8da7199a2b224fec3c113f933360cd81d703d232fe2b08ace93fb03544fe481183de204265cc2b515a509de122821904ed32c60ce824d03d6076263ecadb080a101c4ab8ad68c7b26dc202840715ae18f456f4275848a086413a8c7d18dd32760af815b158a2b1c6668a6394c629ea5e6c40717991f9601c8ac903d21f9456747d987821f62640c3c10a16361c1d0400f801e01f40518ad900ce2b6c1e0808b15ad319606b80b6984f0564124868e983b2b14167814097e701cc1278c4497af07ac56882ad15952ed661f8d8e8117278c06590170d42022c56e4b318ac22b82581c243048a091c1258acd15963fb45704a7583d2066c1238405009a0334210841b15be2b6403a8a75158e056c560cc451882278c7e14a7580ea101402689e31f861a1c6208c1b188a075c0af829b199a2b12531c9e3159e03340f7802b00b617d46168a631596260c53a4a6393c62b3c06681ef0056016c2fe86590bea30b453184f114ca29d6570841b1f862b62532cacf03de03341258dc104ee08645664a6399262b6420d89d315c129861978ad093f7284c57082690a0a078400989fa9427153c509416782ce344a509cadb025205945098acf1a26296e19c8ad094a717645ae471d994a32bc565871d1599284e570841301aa04a47278ad5068e278c1c78c410d4205940668431095e0642507c0c700b527f6035813515a127ee5eb8ad093db033421849e387562b72326c2190c991bb647c8acb03421bb462089d309e2078c4f0c2ad15a1274e1d689d188260e524e7ccbf00cd27366088ac88ca3094432849cb86960d2456b8ad513930efc6f649c780e638fa4e2c1e9137f2b2456d88f989e6104c066898314f62b4465c8add158e022c1d588f90d4126e62798413188218fc1c8800b1c01260e066825503da1be61d685e285c307a410c86f8845b091c02581cb1c1617cc0cc819f1592085c566822d1b0a2fcc1708f2692af113456f494f9cbe2b421f4c15708ea2b12196c41900fa0554202832d072231043508f6707aa3d1423a801f158a05740ab8ad3158e099c15a80b71cba062408a432d82aa26dc1a283471e8a2b5424883e908ea2b140ae815715a62b1c133832d1db1249e0288ad091f331041ca48f795ba0eac56d486795a21fbe096866394f617961d78adc80a301445638cd30256039c562815d19622b4a028c15702b605645628adf15a63e6c08b812d089a29ec56e8ad7075e014462085f91c1d014622789b70cae01448088aca80a311347308acd15ae3e6c0968a7b15ba0ebc08b805115c2321c18f832f159e07b413d405180a236dc0028d2a80a3104c279819f00e6095402589b71f5a0e440f681eb0d021a1c6208689159e2b2460d85ff0cc60a6c0288c450fde045c0958d2d00b22b1c56a802502ae056c0ac8ac515be2b4c03c80e7089e0cbc0d38d93187e008a028c0c300a22b1c2f280dd19a51fbe7cd8ac502ae1f1e64e8ac68e3b1f941d18d2315aa0f0456b8b0309e60d1c38e87c68fcb035c3ecc7c500d51f1e6918ad501ae01cc12a804b09e6198c2098347053632cc5638ad119ee04b4569806b07460e447958ada8f8b04b4568439789e60d1c20983968e9b14043a647a9877a39923b8c77115760eb45da4771874a0ea4560476f8fde1b7e4ab8f3d08ce11843f946938a7e14f4433463d889606aa31bc637084514362868fd88c6f1f643f244238f521f4a1edc8f9129d0e2647b8305124d08d62038cfc84571eac078884a8407080c59883db15b5080e1ee83d715b106e60638cd71fad041e81a8a5680ff041c142807f204604348194107850e0a146348107025a2774142828718d2041c0968202820f1654166822a8117101425b83ab086101fe14285951e720a1c14281071a12045c083807f00ee022c015828704fe0a14660816514ae100481c8194820f01fc0838599050a06e47ab822ba06e080e13e8a56837327e4061808b00fe08ac519819d0092045c2b08a5514b6102410185f51fe237341d183ad0372293a101c25100e6085c324868f040605540ad85291bb6296420c8a528373260c528407f850a01fc4e281b9136e09f44e741b9824e26e203fc235018e06e4045802b071201642fb8603020e085c3b78d1707aa0f6431b8285050e0e240dc8217084608d4063808b005601642fb86031a2e1dbc083863d024e0e240dc8217046a031c3b783d907aa022c01580590bee180c68b81070b9a16644f0807f13c518f61ea85cd0b32052464e89fd00fe27ea31bc5cd0b32293c529807f869e01fa211c5950b320b3407f90370292051c4fc8ebf13d90e261438285022e26e42ca8117059a16643e280ff206e05240b289f8846b16541428235022e0b3452a42358372041c2cc8217046a040c00a8045139a02ec3b783d5084508d64f289cd029227fc64e8a548373022c2cb8595042e0e8c2b0852309e208d453a81b91452142c53583af14e106e60f58e030c7a18dc0dc42358b2a165c1d185230ac2022c14280c7076e0eb411a83890d26045c1668a568d2716542cb8523190228ac2858a6c87130edc1d983a30b2e166410b85f70c061c041ea838114cd08d627889b913a6272408b850b137e07ac6408c1d1c05022e2cb85950a8e022c11a869307120e8c1d985610f8e148a1c4c693018e022c11a82270ee2165c6e486df04fe)) (q (ReplayFast.packedGroup 6 0x39c5628071001a007c04b8adf082a026453d810915ae055c27883c10741055e4fd8ac7009618446288659138e2b34131871115a5042630884f31c1626fa04cc0170096039c5628071001a31146208c511836026456b84f31c2a380204cc01701ce2b14038800d000e02d4074801f136e02641d184fc813332b464684f1005a335a04bccf10096184400b800701ce2b14038800d18a2196460d809715a6026453d89fb0e222b1a04cc0170096039c5628071001a31142268ad70bca26e204bc263159a067c7008624802f001c05a80a701ce2b140068017012e057c0ab815d15be2b1c5698ceb13f636b41338ae114f62b3c56581ed089a2b5c2f285e2800f039c562800715ae02640af89568133005c0318205016e1af456382a307222b845e88acf08120f3405c810915a6026456580e7158a01c434a822c8d7b0e445708cf101ce2b140ab8695079a005c0318205016e02e404c8acb009601c400680dd003a32ec61989c717ae2b3234ac00715ae08140738ac500e2003400f84f1074211341e08add15be2b6c6218a7a800f0e4457083cd002e018c10280b70172026456580e7158a01c400684f308261a545638157000e385a34ac0b913f60a8c4f185e314f50f3600b8063040a02dc0848ad301322b2c074801f136e0f3456b84fd078229ec0f68ad1159e0aac197831a879b005c0318205016e02e40848ad301322b2c02580e7158a01c400680dd07222b844e28413159e36b4563815715a232ec67a8c33101d0e4610280e9136e1d342af42db85562b42102c10915a60264565804b01ce2b1403880e9001a02a4200866305b60e441028ad7079a2b84210841b0d7a2b6a1e6c9c5159e2b4467a832f17ca0a2a102c39101322b2c33182db159a067c20080a902122b4c02580e7158a01c400680dd083a105c20f8adf15b22b840af85290c26081434a82cf079a272c53d81ed15a233d4567439181ce0e4456b841d082e11f21c8cadb01322b2c33182db159a100402580e7158a01c4006839115c2108420d86bd95be2b640af8ac08723067c20080e7158a003470084f30c86271c344815f07222b7c1a5839788322b6216dc40102122b4c00682db15a20146155805085b70b6c20c801d01de08521c8c40113c60e4216dc0e7158a01c4006840101322b2c0258cbb18660b6c5708c451882037400e8ad9042a0b3c7488adf083a2b5c279834b11ee0e4216dc0dd003a108456f82db1d2104260738ac501d2037400e82fb02121af46198b5d08420e5c56f4b5d821203a44db874d0abe04221cbce9105a20e5a35ec66301ce2b140ae80991596012c038800d18fa32ea084c1090cc7043c56d43978c3e2b32084cae101ce2b140ae80991596012c038800d19e232ec62286bd188204245ae8ad7072e36dc56a83a30f0e198a5aec0e7158a05742268adf15ba17645ae8ada8c4b113456b461f842a381c107409993c2026216dc2cf0429026e4db85ad09fd026600e81de801b0034121801d03be003404c8ae104ae32e204cc00d04860074661400d8486005c00e80631596091c1268acf159a0034655820e801b2b2c1268acd0486007410a825515c2106c56c841f15ae0d2c2108adf15b609345668247159e094c569809b0132037400f8011002e0b3c14a82e505b62b14748861f0c4a1a547338ad517d22b240cd800d0056348c53d4d3b883636d2696c09d02c201441558ad29a13105c6848cd69a5732244f64d099a1229ea4a7c15f02c22b145698d09022e253a684c02d046b12c411a4c43809212c4203810f014126ee4db84510355080e2048ad90406310c29483491375341e25883b71a3e258a67bc15b179933c62048ada99cf102412b8c449983012c56680730bea1a3c56887c795a605643e34cb383da3ee2647c6a10e2d310e0878ad90406100c215460d9596066c56b8e010c861a2420984f311ee0e5215ac0c3023e016202ec64318621a242fa8391000a01720b5c3ad082605ac0b08ad3056a13c430642b5875a104c15a860d821e2b742588cc0856b13cc56582b51b3d05ae1d6810f0826013412880730d1e17d40b5860d09e62b2c6df8ac9005632cc02d460d80e60944209804d021e18320b5c04d021e184c3448c8e82ab0e94621406382aa29ec03183a315b6029456e8ded07622b520aac06315b60edc56e406399ce2b6c087816b02ca2b1c0318acb009605541298173179a2b7a087c0c70196043a673c17115a5335e6838ad4999b0e946734cc18cfe0e520b5c07102d62b125ebc215101f0b3c09d461181920314087cac713f629ea031c10f14f62784031410f9982043c0b28ac7018601240b98adf02e22b4c308815500ae17e44f08fe1159a2fcc2038ada821f02c405589b7005600b45648ad5034207840ef85af0566043c5da4237959a2b2456782370432203a031c0a50162077c009810b00c5184605280b10c2227840ef80130f8b1f140314611816229ec3088dbb17ad184653d804902aa13c4282850b15c22b5c209817102d605cc0b28ad3158a2b7c56382570bb201c4061861099832b7408f8165158d32fe0638c8c991f13c46474cb384b636fc5ebc1e517ae2b225e8c0d91981284e2018349079527f620286a1188238124fdc9fd15ae284c5708cbf15ba27ec2028ada93f703545e88ad513f62b2c5098ae1160638143438c1b1966) (ReplayFast.packedGroup 6 0x2b3c00d8157159a093456d810f001e29ec024816b013f06ac0ab8acd033e2b44567801b00c6027c3e3825d065e02dc2b0828b00fa2b8410b8ad90a5219420d5c157159a09340078a7b15a22b6c0878acf012e006c0248401083a105c20f8adf15b22b84696816b8a5201cc3cc4157801e29ec0ab8ad103d62b2456d810f159e025c0248063195e06ac738841d082e107c19c832f15aa2b7c56c8ae1158e2b4c1d9807504aa05645e6415795b6043c56780970036018c568816b195e055c200841d082e107c5648adf15b22b840cd807504aa34b40e5416b95a22b6c0878acf012e006c0078a7b0092018c5668073049a190431f8c1b037205ac05b8401083a31446968ade82d72b3403e873b02d62b620dccacd00e6043c0078a7b0092097c12e8ae115a61f1c673416b8a062b84294873c82af2b6c5678097001e29ec0318caf1ce2105c56a8ad9005a0ecc0dc4097812e2b5c00d800f14f6018c56d810f075a10140b58ad9192631043508157159a01ec6528acb0ac210b45708da104aa09d473881eb1591055e56b801b001e29ec56d816b15b2324c3438c1b080a043c0ab8acb049a07742f582118536249a0abcad70036003c53d8adb02d62b6464986810d22025c03181570e1e2b820b5c09700c601f46528acb15ae2fe40078a7b0ac22b8456d825504ea07ac5648563136e06ac566816b15be08442eb82330386303427683ff1e8908460078a7b04aa09d40f58ac903562b340b5846f15bd06ae12c8e1c812f2b5c00d89b7035617442ea82290ac22b8456d821115963964816823f0a12025c2c54211842e10040078a7b04aa09d40f58ac9044e2b340b5819f042109d60078a7b021e1be211fcfe118b208fa114c01b0ac22b840078a7b15b60eb40878f9d08020124003806304ea2b2c1148ac915a20ce41978ac715a60ab40ac8fe119422b347f885f917e509d60078a7b075a100412a8ad106720cbc5638ad302b217ac56c841915be1c5c2ec8c9b0d4908a66428dbe83572b5c4db82291f3a158c0d542298ac6085c00d8401001e29ec4db856115c22b6c2eb822904662b34564819d02d608463288adf0a520e5a0d5ccff15a103761d68a0e80372b6c00d856115c206ac56584f315ae13c406e8d7315b2103c0078a7b00c6043c1088259195e0a2c20e822715be2b240f5802b15ba098e1db84b119f6283a108c10f0ac22b840d58acb09e62b5c27880dd1ae62b640078a7b159a14a41018ad5069a3e2c56f8d0715b9080e20783b314d103760d58acb0ac22b8412a806315b60844657844d159a2b7c0398236803706ac56584f1001e29ec031856105020a145708adb04aa13cc56b801b07460ef456e8ad5005a084465780b7159a037403e8203066612dc5634211883a105c56f8ad900ea08da00dc10f00c633c418f800f14f6012400d8d73083a2b6456f807514c22b4c2ec81611976184c335866d0616155c1678211159903760078a7b07462b6c56e810f0812330415a80dc846f0ef456a8add001e29ec4a78c42803702dc00d83a0835713c40f3408b83560782007cadb13f62b1c007815b15be113456b808b07d22b62007c9fb158e018c11b8acf01ae003c13a82a304c62b8456f84190e3909d64fd8ac715b2022c13a8ad684c7126411b8acf1a462b544fd8263054a0f04745835315ba131c64083b1106e1f9456542a5880e08dc5678d2315aa098c0878ad7074a0d1c33f838e8547106c12f8c6484eb08dc56780d70fb108de0038063136e08dc56b8ad1078204b465a811500d202a4153801509f908de11b8ad500760f0c568812d00d1098e4fd8ac7096e2b7211bc347074a1014581810f15a201344fd8ac7000e018c0968115188e0a6c569838f0d0a31043358c45061201c460e400395ae2b2c0018ac9046e18345704003848e0134087840111f22b8420d842115b22b7c03a834b13c617a4003806302b62b1c4fd8a7b1f861a1c3448c1b0bfe017c64b8002846f09b453a8a62835309b4570841b15b2108456f89e3069601d4026810f080206840d48ac9159a09142f48c9d02c232e2116c9bb0c1d079e4f08d9e8137029c6dd8ac90bfa19642fa8649000e08b456982ad0dde026c0ac8ac6813702e4053809b03ce2ef431e8acd0546332c563422d814e36ec56480b900c60aa40f38bbd033209d45664205805602e415a805b158e07bc06c8ace840307b41238611000e018c2fc863f00be325c006415f8c2210c20abc2690a0a0062084c34d0f51037652d8ac6813701245de8e5b159a2b24039824f005630d204cc15b1771025e1528ad0802f2b6c2038ade8007000c02d400d83da32cc001c00303ad001e00680dd003e039c5628071000e005c04b8ae104be09ac1328269159e2b4c5668acb0c220b44025809915ae113456f8d3b15b23a442068c2a8133001c04b8ae104d22b2c1328acd033e003400880a704be2b3c04c804b01ce2b141358ad305a2184407482f1002e01c406e801d136e08dc09d86231866193c65d82010822085c56f81c5089e338204cc1ed0f8a29ea04bc007012e2b3c12d8acb0096005c0738ac500e2003404c8cf10cc6182a04cc0e7158a001c04b8acf04ba2b4c12c8acd05a2005c06e861d0275025e04b8acb15a203a400e82ad0136078a04bc007014e004404b81ed138a29ec65b8ad6812f184400b8007016a))) (q (q (ReplayFast.packedGroup 6 0x20a4291859702fa1efc08688811baa224c2488de6879b0c2446c846111ce301c38286c7046e230c1d185b31df6148a1cbc309090a2362116c30911b21d743af84f10a2e145445a88ed090a11846ac87050d8e1c6c604825717de08b425d8df31ff10e560c084591c590e463a187be870b163c772437b899a1a321aac5971c4d0d4628d851511c2239c196c591099a14f45ef85768617128c0794309891a1d4a16dc5991af10b4e6318f868567147447042a9892a1312153c8b506be23b42c78b331bb9025e04b8bba83933b8c0e4409b85ee026a152c4d10aa213da151c15b02b21c6a14cc5411485038e3b585990f42128c7908d1f2006038c2638cd11a4a1d441478f291ae50a2e14c835484eb03847b94223899a088a130c445088601141c2801f06a20d342298173024e04546908e8e84b31b6c346424d8aa239a211fc1c3038e151c63c423789063c4a119c5371ee908b6230842509362fba114c5051fb1084645583651159081646680f10f79080e24883fe8403179c2b984e083cf14b43b682d283bb32f47c682e883b70bdc2a3900883af35a423d41d581a2074601e808e839f3f740c98b568397115c6a341c5807201a20dcc5c31a8d06ae24b8f60835315145e241a18a6e1e020cfc0e710c505ae17e817b1aa1057e1bd8e4882af15cc5e4415582f637c2087c8010fed027e03e84191b51026e142833a812f1dc41d98abe80c7152c277405183fe3ffa00dcd5f0e35005e2448485130d003e2c485850575002e20381610d1d0026211863706060c143ea400781963412001c003001e29ec00580d9158e001c08f8adc800f006c565800918fa001c001800b01b22b1c05c800f14f6012456882ab15a60564129868f00e62b3400d8acb001e29ec00b81eb1592000c00580d9158e2b6c05c8e7115aa37342b085ff15c21a9c6788e7315b9005e00d8acb0012043414d80071862000c00580d9158e2b6c05c800f14f6012400b87290bf20b6c569815903b6339c2788dfb15c1009625a849e80372784004c00b00362b2c0f385ad0011006e001800b01b22b1c00d8ad7089a2b7c0ad8adb080e2b7425b800f14f60edc73a8007017201240128063073620dc47f878500a1018e41e891b0eb601460e7868e804b000c00580d9158e2b6c00d8ad715ba12dc2268e7515be001c05c800f14f601242788d0915b202640e881d51061006e0038c2d00162b6c0078a7b075a36dc59840098006029c4db8df8800f2b74001800f14f6002c0048acb03ce16b42fa80d9158e2b6c05c80a3000e26dc1db811f040a37345648ad518b206841598bb480131acc2fa8003001603645638adb0172003c53d801703d62b245688add076e047c25b82b51b9a11a40128ad5086639c42768acd193e093456b8405001201443e340178006002c06c8ac715b602e40078a7b15ba0edc08f805e80172b740078a7b00160edc56d400b80162b5c2268adf15ba003c53d8acf002e2b2c00180b904021a8456d8407096210c2005c01b0bea30b447b8acf002e2b2c123800f14f6000c0f68c31000e2b6c06d8405071e002c0eb829b19a62b4200dc00f14f62b3c00b8acb03da000c05c800700c6006c08a811710ce017a00dc00f14f62b3c00b8acb03da000c05c80a3000e26dc2d88add075e081402d805f159200b404f81a7176a2b5200bc00700c6005c4f08114802f000c05389b7021a005c56b84511bf1005e0868117159e000c05c80a7001e29ec00b85f51fd6273200bc10d022e2b3c00180b9014e003c53d8c2d15a21fbc6088ac903de3fac04d84f1072a104c2828ae080072b6c00b800315ae025c565801b001e29ec2268add15be0edc25882010d42057a05ac02d0766283a04fc00700c6045c08a82a715a1005e0018ad7089a005a001cadb071a006c04b8acb001e29ec0f680631306000c570809f159a01ec73f409f812e2b2c0cf8073080a003c53d83ad0036091c0f686110092336c202800f14f60eb400d80971596091c0f6809f03ae190c61885f519660014687409f8036025c56582470c22084204bc01b0c22003c53d8049012e090c134826104ce2b845668ad300e62b6c204809f15ae0eb40b58ac903421bb405a84f10ab215542ec852915be2b646c8832d02aa2b5205ac00f14f6006c308809704c22b3456d809f15ae0eb40b5810f1591027e04f8adb012e0984566826915c202d400d8611001e29ec7e4850b15aa35cc1018ad8813f025c1348ae100362b6c1308acd00e6090c308800f14f60e8c0b58ac902ae027c0d58ad6813f027c278810f93c239e204fc09f021d055e00d8097048609845668adb00e606ac56b8157035106ae11b89568353003c1c683c482d700ac0f7805b0bfa196413b4157801e29ec0f78ac90342364204bcadb0036003c53d822d15ae025c278850515c2092c04f810f03de2b2456882ad1821043e308800f14f603740128005005a00ac3848ad515921a1c27681a10cb2320c0e2409f801e29ec2fa8c2d13a5025e1168ad7003609b40078a7b00c636ec564802b03de03742fe865914ca07840d4801880372b3c04b801b1596142c0f3401b95b62b3c03181ab003610242018ae115b2097c7b2401b959e2cc45678157159a093456d810f001e29ec024809f00e6184c36081ab012e018c00d8ad900fa02dc12e8ad3089a2b745298ade8037) (ReplayFast.packedGroup 6 0x1d4c43d46418a3a1fea307c60f0cbe21f2307c6410c1e01a429b86250932128c11b88d48c830bdc74f463d85ea3492307c0690a6e2392195c4991e4900262ea81ad0c9e0bdc163863d0c1e19842ea8009022e110c6b68e7b0655002630785d505ee0bd4308863d0c820c5410b8009088a110c1c883eb1cda19442fe865f8a6e01a2328cba1173e2c045a18145169a04bc55283b711e500262ea82f705ea19040048d2501c233e423c40099c921e841f58193001119068078cde80130c540048b2d169a0524580460f8baa0bd417b86111ada183c32781ad118a190444d41ad981e06b2327cd6d021a1926070832a8c83231c43b888b117a0bfc0bf8d508c7b175417a8ef506e20de4222863d03ad093e129824f16f517962f28444847708ec4a4817b100518f67a283908c6f3ddc416462585ea17541c84623911e227c71888dc8c2314e4034460f9e42128c77f460d8b0e160c73145fd90fa224417e88a08bd3351423d45e581ee03e401145e39dbe2fea152c5a1054912062408c528bb30f4470945bd80e6402a2b1c4091ecd15662058e2e8aaf0f5c50944db880a333225dc22f1801127e06b89ce817702ec7f4449b850a333a238c0271ff50f7e2a383de887f01dc80a44378a6e10da21ec5bf19d90f862c983e08847151c7c944138a8e3e62200c53d15e50f7e17b8f968777125426443b98a6e3c0a148c29109b50e5e0438ec886df034469943518086300a195c0fb01fe011477a42b38656175a14fc2651a99025e04b8771075e0eac1d38ab8812f025c14f83b507622af214fcbb1076e2ada04bc0971765099e13381e4847705f40bf87e083e7170c11d41ab89060d9422b8d5680d323bc14f806911da0c2446c81ab114a16fc2cd81f30566356437e87050c4e1b1c1a882ff112603bc23b847d08fe124409c84bd1a8e230c1ef8d4086a306ac452806911da0acc14f8df0856701a4476829f0356229418488d908ca1efc08688811dd235420e5c4811e7e072a14fc1ab114a0c240bf88d884c309840d640698612236403488c3053e109c159429f853e0ace29088b4853f0acc03488c3053e233c1b7830911b2120c1a8436f86be0c2446c8483035622942ba843d0d521b0c720429f80d216a429081ad0a36123c13042038cbe0a7a034c1ab06120dbc0c988290a4222d43df85450356229418488d902fe0acc02a8a8b1bea01a401d820286fb35ec719436f8356229418488d902fe0acc2ca85a907f216f428a888111ce20a40e98fcb02562d2a159c5210612236445a846308aa1efc4678d6d054f049c0d6422d8b4a3eda0d5c1ab11c23a240d588e10a3a0c2446c88ef035623842a18597072e22d4230822d10a60bdc2eb849111860a9c17d8fcf02ee2fb479a42a78612236445a846106de153c37988ee845b07cc2d9822d116a0c2446c8491091e230c4678427054d08b6477822d1102168c1b7854f035623842a185971bce11e444981390de908b618488d9166606ac470851b11da163c1dd88c3056622d4230822d10a60df45b1422d8356238428d88ed056622d418488d9072e0eec461842708c207cc11681db1e6a233c6eb86c506be0e3434583b8856706ac15943bb8356238428d88ed03e6150c2cb84911bce0e46692847886df06ac47085430b2e0e44288856505020dbc0f08e59052237921bec17d18150dbe47781ab11c20e4428d88ed0612236428e88b508c20e5c2c78b590b2e1d8414281fb077613a41be836f1f410eee18488d911de0e5c0d588e10a3623b42c7851d116a11845ac828503f60e4424885430b2e0e2c67f83ff0656308400784ee872306ac4708511035623844738e891052220447783970b1e37547728893035623842cb85431bce124475e81fa835706ac20088b50a4223b418488d908ae233c33088c30a7a16441cb8b330d921bf462a88ee835706ac4768397166623bc0f9859b1a8e14f4461849108f211dc0778d24845b0c2446c817702fa373c15e87be83571d0c414851511ce13340d58397061223643df817d0a4222d402a83bb11863c6411688ce835714544738e9b072e148445a81ab065a230a0d5ce9b0356233c2098390835720a42c8839703560bdc429853f17be39f2209c5450a4222d4414839706c603c421f84910d5a3c143688e7d10a50eee21383ba8823151c142823f1f2d0eee2bb83610775100618488d908c2118c1c888ec87d312142f341f3893223bc2cd81f2846f05fc62d422d86c603c430d41f386122364477822d11ce08dc47685950a42146c470882907d20bec20087bf03e60afc452818105fe224c147841110a6354c2388e06882339f45e38c6c83e70c2446c88b508c6015417d84cd11de2204774830503a6229444981f305e6214c7658fcf08fe05dc25d86c50db63f4434644018e860fe474343e991de08b4473823711da20a429086f70e421c9432f86c707d21efc1fc888103a60a721f4c8b50612236423186aa846f08dc45a851d11c20f34414858f11ce0c2446c88ef07d2115c467866111863c346e343e99812301c2a786fd0d9a39f475e8852879b20a42d988e711de229462a8e3d0dfa0bec77482ff0d9a16c44498e7d051e214c17a82e91b8204341668d4a846f239c18488d908c2301c38286c7046e230c1e688cf0902315c1f48e3311490fa62a288e70612236447783a30b66)) (q (ReplayFast.packedGroup 6 0x1bf43138181090a1aac25e8c75064a101c0668161049217cc304860b0a8202046d1861d0372054c06f813a91c312342eb44199f7610640ebc48f03ad104617b841091b316642c548cf806e1122461c26d007d22d615d88a58622340201fc239007e08f244bc07f184502be05780689127044407d488188be116c3d9486b8946375a0e4c5990391219e2df8bc290cb16fc2e0899890c33bc4645832290bf122c47d485386b635da271c53709c520f60fc849a8de30c145e086550de212647f281391f750e462518390906f23f422f87c8905308f40d3803e901f151c78d480385121592400c85f0a7625aa3ffc48515c91fee00490088fef1b2c3708f5c8feb121445747ef891612144a947ed814e2f523f5c0d3012507c60db8e7d04e61b5432381f08fcb124480c47e1836a3d623ecc54d1e0906ae2438365035615b42b78b371c951f5e29f853710c1072e22b81ca8fab0bdc1a147c792ba3db44b647c583aa198407f41678666059a1a3c34706cd1b162a286c48f7f12341c547a983d226823cccb25150607ac58d4793986217d46594785880a0e3a3c0cda500d11dd62a68240835714f40d547718a7a1334787476d85fa0c923b0cb6916be13cc5b7475f83de2a723aecf890a451d4e2cb8d831db51d266b8852a8e771cec3c946219a5217b424a86208e7b14a45cd473b95da05240a18ae28e53173c1a1472580de01d45744099896a026238ec2f505d11c6e20183d90856319c0414711881210c20e3c039038d1c3e66484c88df30fc4699403f807e071a0c5c18b01b51bd62df85c31265106e20d83d28ddf01ec74042e380e230ea04cc4030196026464a416d82da0b8c81046ed875a34c2362c59919dd1b0e17982e88d7b20b4359c1b710ad1aa62df832c8d2b263c22c89968d1705c40b2833d18451a1e039824518891a165db84851ab919fe1fd8e5507e919ce339897b0a8221aa339c53f0a7a21922bbc4cd0aed118e33984631ea62322339c7b30f7211543db466f81fe2c52231c46308b222b2331c5911ab50486231812085430304150465d8d8a1bfc5df464989a21a3231ec5d50982132424c817718b5188e2af85648ad30c946318c5486af0d5c46945679d0a01a228fc539070912ae13f8564872b2fac821437d8baa1322150c3d9080618ea11bc7c101e22342004c5d50ea6002200bcfa3112d002615082f705ea00242ea863d08f2126400b823711e23b0446e88a9112e234c242817f0b863d2211bc2f700120a8400b88f10c9e22a42c782f511ba225c442848502fe170c17e8c4c802f175431e847905420bdc1be8017114e236c3278883093208da0f9c6491ad9005e2ea847905420bdc45382f705ea002415084991d8216fc00b85d311b60e544a281f3125d0e5617a80090542126446d8ec10b7e005c364871f1d1a1b0c2e98395095623d408687d689573b042df801705fe07ce7a3854f002e3b040bf877503e50df62ea863d08f21264004858f05ee16fc28f837d00361b2438f8e350a9e12b42558dd10ba63bba1bec5670a3e175431e847b05ee0df42308443069e11e4255847b113219841e9437d8ace00241be45678a3e0bdc44f451f8baa18f423c849905ee0bd428f8ec30c45147e2ea863d08f2126417a80090a3e0bfc242870a8a3f163c2df848502fe1c2c62e830308ca21c408687ae86fb12147a742a185ea0a846928f208543175417a837d035a002417b82a1125a222c44b888d111e16fc1f3852111110a862ea81ad1e1a170c28f85210ace3fd432e86710542231c45c83e711b90a8617f8f8702f605fc3dc83f9054221ea2b3c5c311a6232417f817f1f0e3134338866f0ace15a43328bc10dee0cac7d4451f9136227c44e85930e261b441f388990a3e1464450822311450f9e7fa86c30b260d7c2138455050612f40a483e68c4b05fc7c343cd978236ba1bec2f705ea002428a85d50ea6148469385d90b520e840d684530932349423d83c706fa22a44518c1900d10df674d83c700d20f3460c88b911a60df446e43cd9166235c466837d88aa05fc2428f62803712244a140098012148400485170012006c2ea8625095a12ac24c8dd105ee0df429b83cc86fb147424c85d306fa153c777437d9eee239200dc0090a3a3a82004c01b021a0bd4692837d0012189425182f70cc6146c166437d85ee18942518193001219fc1be866b0ce6197c342437d832603fc1be80690a6e1eec342c0ff1bd61d221bec19306fa1a1c078817b162919fe33f868508aa1174343c7ff0a6e200a342c68508b2258429b89628d0b1fac29b87ec8cff19ac339846312b214dc4ad4673930214dc4c2466b8fea14dc3fc4663832603fc584876f168919460348895114e23c446d88e90b4215440bf86528c1f23540bf88a0832b3aac7bd819485a70b4c6ac437d9da6252200dc00905ea0bdc30786510036221c2ea87530a36147444b888f1d2a3be444a401b8ca2183c17a82f70baa0c54004801b11520c143a9851b0a3a0b1c49b8ba08037194417e837d0c221754331860f0a3600243a9851d0c7a236c74a801a8cc7237418588c686fb183c28d865105fa00241be88f11d8e234a1bec6510c1e12bc28d80090baa147431e8e9508f212641be8e8c8ca3183c17a82f700121944257887302fe21c44428f870ce61bfc28d851d11061fec6ac46518baa) (ReplayFast.packedGroup 6 0x1b7c45041fd8b82251a0b5cf851f7504ee034813b02d607f41bb84370fa21f3422d851d0f9110de0fe816b02760ddc3e684370fa50dde0b581fd06ee3bec3e5853909160e143e9437782d607f43e886df0b361f4a13ac35b0cc507f60b5813b08ce117c13a87cf106e07f429b851d122107f625189171e3e07f4489427582761194233816b0fba3bec13a8493166a241442f851f11f509d677d85c111fe251448483770a7209d4572859d12351f7609d846508ce05ac3ee8d7706b620344809005120920366bb835b0b1e19844c089230b6e369437e8ed712151f762e0891911fe1f7429b847f0cc62b941ad859d04ea246a0fecc550dfa1b8c0fe83c71a3d1fce6d2859b11091f7648c88ff0a6e253c2218f6f12351e9e2cf8c288dbf3694335c35b1de90c8e249899882d7167c2e0813b064619ac36f85b70dfa05ac3db853711021cd628e87ba8dbf167c2c785b70dfa1b3476b87b51aee3bec3d3466b864604ec39a86df101a17043f9848515ce147433547358b821f7423f849715ce14e43da432382760c8c39a845f0b3e16dc383867502f626de6e988d28e6b117c44e4323864604ec23384931332167c2db86fd0d9a163c6bb835b1bbe22c4330898c864704ec232845f119204ec23285c106461cd423f849715ce14e445e432388ca1704191847f092e3b1457349958f6e203622b87b88fbb167c2db86fd0d9a1ee423087b308860ddc3d3c35b1bbe1eea39ac46508ce2cd4457432388ca167c2db86fd0d9a110c1ad8ddf11a90b4e4298da4827701a409d87ad064604ec16987dd0e6a16ec38386751d72210239ac5bb0dfa1704406853b16221e9c4db873483ef07dc63647dd8b761bf436688171fe638dc43e41f7823207da169c13b0b660b2c16980ff137621e239acff5105d0b4e16983e98a8e1cd2169c2d302760c8c2dd87050bde17042d982cb03260fa4588853902f6147440b887b10ee21d46b280ed02410fa63ee8b5685a7166409d832307d2124c6a9887102f60b4c44243e982760fa4418c53710f90fa62dd86ff0b82163c1f447a7937e20c2191c13b10e505ae7fa87b6827705ac2cf85b50e0e19d44ca87a70276271c4dc87ab04e60c8c3e149b98b3e16d44e387070cea05ec4dc49c78f4a05ec77b882c82771e9c09d859f0b6a1bf42e085b30596206c3d88845113214ec02a89c71fea22724e3c7a11bc62ab23d3c7a70275271624a8d528f4f00243df473580120b6a09dc59f0b6a1c1c33a86fd02761cd43d38f2d137331b477b88568f4f17042c7880b128e208a39ac5c1113e211429d89be8277064c2d982cb138a04ec0e285b30596206c0c9889f0f6222640be8e188277064c2a1859f0b6a1c0c36e85b30596144409d80ff165e2d5c10287a709a2074c3468b8b0a9e367c2b2413b8326150c2cf85b50e0e19d42d982cb137204ec796800906522d1c13681e904723f845a4413b842e167c2da87070cea1c1436387a710461cdc3d2873502aa04ec19449b98b3e16d400487050d8e1b1444f87b11132226c0be8928932b14740b5498f9b3e3f642b2495b83da256a306c547014e0a1c306823882d7167c2e085b30596163c2da86fd1372263c4e380ff1bd62774465898d0f7626540b588910922354a4e3c59f0b6a1c1c33a86fd0b1e1664412898d0f76125c0b5817b112231b46a9884e931f26e42cf85b50dfa17042d982cb0a6e271c7fa898e938f167c2da86fd0d9a377c1ad8d77032627167968b56937f121458849b98b660b2c4dc80ff0f6222744ddc0f1165d26e62cf85b50dfa1b344dc80090a8e0b6c0c987b1113e05f45ab49b9914238dc212c81b036e211209dc24902f638cc242813b02c210924b0cd7706b6377c4b0866101c526de23f89999aee2cd407149979e1a2b9a4cac59f0b6a1bf40578ff491df23bc46e498f8f6e05ec77b88d2931b3b5c45f461f8c3e0bc21f4c3e910f5251e29d8a428fbf3c2c3ef8946894f123425348038a8a200a0d5c45703551c46066871082af15ac0ab4025880e00924a1c0cb1285176624885d88e4b01c439249898b82353a100c5910401261e0248c348b8b100c51242618b520982131c0c704c50f861af83e088470bdc21141a18b8206820abc5c502ad0036123800c930b0324613400782b6001a012c15b00491936122864c85db0bb46024943880a33a2200c487080124d678e8c7a8fbb12144a147db8fba117c22d87da8fbb1f7423389348833075c1e980b3020a10623fec45b08ce1ff24c1ce9b1621216624288588b5b3fd44884275873616b413a84469303124c4a7496d9046115c41047cf8f9e115c23287cc92c721ec22b887892c3122c485495d81c204da4adc2471c492566181881692af115c465490f827a11ea30ec2f70a8e187424d47cf8f9e117c4874953931a115c4ca494f8b5a0e6c13a84449293007c7b94945890a122c48444a7830e129a4a1c17b0f9d24ce0218022925f14ec4cc49078912122c483492d8946362a400c0d104791f5e0eb8d6c8be71f5c4004425897a10a421285f2924f166c2ee48fd8c3a08e2262cdc1098923e62448485119121ae68f8eb110d523de0fe84991fcd13160f0825b0471129e25384c491eb0b345ff48ef911e0bfc44f48ed82fe24a2473cf4501dd1876314823c8c130a4c74741b997ee262209dc4650b6a1c1c33a87050d8e))))) (q (q (q (ReplayFast.packedGroup 6 0x13146a587f3010a3f047e747cf8b623604179830d17e20af46c187cf041d202615e8b408f0f21ac1934637851e3792295c2f704820dbc1a14391851a0b62193c3910c6e150c00b85970b660c9c17b851d11c23a52193c637064e22ec1f185111e76212c2a08786872318dc19383e3117601a429c8808864f0c9c1c8845b1d310e46193887700d214e431b890710110c9e1c885110c6e2e640f1801703f601a4193828507be14e4694852b103d0e4631b8391106a0f8c40448358b66147474a43918a86005c2cb848d1bce0e42193c0690a22116c28e881d1166074c45c8c55064e0a9209bc3c3026e257482146378a3a18da418c0d7048118de31b81db002d18de31b87fd0c6e3c34406c1fb10132ccc58847fd83f614443fe859d1e1a1e1a403cf4300d11e1e5998ae485330a6440f46378a3a18dc00b85430b2e124c68684c88c6f005c6bf80170b660b243c385430aca362c2a7822909322a8431b47c98a9609023c3c78700d6378c06a87c9068520167518ae48ffb22cc23088d68ff7175412043e589160f9200dc17f003510d62c384348d2b115c34a47d1812637ec3e847f797fa3e523f8c7fd12be117c3f847f39aaa162a3f1cf5f07711f763fb8e368957151c25547d3836e1d223b8c3650ee11f463f585648f9f12a419f47c7816605023b6c76d0f8d037601580dc8f4f034c7ca46938d261e9a3e6c07d014619fa27bc56d0e910e2626684f685fb0bf441a83888f4f25f42a0886c8bbb24e44b8843d12050dce2a283731fa510d6251845286b316141ac42838e260a0c6a486d108690bf6498894d05fa247a101c5a30bba080c390476d8eda262c1af836312f51db61b0836312e91d9e0be817b12951d7e402817f0fc51d6600b83da8e931644589432386462a2234ac45f100d183e34a880889b313646e243a987522dda28fc60f0a3d1d1612d8df88c131d1430483a907662eba3a2cbad15620eb45d5473d94fe07a454046c188861744277465d8a86135c2774641891635ba304cab3074a2ad21fec3fd0c1116b62d68a968c5f124c5f1460f8c1e2a6c1da8b908c1f0edc1d88a988c132e9c5d48aac8b5b2e141d68b888a5714ac5518a9503da2d9a295cb7f0ebe2d82292cb7903d60ecc5ba4057848e015a28fca9d17260ecc5ca432386462d5205ec0bd0c5d136626c81ed0a3d13665cb873d1739015e06281ed04f631fc02b44a9814e02c40c84227844e3d02250ca9115260e9454744378e9238da214c0c303050ff61fe8aab07562a9a1fec3af17490c962a68e4c86470ecc5a742338b2208ca180cd550c11080636686e31bbe3d3429541519b1a13647be401b88c21974494401780d2006c0a8801704020c2c4834263880e098a100c01b0616005c192830082a30544191801a82a305442e3801b0b82005c100892118aa1bf436689610b59080600d830b002e006c0a889071aee0d6c3f94151802e20c418040f787fa35946b080f701f2355200dc01b002e121443d401b802e21ec2548437002e16cc32084a9086e080400b85bb0e0a1c1c363867510e61d143a3887902fe38cc28e801b1be20ca42038875085209240b086130d821264250849108ee18940a88870886f12a400b8963086d12a61008efb0402005c21b84a91232198c25ec35b1c7112a623083010a6e19844804437802e17044188b108403005c4a28017040210dc43d84611d3110de00b85c116220c9629c88768403005c4a2801704020c061c28884840314dc29c890a802f005c03441858b6e1bf437f86cd040104ee24c8b1e8037115c7d34017802e10dc00d8185061604ec29d884d10ae05fc80d4185886e005c2cb859f003616dc37d8bc1001206a40c288dd1d763bc20c2c4370036005c25481850b8e167c2db87070cea1c1436386fd0c4e115c6a1817f1c660c941948dd3097a05841808767019a101c30986c1094112a62cb800903523bec4648efb0b3e16dc383867502fe26da1bbcdf5152d06162cb8009035204ee77d8376802f10dc00b830b0b3e170409d88f9015e2b9209dc59f0b6e1bf42c78e3906b6369442781fd11a9005e21b85450b3e006c2db87070cea1bec5e0813b030a0eec0bb8861002e0c920c2c13b086e006c2cf85c1030a23e4572853711220bf43078d50830b167c2db87070cea38e41ad8da51122183c3b6413b886e0c2c21b801b0b3e16dc3838675030a14dc09d4185830a0dde47c87a6830b166424b8d528277183c6e988e481c719840718d76803710dc09d81851df6147418585b3126e006c2e088450a762c420c2c43706160dda09dc437061604ec21b859f1df6006c2e085b715ca1bf437d8665178222a40c284a90eb2221a254c5251ffe221a0c2c4910952061471a44a98aa23aca0c2c49902a211da09dc009086e151409d85b906ee0eec0798185093212a465585650a9e3ddc454437786ee006c2e0859f1d3a2b923d1c4d10aa21a3221bc309086d16e62a387a2886f17047868ae70a7222f42e084371e1a2b9c29c84610b72147445545b98b82167c2db86fd1e1a2b9c29b858f131910de2dc85c11e1a10da2dcc59f0f9a16e438386750b821f3c4b98d470a7222f40bf8dd3118d1f3e3e585b90dfa163c4c685c10a6e265a3e6c93b0b82167c6a3853911351f2e2a587fa8f931754224451f95522abc2948a9e886f07ec57343778b3e) (q (ReplayFast.packedGroup 6 0x171c47b85da9003081c11e47fd8b7e3b722d2c5a50b42249226ac3a309de025c26a8e648fe3123426047db805233f23ecc0131fdd1af635e88e48faf219471e8b110fa724bc43647cf836a06723b8c771013508b6182822c83cf0c140f347bf851e1c723d0c59111611e1e0df89348ee30b2416381891f9d1cbe39788988c1f18343074749852a0bc23a2c58b034e03ac57f46959f9e0bdc34a45099b3e14243a24741848e07a4721472d81c230fc1a8471b884a228211dc4950a8a08ec2b246f388060f5c38c422984521592378c5470d0620c403546ed9f8a01aa007cd65001d1b7e0328e4f119d1b066e08f8f05d11ace2a584d7037a13ba34ac80111f91a4e6fa83f68cd712443ec465d9fb60f12320c4d1131103de07b8084850716441b182828c733d6c3d5457586c622ea2b9c591090e1dc2272c5bf0e910a0e14185730aea2cdc272463596e22dcc1d684a08c5f198c034462389121eda1a3d027068d18766e78189066918467ac8068877307e41dc460d8d2a3cda19ecc2506791716164809a8b0b265422f8465119115b60108ed08ad7070c0ce452b8a7e1f4a169c4891119084e00b82d300d214dc2e0821311ba3a8c3ff42d38a560b4c034452b8426234c0348ea3091214dc614423b8a9e0802109cc5500d214ac17b82130a9a08ec381456985ee153411d45678cee3252295c52b0426159c78c856b18aa1bf42df859111f21b222b3cc550dfa1bec2df85910ace15a42b58ff50d922164378848510d115ae26f80ae8ad3315437e86650b7e164429f8a4300d2014443d456798aa1bf42df85910ace217442d85371485159e62a86fd0b7e164429f8a43111d14ae109852b0a9e129a295c213092a151462a86fd040201a2253c4a7160e12542a288030aca19fc1e78bf889ef145c6e784e38952141c2af8ebc879b35f41e686ca8427084c43b859f083206d42db84d38dfa1b34262ce3700d1108e0e988de883310640428ee7072a04ea20cc213118e10642cd86df00d1106610988c707c6159a109c48b042614f43358184842714f41f18385042606162c781850ada15ac3a04413851e23621f3cf4f0d7a372a1cac611117d0e0e6948d33078905ae247816a863307b418c437d890e0f9a1a1c0cb19ed0cde1a485c4866b0a1430e4319880a1bb216dc2bd061a026a159cfd1062d084e1b288d2833b084c04288e5118e067417b82db11ba0c643e184650b761c0c1598068864f3af42a784e286332ccc086853d0916201216dc21305b60672169cea305a50b6e04288e500d2231c24d81f90a8e0bdc16d88d31d7a0d942a783b884270674109806918aa1c0c17b82b38a8e08ee1428ea509c5084e04288bf0c223eba0e0c15709ee2b920cec0850426067441686b302ae231c42b86930b1e122c5ef8d7d1ed60704475419d842608ec0ce8c550dfa1b34159881f0cd631ca159cc550dfa16fc320419d909214f40ce423b8476084e04288e5010a213c2cd85bf04263b9c572423b82e20f8c1c242159e560e3a109c541117d06761c2848b1091062e31a871682e314fc29e884880c301840c5413b870a2392042c511001d00be060871a801f0c9c007876b033a3bd2007c00f02e20c9c2d9810d0565003e5cc80850012152c2628171064e16c401785b304260b340078d4b05f614743ed87f11c7a04ec2b44171805e084c0b8819317320214004854b098a16cc16680ff064e16c40078d4b05f6073c5978b570de608142a8823a82e3165c04280090a962382007c0090a96104c0078063042a0cd2007c009098a003c0b88f91063208e219ac5971bc908563068d32810b085410985b3010a0ace28e876e842b150c2cb802f11c2128c68f80ef05f102164b9880c805f14740428285005d06760888214805f00bc0ce87fc842b0dfc1b8830083771f5c6b68ef5069e1062042c2b3005e0c9c109819d0e5a021410a85d10baa06ec19a8342810b134c04286c0866b150c28881bb042a1754155833e833b084c193819d056716cc01787871d2900be288802f050a00bc2a183370b2e0df41c1847f0566343419a438383f6260a19ac213005e0c9c19b83350c720cf219ac543066a40221bec2f320110cde0178285064e00bc19b837d042603fc1c187eb0a862e6414084ef03c2003c1998d2515d50df61c18327005e349415e80ff06721fac5754337866e00bc1098beb072a0e0c144837d02ca06421bec3270fd62bac0898140866f0df401783370f7d0df61be87be870700bc1938d811d5e067e1c1865c805f1444017408586fe0dc42d784d305262362017c02f064e067c04285850846152c17b8239013614ac32e8f9088470af42a582f7048206ec21180131f2a023a2c2c2f710120672042c54b0b2e18bc2a582f7048202142c280631f2a34ca0cfc327005e067c10986230a8606ec1a186398baa0852311c327005e0674109c10d064d067e2a1819f064e0af41098e9b03f63c345884215888a4004449421385e60c3419f81bb8952141c311419f864e0af4017819d8f42400c44940bf861a3e42017c787064e067c017854b05ee08e40868b99084612a410a402f864e1e1c0cf810d1732084c2a1831f0fa203fc26f8af70456000c5908b29165600bc0ce8245017e09e432b86390375067e2d882f30f9e152c12080859b0208242a5819f05e630dc186828f0b2e) (ReplayFast.packedGroup 6 0xa545c480a5014612dc017811702362c9c2268c1f170a0a4c0268345042900be03780bd0efe1df4030872a804b05640008af900de001c14a80b90092009c5c582b50bea1a3c1278145167e0b9c6924001852a2e2405c80cf01a6034454b8b7d16920c840ac8b8b004a000404c4025896e047c31882b4800f2e24003802515f200bc5c1809d144210242028403171e2e145c3844b07d637ba04ec02515f22e2c04e8a9701a22d2408f8b89096e33f40178b83013a2a5c00380a3144200a40158b2716be113c3964099809226143f9402f9716027454b802515f203445a4811f000e113401740259716001c5c48025170602647298836813302d405180a9000e029c0508b491b562df404e8a97052a23cc10b821f04362d7c6a68b7a804b02d405180a9000e029c0508b491b562df404e8a97052a026401288f281bb100c5c34099816a028c0548007014e02845a48dab013a2a5c5c58b891442047459380e1089e113461f835101322e1205ac00717120f541ec83dd170e3f6c5c140a1813a2a5c0138b8b000e0a545c484b7056a17fc3538145167e02841ec805a81430a545c480b90856100c17e409d9716001c14a8b890172033c06a8af9169212dc04e8b8307ba20d45c384030ace399a04ec09d170a02a4510834d077e13f204ec0cf15f203545a48007171202741ec82fc813b2e2406a8b491716001c4a1869f008f1a440678af901aa011c5a4409996fa2d7c05a8c711c89016e23a8b86808f156417e402f819e2a5c5c28295017200b402c85f5171230b426d400797122e3400384b11715009610b821f04362d7c5bd80471cdd001e5c48b8d080e0a5402d8b85000e2be404c8b4901aa036454b8b7d004e00945c383d9041a00bc1378dfe804b035454b802701b22df40128b89080e0a5405c809d085637fc34f8aa10c061c0410b821b106102765c480a907aa0f747108b82813301bc0268b89052a0d0c0128b89080e0a5404c8a9701ae2df4124824517022dec05086a10d3e3104301809d1f862e1a04ecb89013a39145af81a31fee0b94406409d87aa0f7420d834f170502660ad8b89080e020c35d849c8107009c14a85f910d500965c7808316fa03645a4804d052a2e2404c87170d421a7404e86b90aa6009204ec2951882274204ccb4900de2e2414a8342810701bc0268b89080e0a5405c80a5144209b4125871106861a8434f869d169217e4301800b05c6035405a8b81167e2a5c106802701762e1c0738083022e0f7408a8b830572069c57f400780b62e140268b8d052a2e2406980d116fa2d240038b8700ea02645c7824b068502665c3834b01a22d240698b7d019e2a5c0268b89171a0a542a78099013a2e0a04cc407005a1bcc1eb8dff0d421a7c04c81ef0cfa1a4412283690fba155a04ecb87069603445a4815b01a62df40268b89080e0a5405c809d16f63944343409d80822e1c06980cf1712027405a822f1cdd02d654b8aa101ba2d7a04ec34b1712101c14a8e28800f034c5be8b89080e0a5405c80070bea17fc61686a7013a10ac388834507aa106c5c740079712101c14a80b9000e10c204ec2951712101c1c7400781a22d240268b89080e0a54350869d1882027473b8006813b034c5be80cf152e2e24054824b048a2e3c5bd809d07a63a0c010834504623fdc38484f103b902760698b7d048a2dec1258b8f019e2a5c05a8b8880b72e245c6840700b61e0c5c38353013a2be406780d3152e2df4125824501422e3c5bd86a1083617e405ac08907d60a7c5c18aa1016902765c68b89080e027430386a7014102765c6805b0f062e1c1a980a3013a2a5c06b80d516fa2d241258245171e2dec20d83d51c8a05242488b5f164e3ff40d18932813b1e0c5c38b89080e21a45be80d9013921a61a98295049602845c786a1083617e41ea847104de1c0204ec09d1712101c43485f50d721272434cb49004e0a5443547839712101c14a88690d421a7c2fc86910f062df406980d901ae2be45a48a97004e21ae15a8b8a8f072e241258b8f1cce1e0a434c295171202e421583d915f2034c4f68b7c80b72e245c6840700b62be406780d101422a5c5a48b89052a02e442f8861823e2e2a42fc0490d421a742fc800700020162050c295171202e4218405b80de2e245c68407052a02e405480a7014602845a480d517a22a5c5be8049004e08345c3835310c20b8c0058b3f1702217c695805a90bf039c54b802716fa0a545c480b901462a8443480bb0bee17fc30186a710be020a434c0e71442045c7cd85b117160d4408e8b2690c30a545c480b90d3a10ac42fc71107ba2e3c3c1c1091705083654b802700922df40378b89080e0a5405c80a707b200bc2158dff042e086c34e8aa116f60b8c005820d167e0b945c040a1971a056c0378b89080e02e40508177052a012454b83c1098e1e0a14acb89015228841d18b8b07620eac5c18b85069a217414a84fc90bb2e2418ecb8b075620da17ec835170d0a565c48b8b07622e0c1db8a9700760eac5c2834d01460a4c14a80d5169212dc06b84c7063a0d0417e8b80863b029405380a3052a0a4c18e485b876a0ebc5c1885982122e1241bc44d170920d60a28475167d20c614f8b7a901b051459f40838106086c6d88b7a90130524593480596922a5c08c8c1f164d1fce34e8e72837f06fc3f945db88fe))) (q (q (ReplayFast.packedGroup 6 0x310433e86b51f8e0d9c1b5846d170a0d1410984171a4a114414988b4805f2e2404e80cb01422d22012c005164e00bc0028b27004a029404e80a2815700044e44065971600145938007000204a4032803b1706111c3f340a5800a2c9c0a380a1167d028e23a8b8c814311d43f88bd8813b2e2c0028b27152e00a4003823517110266648805880d700144044047800a2c9c0b4816f169200de0a18b3e8063407464486f2800b001401880371aee03840028b83171603f454b83b5008d00de0028b83171600c425780070bf61adc6bb80fd152e0ed42358005006200dc5c28d77089a038459d80f30831011e003804680c300b415a4037806200dc0028d76806f018401b8af880c32e245c5800517060e9c01884af080a018406089fd0855001600280310946019e3a884c6800b01140008005152e0efc0928064800b2e240028af9004e2e2c01884af000e33f420384a3171900165c58007000230540e883eb07aa2e245c3840300ce2a5c06383b700d61a8434f85f90d223fc402c805f16be0014610822f0796042426c4067808a00041df806680d72e2400081d1171600c425780c7076e013e1ea83eb01ba10aa01bc0e1208d00c60188b89171601ac5c18045006e12dc04e403780d62e0c018804f006d020e1de8b84809f01140cb4037800231a45c48b490196020c5c6806b17062e2c02783a3000e2a5c04c8af9017617fc3538835170e100c01b40998196001c0008077182a07441ea83eb170e01d4201842b0d421a7c2fc8691056a3fc40028b5f079630841178dc516fa33ac04c8b80810701ac5c180450062020c04ec1971691020e5c48b8b0962013c1d1800118d22a5c38b815b0196001c35086a310be17e431980bb00be3fc42148af904e22d7c6108b7c80d72e2c5c48007000201ac5c684b1080e31a454b901d0bfe1a9c030871880d70d6c027800118d217c2030c00107aa0f740e88af880b7084c45b404f80622c2474a8b8a808f02ec8238af8808710141d789430d4231042fc838f000a0ad2018c03117162e24000804307620edc5c18a970882049436f404397162e240218b85006210cc003844d171a12c43f4846902461ad46478b4880872e2c5c48001008e2e2c5c483ab006210cc00387e908d2049435b8e11152d00c60218b850cc20e8c5c58b890866001c00081d115f200c45c183c3152e384435b8469008f12dc2588b49171a05a409181908063136c01883dd068d010e1de8ef4800f001c5c4400b9a520c942f640078016045c341800b008e2d240038b27007a2a5c0218117000205940cb8d770321001e0038a968087002c0238b49000228840218007164d010e08b81d518960fc41f981651c99002e57c80471692059408b800b183e2c9c7cd802480172be40058b270222011c5a48165022e00040c785a71a320092005c00b170601140238be71691002e08b800100160e8c1d9806b152d002e57c83dd06b6011c5a4811700b6010c00580ab02ce0184689400b808e2d2402783dd0182002c10b90311a2d002e08b80471692059c5c0804f152e01241ee80c11a2210b434e8083030e03040378bf9013a2e3c12b800b094a2e3204ecfab0fe1020e0238b49022e05946544061970201e403d807d1dfa2cfc5bd83f705a21dda021c05b152e2df457c804307ba181435087011c8a158c10b821b16be20c45c74043952e045c2fc84711542001c593804301f60384593405b95f2045c000806b07822e2c7298b84809f10242038b8f1f562e32023c861152e00045c5811b18d22c9a01bc3d9085500be0a48b48804b051c59f4007823a2e2a000c0011712009459f84790ba21754248802f15f205140a38b49164e035406c8b7d000e010c0228aa116be09045c1821f07ba204a003c007004a2cfc0178af9028e2c9c07280011f76040a017c001000e00947dd8b3f01a22d240a18b2701ca411a012cb8900022e342038007014a03ac0b6814117020b9c147816116f6009457c80cf01a6034454b8b7d169216f425a83210c6610a408b8804804b001c0b68b8101d602940a082e716f600045c681611712101c05c802516fa036406b8b49152e01240418bf2804b001c07580a502820b9c5bd807302da2e041278001171a05845c480b904da086c0178a9701aa2d2425a8025064205240c18b27022e00dc66c402f971200045c68407000e16242c38295017228840278049004e32fc150863b15422e1c1ee8745170500960008b8d17120a540c54001971200945c18001005e2a5c80e85f5185a136c41b402f906e00945c180cf15f22e241ee84db008e1a02000c117004a2e0c0038b89089a2e1420280e919f22e2c1588e531702000457c402597120094204840510b22e3a012cb8b004a001c02d8a97005e047c08e8b4905623344593405b81aa2d240678af9000e161c15880e9089a3dcc0928808805f0094003829517122a5c0178b49096e0ac4074844d1a3a2e140228e110d6e11a42198102805f001c15880e919f2062418d4025800e0a5405480a701462e040008af9004a2d2406a8dab152e2df41248b8b005e057459f844d170a018405d85f5185a3f0c02d4061822e04747cd8b27051e346a017ca97004e01bc00382950172323455081a51b2100965c08177004a2a5c06b803b06822e2c0128a9701ae2df4190824902b2000457c806f000e) (ReplayFast.packedGroup 6 0x864170814b03da2054293870a80bb02745208a451462287c4ed89f5134a102c0f583ad02320174658409d813a287451389a104320eb4408409d83d2066c12381d90c7e195c13d827713e6268c51b8a3902f217aa04cca15133e282450883191409022e2e782dd1cd502262eb858305d101f62a283fb0f4e19fa03dc5cf0b060bba03bc54500f6173c03b80ef00d63bac107844f035d01ee36284910a8a01dc035807d0bae03bc1e78f6107a20f1c790807a81070e1c28b87f7099101ee2c18f2700260074081820b00f62bf41758d9505f6151424c8089100615946ba8dab010638f408682ab0c1e073a044c5831e4e004c2a78cbd0a2e0e1c7b48df711f2160c7938013003a040c17582fb01060c5c4b387d707ce2c3429f886e810733744eb89eb028627ba03ec47501dd01de2a2849100ee175c16f847a80ef1514723806b0922151433f83f5014e02a406980870a8a15942cc820f00423a9c1c3406b8a8a004624882f50fca004448785d700fe01ac120823901121bbc2b2406b8022151424882f50bae0e2c3f2806b045e391a035c07f0b060bd42dc8545047a1c740448ceb0ac9019615b808a80231f9417a8545092211d41e780110bae0bd42c1807f15fa381c1778d9501120192008c7e507a20f3c23a807d05ea151400e8011052e0bb457e82ef1b2a32ac044824109220e2c653406585ea151411e82411ed2082457f406182720bec704405980b21844004863880b307cc311404d80d21eec24887c30aa20e8c2a2804d0db21bf43d18c550f5a1f042d885951ec200243d586390fba10dc0ff83c70f5e0fec1fa828f0082013e0d68ce2809b1b341008de1092e1eda023c0690a1e1e9201bc927006214b417d87af03f21efa01ac51b0f7500c617f8316805f14ec0ff828d03cd002e00487c8800f16742d2400591d208140878b2e8003001c54b8001170600141da8b8a800b00045c18025170e00141eb8b88800b00140008b2717062e2c21d8007004a2e1c0058b8d081a0d2454b8029016900065c48025170e00040848b8f081e001c54b8b8b076e002c5c684b10061002e2268000800f00040558001078200145938b83004a2e1c5c483d7171610ec1d880070d262542003c005088d00065c2802f169200945c38005164e001c5c4800117b22a5c2d68029018e0262000cb89005e2d240b28b85004a2e1c0008a21095e00d4094800b15f203041ec8bcf07460192005cd2900160fc43104035971200945c38b8508162a5c2d68031805e2d240128b87000a2c9c0038029018e00c402c8b830bfe1a9c21583d507b20dbc57c403388423e32017c00100d62be401a8b83005e0f54699402f80d62be4019802f00920dda017c02f1712032c0128b87081a056c03a8005164e00dc622860b0c96050c59f8047006a2e0c1a6800100d62be401a8b830082023410b807701ce34940118935059e0b940cc8c6f16f500de0358af9006a2e0c01b804702122e3c125825116fa395c5bd404797122e1402383ab1715011e0128b87069631043c28b88806f00bc5c484b5019600945c386a117b500d6019806b15f200bc5c484b5004a2e1c003803106ed00ce0178b89096a032c0128b87081a001459383a3006a2e0c019834907ae10ac350867d1f7a2e2a01ac083074601ac57c802f171212d40658025170e00041a5803717061e146208034806f00945c3834b005e2e2425a80cb081a0f5c21586a118821e1201ac6a1009d00be0128b87005e100c5c4402f80c22e3c5c5803510b62a5c052802e806b01845c7809d170205645c58b8d004a2e1c03a8005164e000401a8a970052030c050824f008e1bba01ac061171e02745c08b8d000a2c9c00080a3009a00d412786ef02de00da026cb8d009a20da01acb8d00c22e3c210809d170205640128b8700ea0014593800118a219640358af900ee00d40a1808d167e085c0b780b704be2df41908278814301240504061805e2e3442e80608143305c15a406180c22e0c04e8b8104ae2e2c5c6844d170a01345c48025170e01d400080cb096e3fe4353804f809e34ca030c09d1702095c0ac8b8b004a2e1c03a8005164e10ec0308a9702922be405280a1004a2e1c1a48005164e00cc05ac3670cf219dc1e440a5874637d2051c0cb1711018602483b50186305c03040a187aa34a204ecb8b000a2c9c0038b89096e02743ed8a96813b01ac57c8b8b171212dc0658b8d004a2e1c0028b27063a028c5c2809d17060f5c05080a4813b0f0c04e40a587ae3efa04ec06b0139028e000807719d62e3c0ba8025170e107405180b71b2a090c12e8b7b16fa1c4435283370d7e2e0c2aa834d077e3392051c02500022f740ba8d951b8902766fa8af8805f01ac57c4025804a2be404e802f167e0014593814301690276051809d1719028e0028b27004a2be45c5800701460f541f58b891706029454b901d0bee19ec7df8836816b31245a440a58146009457c80a507de0fb40178b3f000a2c9c0008a2102862d240b481291c9902960028b27004a2be405183eb17062e240178b3f01be00040468005164e2e2c0038035152e40742fb861501e9028e05180151e89028e0128af90002023a017c02f0145028633e86a1128500be0128af91712027401a8b8b0962101c03e8005164e001c0008d2907aa0fac5c1803308760ec4017842b0d42)) (q (ReplayFast.packedGroup 6 0x235204ec7b90146208c04388db11ae02a4023821311aa01dc0ce887b03a6020c04e88af09da029446b82fb010e236c46e80690aa20c5a054c08711b601dc023804d057a067430e88d5013606f405f40a380ee011c17b87b9014623542488354814b3f3c09a851e8147021c46d808d821a084a043c047010e148403b804705ee045c04680a1838a1bc204ece79177a126a046c077008e145429088af1046015415f88d710f6074c041808d1f9e045c271408d8662099c5438a9d023631dc54040838136099c0004047811a235c03d809d0106236c0238068813b020c46d8017013a22bc034808d11ae227c050851111aa028c4578467021a1ee2051c4970b761bf43668ddf06b611240868de31e5a064c1668322814322bc47c88c9046601ea041c08d01050276046851711ad023604688db002e023446d88dd113e027403485510a7200c445e8005111d027603b84f1011a236c79986fd0dc6237444f806909a215442968031062e07e4447809985f61efa046c8dd0a4222bc28d88d500d2154404680991b5e1c7c36685771bbe12f445e409980ee203c477408d915e23e411988c880d701ac034408b80d217046c440878e861ee203dc51111a901de03b88db00f6020e28a88d680f701ec03b851b11b501ee03488d514e6020c7ac807b111d020e42681ff09be29cc3ee855111b901de46e85bf109a01a403b853b00f61d5203bc84d00d2223c0ff88dd00ee166c47c808311aa35b42db81d71a7a1bf2041c84d00ee23e477d8f0c80f70014786407780d214ec1c288dc80b3235c46e8f330dfa1bec5e0865f0dc6223c2c78dd90bb601a2026c8bd00d2133c29e88db11ba1f3c75a40479e1a1f8420c403785ea09fc4004035808e013401b8034808f011c3e187b500b2146c03d80770f79016602387c301061ecc02c8068808f021c3da8083008d021e046804c808f021c3e187b307aa011c3dd808b0a361f02045c5b300d21f043d9808b06121ee42c78d590dfa1c140fe86c70f56026402687b4813323b40ed87b080b30c243db87b90b7e01343da853906f9013603480370f761f0c02687c10b3616d438186fb0dba2f042cd85110f7a1e942688551054a14bc0e984f509321eb41c68dd6806f00dc3e0805900fb12447b0404d81061ecc04587c10a361eec026846300fa023624b81ac809b020c3d9808b0f821e9428a87bd0a36013404187b301161f0428a87bd0a361ed403b849304c1022e230808786121ee2041c5210f8200dc39a407d8f72011e3da848309be16fc023807b8f7600dc28a87c080ef1eec01b87c10a421ecc3db84870d5100de2d98036808f0cb43de40378f861f0401b87bd00d214dc2e0859b0f020d6c28b87b306c61edc6bb87ff0f7100de03484cf0a6e1f0410980770f623ab437e86fb0dc62f043e180470aa200da03bc7c30f823ab437e86e300d2133c29b859d179206d40238551107a14b2023c7c10b36011c3d5401984d20062035c5510f461c8c778406582f6186a02ec53b0709013e034855111e1011625f87f0807b06d420c40258b623e92002c491000a01ac0e1838b004a13b469b40258922001403585450386165c6f384eb0a22146c31b80171cf2011416388e9009e074c01240058922151400285971bce00f428880170a3623a41638545008a013c0e9898f0001013e00b8882808b005c415403d800a00f4147859709d2379201ec0050a8a12443b9838b0a2234dc2778f69079e03bc23a81730f4e229405b8bf519323aa2002c07700ba03bc23a807b000a00f41478ea9056e0c4427f8064807b01ec2a28509045100160358077000a12442a2805d01de11d403d8de7007a3c8438d86bd093201f462d80439fe6205a01ec49100ee017407783d108ea01ec03584991d52027417d8f690d7a38f40278cdc800b124401e806b0a8a01dc045804500ba03bc1e884751d520c447b483cf114a01ec6f3804f0086145c1b98397077a37ec04181b9021a410c16687610009010e248854500ee01ac02e83cf07a203bc23a807b008a3aa401e8f69009e0a3c1ea84fd0a461d342b28d231a160aac5a38b6b16d22a340218b6c809f0a3c29085ab1daa145426e8013009d011601e84910a8a01dc02e80ef07a211d403d8de7079e01ac0458f69011a321c1788749008a00ec0438099058e2cf457a81471639026628a855f1e421fb2043c56101b6021a046c5450aca124403b805d01de11d403d8de700d6023418d8d98811b1514248803d1ed2159403b805d01de0f4423a807b1bce01ac04582f10e92011404680d90e7502362488087889a10d40ca873a807b02642a2849100ee017407783d108ea01ec6f38499079e01ac1f585ed013a00f42b280d31a0602346cc815f05e21624251844d11f23bb4050403d80d615142f6849100f6379c24c808b190e1d24043803d016e057c251844d0aba23e4050c097078a17cc308896f12d23d2c4b5409d80ba151403b80ef08ea01ec1e7806b01160a3c75488a50f4e034c2d7858b09f6159204cc05d095a03ba02ec06b00ba022e2a284910f99022631c87ba80fb29cc0bf871a80bb124423b854509220fec1fa804100ee01ac33f80d30aca01f42828d35027e1454280851709e2042406880b906b617b424c808b0bae022417d809919ba0174362810280bb01745378a47147627fc4f289af1452) (ReplayFast.packedGroup 6 0x146c03682c7010a00040bcc8e902eb20ac0e98882811f23f47fb8013011e04720b6cdf507bd05a61328ecd0abd052e09582c880db14742a5859705ee175c03a82850296401c03683348297165c17b816d014601d40ed8175029605a20bacebd0a2205b4627854b050a00cc23e8ecd1f1905ce1328ebc82db152c142830901363f3c2b285111bf63f020b4cf91185e067a03bc06910a214ec03b80690b821d5447540778612121403b4167800a021a0b2c4611191057e184864f0b7616dc2ce8c550b66259c28b895282bb15246cb414f9dc60c0201bc03719e5040e01b898681fb00dc64640c3806e184a055c0ab042102ee00f8d9c810f070c20c40818102087410f8a308103281c10d8a0880fb0ab4286407b823a071a03ac49119a901ce6068d39018501c64c8883b03a62462037c2cd01fe064c07e8102809b23140408854807b14ec1264037809a02ec01e878b00f61bf434b803700de1e3a01bc04d017600f43c5853d00fa00dc18f801700e201cc366866500ea0d6c6f484e10eb6132c2bc85af05b2104c3bd40759aee013405d803d0f1601f401b831f002e1e540d58074807b02ec026807d007a021a05dc04d00fa00dc18f801700d235ac37286ff0d9e31542dd8ddf06b638e43c8845f021a1cc203ac64f0f1d013603e8037009a1e7c62a86fd0c4e0c246a18794809b01f403a86e50dfe31542db879d0b3a013203ac07d006e0c7c00b814f0eb616bc2e0858f00e201d4039815d0a221e743c48c550a721bf4298866509960b5c3bc828f11b202ec3c6415d80fa053c3ad85110f3a3adc01b807100e6199416b80050ef1053e03e803700ea01cc2ce85330b6e1bf418486271a861e5a01bc03700f701f462a8768809b14443ad40378e9e00dc026406f80ea01bc29e8d66809b1bf437187571ad601a201bc04d029e0574002807d010a150c01b862900db14443d340378b2e150c6f3806d006e1c92036c46f01dd00de2a1828505e608f401b807d000a02142cb8de70b6601b4627847305ce04f409f87870ee206fc05b807b073a0d620aec07d0a8602a40ae8005010a089c6358d4c82bb150c03a806f00e62bec28880050fa102a60d880a8829f01f4184814b028200140424141861a360417982271a9a0cec15e814082970c241868543051e0bcc1428fcf05b6141c2b2851103b9013637e814b06121bf4026862700e201bc242814f02fa053608680348297199403880730e8e0e443a540879c6e35c46b5407d82ba01f439f87630a361cdc03780870eb608943ab407d8ed201a403e814d029601c4039874b05ae1d3a0a5c76300ea01cc0a540878a2a1d8a03ec15d00fa0bd42df8763010e1e2c2458ecb091a123c3ca878f1a86164c31685c90a7a146c3cd408785ea057c3b18ecb091a021a0afc2f50ec6057c29c85370a361e220afc76300ea01cc0af8d6b0a661d6c28c86e92012144c3c488b107c21e320afc6eb0c5a350a0aec14d0e9d01f617a807d0ec503c60788034829b007c3b1414b8cce1b9c29985150eb50526495893f0c4a25fa0a3c53f028e06dc0a1818506b606d40a184191c7225b458885c3000a20620a3c53f0382050e242805882830c3c2548e1a825316643b78a5680b7193c6b68cd10c9e0b1c02d8ef507d202e46b6864f025205040a1812507f905164a0817f12f10506458821312ca05fc49c405b9ada02e432789f700b63c446bb814511621fbc0a082130a7a17720a2c0b9028a2d5202dc05b15de35b405c864f16a62d541ec8141028b05145a883ab16ad05165aa8143169e0ec45ab4143869a3c1a0a0c8b10426255202dcd6d028234a405c864f1dea3c1c1a683fd00b5050632781270595016e02d88b0825303f410987de824320a411c411d98f20902033cd1f09463ac403340b981723bd208dc547050a1a5205ccd6d088216646a980b8822b18d425083b30751043e026817d0069040e11b8b0e81fb1d9c3af40c1818220aa07ac0690a76211a079c4cd0a5503ae0448deb045606dc05a40e993ba175a073c51b1049007e28a801e81cb0e041c380410ee9007e290801f057e2c2416185a91292165428d8f73003a13744c940d3850a070a00fc5a9057e2c2407280e7003e034a073cb0905860afc6698c471f9d03961618f9b0b2a039408a8c47016202cc1d0828b05e6178a072c595003a007c074858b0a36137206fc17d024103763418cc70481034e7328ebc81a3329c6cd40cf9dea23e2061c3d30bd103063cc873d03de07b458c40bf9c762aaa05ec495035902ee24386c8817319840dd40b581e22082055c3610ae902a600288e6814b073429240a384d612aa04ec4850299023601587930e81020e41f891c80f713b437c83de80b301dc023808711b601ec08b8823009a21ec10982c911aa144446b81d30105013603d8117010e236c0238077011a235c2ce809d11aa013402c8f1900d216142da85690e05027628e804700ee3f4403b804705ee01ec08b80a1010e236c4578467104601545618077008e021c46d88af0a8e0bdc1aa809d010a0f7c1f884d4813b021c03d88db011a22bc233859709da025c5d182af1bf90236288808711b6011c46e8c550e0601dc142854705ee2354193806880f71ee404388db011a0274109807a813b021c46d8077008e0af446e809b05f60aca046c7b9010e236c04e851d011a)))) (q (q (q (ReplayFast.packedGroup 6 0x361db808b003a15fc2cc845304fa003451e8107203e03846cd802d00fe282a006c01d076e172c2b285cf0b2a0b34164807d05360aac19f80270086276c00689d8804f0edc0458083004e098a02bc01d076e172c2b2857f0b2a1664525805714b2114c164827d00fa0a6c08889e9145a366c0468a1880af0edc0458517014a296408b801d1496172c09382bd13d2263c0148057145902962ca8b6514b1027e00e8595063e027c5258a59059a0b1c09582ab14060c8452f409f863e173426080898962011a024c4b1080e165c2cc8431085e0e8c1db83b107aa404a013c029004e00ac4eb80491379020e0418089133e07b4502408983de1ea2041c01d134a28240f58a1e8103007404089c3137a08644e0407f83de3ee2024c1310f89010e2cb8599024e034201bc12f020d0076024801d0b0201fc04480370086160c024857f01060aec19c8113021a00742e685970b2a16641cf839b089a022c14284c303862fe43b78a170e721ccc21f80a51455022601b80430b0601242bf808305760ce4086801d0b9a16542cc80890736113458584c30ede26c2044c049003a160403f4083808600dc197810d0b3203fc083407f8ac23bb2024c043006e165c156804901a6282a024c043055a012408b80370b2e165403f828502523374185856a80ff145c00e4049829a010e01b801d0b0201fc14082890626145c2b0808300863bb41cf8049016d010e01b832f0116165c0e1801d0b0616542cc8fe118be127c28586c3002600841c381150c12337402186bd060a084c4484083803a145c045859700fe070c2ca85991416337410988cb08b6295a029c3db042617f201bc03700fe225c2ca82c70b2e070c505871b00863dc435e8303149900de44b857f0b06165401b825d04b63e9201bc07f17fa02b47ce8c65021a165c0e18595059a408c30089f900a6022200ec03701ae007403f85cd0b2e16542cc8d230ac2148c0e183c118d2041c0968c3d059a3da42b588e919ba08dc1ae407199ba275a024c5cf0b2a042c08982c90d1500de00e8071006e165403f85970386180481182cd19ba022402480d913f2014e08f8a56809315fc2c18d990576005a01bc59500e2165c03f81c30502166401b803519ba267c5058db913de0464358403780fe00742ca859703860a042b583d5006e267c5028a15141601242b08523018e36e41978a1b074627bc5068255017900de03f801d00e2020c2cb85990d7a014c5ad805300fe165c0388089053600742bf858308be00dc06582bb0002044c199809e819701fc2cb808908be0a6c140801d1b72044c515809f80fe165c2b581eb013e3ddc24c82a9028e202a04fc1eb00560954721864318621a242fa85cd0b2e16542e585230ee60e8c5fc8db7141e0e6453540378b2e01fc2b583d50502165401b405380fe165c03880890ad60f542ca8281003a1664465845f00a600de4d089a7009636e419785610a4626744d489af136a0e8c06582a304a600da029c07f0b2e01c404485991196117c2b583d5050200740248a571b720cbc04f805500a607ac2b08a2313e228bc5148257017b056401b409f8b2e2092041c5950b2e070c16489a71416000466e81eb04262092038c5970b2a148c2cb807f017a070c0868313050200742e685951672158403888e919ba281450a8a1b142e020c27984b7096228444f78a19073236aa038c5610b9a2ce42cb807f03860a2414081170b32084c2b580f50202040c04f807112ae29ca038c597140a27bc25b8070813f17342e5867f013e03ba081c5970b3228a44ab80708203165c0e18a7114ae285c51589b114f2031c204832f008607ac35e802b04aa040c1838a5c81eb248c2db86fb0cb6165c46f887d104a23941168890817b043400e807f04da165c2ca81c3058e40cc0008a551416010c01581eb0e363a5c1318e230d79007612d81e503c2004c00e82ad0b32041c086810081330bfc626408b81160594459408b81ea05e4045866b01ea146c034808b115614e445c855102f2168405e88b10f42068443381f905f6046a045c0690116207436c809911721e8c43a408b81ea146c4588591017a022a04cc8b90b4205e405e80f50a3622c43d084cd030e01a429b89890306219c0fc8098830f22e40c2c55100d1060e397886682f303d428d80bd166622c440e80f3108d02f607a87f50916122445580bd115905ae2e38daf079a14d439081e90db60e220b2c51501eb0c243fa88b702ca163c599816b02be1bf407a86c882d722dc59988750b3e03d4572416582ca002c4584165916e163c599821302be1bfc3fa865f0bcd05262c7880681cb116c0b240bf883206d40af86fd0d9a13141ca407780d201dc324884080e714ec034406f962e0162018cb2301c9006e2478c0d1a7201cc3e3816a8017146c036800b0a2202fc0bc830900da146c037851d0a22193c47c8ec10ca23a6c79986fd0e0e1b2433a804700d2006c29c8149118e226c2a880308037222c443801b111105e60bc800b09d6165c31b41798a3601b40058511017f39e41638001002e05e203ac2872051002e005806f8b2e002403a400b8016021428d806d0612193c086806e8017146c03682c70a96144428e898f030602fc70f8df5001502fe28e8309010a146c2888001010620ac00088e903a6240c4868427017d060e28886b303c6) (ReplayFast.packedGroup 6 0x2c011880a812f206402b8825105a022441084570b1e356437e87070cea189440d803b80da00ec034408d80ae2092044c30900b1021628e801a81070c7c02d40578426020c02b8418810706d4269815e80af015c109815f0dfa1b3403485371bbe0d6c00280cf0105015e04280570a9a01ba042c00900af01a4109815f0dfa1b3426f8e370d7a166c02b821302be1bf43668e37036a067429b85c10ffe016411d8561094d0206422862510ad015e02b84af028e02044218057095e051c42b821300ae12bc0a3815f0e0e19d431288448107163c36483851a7d015e02c808301020be402b40838426057c37e86cd083206d40ab80830a7a139c1b2885307c635bc4254083842610640da815702be1bf436684df02e235f442488c11ade16bc0e483e28103137c0b340198102063410980188103020401b80b90cc2021a040c037042605dc02c88cb10fa115c2cf85b51e121c0c24c86dd1e3e237c47288250f4601a203fc857105a221445481f111d501f605a87a480ef025c1e2808a80e317443fd400180020482037c00111c1017e000815080af00040d4405380023f32028c0011bc9012e0008d528093000414840438002175a00dc0370a2200dc005801b01160c24072858f124616d437e87030dba0164034803b03fa30e403b403b83fa202a00dc0370076010c00d84971aca30540ae401b806e00ec04285430036005a021c017006e14442a182891f29006e000848f1bce006a01dc00b006f084c01b8019803221f201bc08b0002084c43e803711ca315437e8665007615ac4278545092a379c448804180a201a201dc00105ee151c4704037800223942df8059006e0bdc2a381db0bae232c24888bf06be0e540e5403791ca01642df859f015e370a016c001005900ce141808a805b18f40d4402b86c6022a014ca85091a1bb2012c0011389008e01184610a3a022a011c5411e9d00760db8f9e80330a6c00b400d8cda030c025829c8003022400685cb0b9e000400c8597038600e4697801d187a047200cc02304fa0064000800d003a165c2e785950b96285c66e8c3d0481008e00c8001001a04b4006801d0b2e173c2ca85990b961a0c07f824100e10066000800d003204d406a801d0b9a165c2e785950b9603743418e4f059a0ffc2b540198b32153c00c849900463ddc01283568047006424c85990002153c2e6802313ce00947bb84c90c190096000812d0019006600c800d0afe0f042294023801a166409980fe80330064045859901ca01ba00cc5cd098500060008019001a1664011810701c23f7a011c00d0786293c52b8a550b9a173c2cc85cb006e27e425b88c908760494074401994aa0064528802514ad006652a808b00320e945274019801a17342cb85990b9600ec1c08387069e37d41fd400194aa00342e684c90e1e295c26080d508421bbc519802514a20eac011808b0002145c00c4025801a04241e08a4f0762022a011c00d01aa007451e8a55019a12bc20283ab08621a9401b8659198e1934505400d803a172c2b2800d004600b428b80328047008c03f85830b2a00a4012807c805300740118a3f00fe288c12389a9018a015c01683a30b2e166418f827b0cae17e46598d1500be00a4506811701a2277a011c02d0056010c2c0807f0a2e00742e685970b06173c2e58041022201241e2877306ea0db42b2802308f628d40b4823f036501260158043005a00342e6865d08f501062c1802b0b9e0bac00e859500a60cfc0a5833a8057003423a802b005a145c006801d0b9615942108cbc8057003401685170b9a165c2c185cf0112153c01982e90056027c0068499003a173c2e5899f04720122015c08d0b9e00b428b800d0b960224019854f09320074052823900560124504402b801a05bc2e7858305d200ac02080ac805700a4015810513ad010600e85cf0b9608e403f8083005a0e8c00684990b9a16542cc895b010201046fb84c9009220ac4b68a16815b01fc041802d0746288c50e8249140a00ac10c8e24814b173c2c182e90b9a165c04fcca70bd1023601680430789022600e85cb0ac9014e2cb859500a501fe016800d093200742e785cb0aca145c662854f131e370411c8049055a282a024c5970b2a012466e407d858e2932024cf770d79010e226800c805b0124016808b00860ebc1db8a6a809300b40458043003a172c2b281092055010e016808b003a172c2b289af07560ec44d68109135500b64d8800d089a29b404583ad14e10036016800d136100b6006801d0b9615942bf8393008629c4024801d0b2a022c78b83bd149229dc52b8a67080e0b2403e802d055628ac52e8161049207b407e4057803a288c0f68a3e80870034538801d021a0c4c0858393001a15fc02b808b08a63a5c021843880af00742e58565001a15fc024c3b314ce0424229404394ee101c08b812b024e28044f3843119123d52013c5030a45003600e8027001a0e4c06689a4804f009c13e89e4804f03842cc80431efe009a021c12714a9009e00e85cd0b2e173c2ca85990b96366c7ab8a55142a3da412082cd033a3372006c5cd0982166400689b3011209f44cd80ff003a049c0918728801b027c1db808b00ae12c402486a10d4617e431f8633001a045c80e8f55004e010c093812b13a9010e0ad8428804f17342e785990b9603a45278123026d)) (q (ReplayFast.packedGroup 6 0x3c04b80268047013c04f40158042014c0058ec1007216fc38686e10dae2f0400a82f300d2008c00c809f0d360a3c32480468047014c01140278056139a00ac057001600167608004801701bc029800b001e005401f8610802b01bc00a800b001e014c02d80271c71005600a806f1c720d6c0008f190042017a00ac06f0016003c03b802f0029017e037808100a6002c03a800e802b014c00a403f80de002c04b402f807e017a00ac62f001d002e6b6800b091e13b4221400b8c9e002c017848f002a135c0314015891e193c005802f08860dc407c806700f21d4c22780151f69019e247864f001600bc0318d83089e3eea031c44306e201bc03385e4805f03847cd8ca3183e02c43ec80fb06fe187c2c484ef00c6174c2f1400b8a2201bc005864f001200bc04f400b8c9e01bc00581270591002e0378ef506f2193c070837f001640346928cd101f6042c19e83150eb22bc2017c06909a200ba03bc51d0a2e01bc04f80b900a6025c00784cd0cc201ec2728038805f01a4023801b00720144027802e80eb025c5f0406f9ada193c2d482a7017501b6366822280bb0164749803a800b0c2400285bf00710016002801b00b205fc0108a430ce201b202ac0550115012622e808a802f11540454015801602a2002c00500a2005c2a38069009e027c029805d00163c0401c85bf0002008438686550e261a64364871f001e133c02b82ff0a8e0164004801500de15c42d18f81008e07e402488c3179501be000805700720bfc01085bf00163c04364871f0bce186400786f70afa0a34023864f013200ec0c084b3096a120401a806f01150056000805700720bfc00480170a8e002c00785bf004215bc2bd86f705aa3e0424c813903f214a46d98fbb00be021c00a8f1507c9005e034800100ae002c780800f007216fc010800500a20bfc02986c90e1a2c34433871f0caa0f1c2f085710932005c16a406f821a3c7c02384990b4612e2036cc6d00310086034853b0a6e008400d40058002014c005800f00d23c0429b85c10e261b4402b800500be020c48a803a80c31a140308b0480a7014c496808880bb00240374053891200ea022c0e7003100fe1b0808a806303fc0c987df1bd62c52013c27500d1008e288800f012e184200bc13908f900560078ec111f2005420080168043002c007401791922c1444e4015814a313402e4007809e1902000c00703b601b400782f7050a151c00a80850aca153c291850100d20ee40004015800e005c142806d0a8e008c0ed800705ee0a1403685470062008400a856d007e104403a86f90aca014c3ae401785ee01b42a3801702d9008e2b2802700ed001e034800705ee151c01140079d7a145c17b82850a8e026c02287d5000e37ec164830d011d001e28b8045050a1f5415e806d001e153c17b8547013e3ec436c8007015a0e22022c06d001e153c17b85470a2e0a14022818911fa02bc0fc841f0fba06d41c183de808b026c198854705ee010c02284f68137145c6fd809b1f9e151c14285170a9e01b400782f7016a02cc20f8043008a23f40c881f9026a1f8a05ac2850a8e02be17b8cbd11f9020e002800b0105003e00788e2815b003c0ba404d801e0132052c00f0289028e00780c0809f003c027409f801e23a204bc00f19b902360078f308113003c7974087801e13e2042c00f0ed9020600786f480f7003c3394073801e08da033c00f0ec9017e00788c480bb003c4a04057801e229a028c00f1129011e00788828077003c4684039801e23c200dc00f10a90066007882a802f37d45e9807a801f0064288801700321f2c00b803902be1c142f783090032006c01d851d001e03dc04580ed006a037c02c403b802e1dac01c80191a7230340a74017802e00e60428018802f005c00c806d02be1bec5e086fd061223e42c78b3300d200ec01c805d0d920b3c03481fb0a3a1764693851110a20e8429784991bad00ee0348b331d9e215a01cc06900b201b40af86fd0b1e07f44218141000a106200bc3090032005c0af87070cea00e401d8047001601a429d8081108500ee0028019001607ec01cc017061200e4786815f02921bf201cc01702be1bf42c780370d92001474d40378612050a00cc019010e015c02880390032198401d803680af014400c80af0709014601c805708fe1214028897700ce1112028c03901c6016201dc15f0dfe015c432858f0fa6179a01cc03900a2122401d405180ae232a01dc057027500e600c805700e6213a00cc01900ae239200cc069001200642a3806e8033016400c8039002e0bdc2a380430922106401d811b02e630ba01dcc13014630bc19a4039890a151c1c28009017e008e2488042803300640118039021a001420c8c550dfa015c2c7803508ca00ec17d81551dae24f201dc28f0a8e1c74113856480730064011810d051e153c18b82fb0e3a001420c84bb044e081c1048e09027e04f47f182f50b66064c01c80b70ab61b0447a403981b637ec01c805e80470a3c186886305b63f3c0b181911d7a37ec27d80508033005c7e880170b660c5c17d8fcf0032171200dc82d011a002c2df80890b1e008c01d801b02be1bf414c880a807714740464023800a20b404b80230cc2006c0af87070cea022440c86251036025c01186610036057c37e808d0112163c01d402381121214046881f105a) (ReplayFast.packedGroup 5 0x13602a80491585011e4168f79006500c6005802104550036007818511be061441380310cbe16442d181850b7e011c18180370e1a1ff42ef8c4d0cb6092c064841502b600342aa8f5903d20a72023c185007100c60c2800f10fd000e0158010800300040014021806a0084023821701fe00c400980050386013c008882d009216fc244817b009a2c84110821f1dc10136244817b0099013e10b80130386001401a8021008e03fc1398055009e06dc465817b0092185c636404f96362c2c53f404d865219c46b78824804300d401d804701fe00cc010800500aa012401440218006008400a8059021e116458a4047808e003c1028013006a01f413982171bd603ac73e86d50cea191c0fb404781e200ea018c5930021001e00380308083001c03f403f800e109201ec0071e45000616080008077001c44e4039800e228a019c007103500be00388a0804f001c4544023800e21ca010c0070589007e00388448037108c43e4019800e256440d4015800e064a008c011061223e2008c0110026232a008c01106122322008c8d3000e16fc44e817f002220844258d6f1ea100462c88011002a006429b88388033001c44e817f087a20ba00ac007000200442df889d02fe164441c83f90a6e01f404c80611065004600380010a8e16fc44e817f095e164400c8879002a14dc04c85210cc6223400880aa802b0004003852100120fe40c980ff01421fe463080148033164432f843c802b015453e40138a360002007c5150001001e00f8000800b14840004003961200060058007000a000c07f82bd00020c2447c8ec10072006c0238015001e0142001c00500020c2447c80071d8200840018073003600e415e85bf008e17243348041002a0142001c003000a000418488f9000e3b0401080150046014401c801b00b21c542e4862b0d8e19a42488041008e0af401a805d013a0cac3554003800a000418488f9000e3b0400a800300e6006c01c82bd00a2011c007cdbd00d1000e002800100460c2447c80071d82008438a862b009a01640a9800302fa02443f580950126358c01a8013014e0af40ef80a2800f014c0028001002a0c2400c8007005e06d40138511001d001e760800500020084003809e805f001400080190a3a070a003c069011a001a00cc30911f200e42df8005000200cc00c801b001e03cc04f802f0a2e009a019c02f0612016401d851d002e2db2017c0050002025c288809f007216fc184801b11f23b0401087130dce00bc034808d007900be00280010029009e01d80211d2a00ca002c00500ad008e0408015807216fc005803b00423b0402987130da2005401185170a22))) (q (q (ReplayFast.packedGroup 4 0x460058009001e001400888d311d600ac266801f003a000401a804900461ab436884e10b8e0d5c032402380163f54469401d803e00742a38011001e23ac44281d300461b2c36a86d70c8e0dec64581f48047002c0088005005e234a00fc00b00220014469802b004e002c007801111d6001402a80350002221400e88d300560024365865b1f6600cc317401d8016001400888d30056003c00488570082007c0008055006900460058005001e00240118001006a015400880311096233400e8e7c806300440028023000200d402a800f001200ac024801f10a2133401b84e10b8e00c40324037800200d436986af1fa9007e639801d8c8a0072008c005001e004401b800b003e2332008c00b000a00e400f8010807306142d0800900660bfc0b54033801611fc02582d2804700dc00584df001a0024002800f00463bc438f87210d9a1b6c1bd88cd005f00ac013cddf00d1008e0058879003f00ac3174009800a0024009802e8013003c01c802700161334019803b0056002400f853f007e139c36586d7030a1a34011800100410026009800b005e01a40198005007600ac6ef86cb0dae133c0078039007a1a340118001001200d42b08b0b00990026000800b006a151c0178033007600140158055009200240508abb008616341c083f100e1) (ReplayFast.packedGroup 3 0x15cc2d08185103e194c6d781770e4e0eec33a862500b1000e00880070012005401a8001102e004c022800d00063bc438f86cd004d005600580110b7e001c08b800f008a20844138015004215cc4058025103d00560058007022e002402c8181002a01f43374003801600140014011905a001e00380110026003c46f4007800a002c004800700b2007c008801311ca01ac43e8001006a01546f580ff0051001e009800909e200444728185000e000443e801b06060072003c00b002212bc003801f8016004400988e51196007c0008035000a012200fc009002221f4181800f001a237c00d801d9de2080c390857904b1)) (q (ReplayFast.packedGroup 1 0x2400288210092005c022803500b2000400c88171b5e00b438f806d103d003600388268007002c0018009002216fc0038821008e20640078045104e) (ReplayFast.packedGroup 0 0x58007001e003400881850006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26472 : (runProg 6 (evenMask 217) (s26472,get4 s26472 0) p26472).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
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
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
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
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h14 h26 h28 h30 h64 h75 h78 h84 h90 h104 h107 h108 h109 h116 h117 h120 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u43 := (R u107 Z2189 107)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u105 := (R u121 (R u109 (R u107 Z2121 107) 109) 121)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s26472 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4884,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1044,(R Z6334 u108 108),Z1044,Z1044⟩,Z1977,Z3372⟩,⟨⟨(R u14 Z267 14),(R (R (R Z5323 u26 26) u90 90) u117 117),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u120 Z1217 120),Z6735,(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R u62 Z2360 62),Z3644⟩,⟨⟨(R Z490 u90 90),Z5448,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1558,(R Z6992 u28 28),Z1558,Z1558⟩,(R u116 Z2644 116),Z3861⟩,⟨⟨Z777,Z5768,Z777,Z777⟩,⟨Z1759,(R Z7588 u28 28),Z1759,Z1759⟩,(R u121 Z2951 121),(R Z4468 u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1089,(R Z6410 u28 28),Z1089,Z1089⟩,(R u71 Z2023 71),Z3446⟩,⟨⟨(R u7 Z317 7),(R (R Z5346 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1364 u11 11) u28 28),(R Z6829 u28 28),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,(R (R Z2427 u43 43) u45 45),Z3691⟩,⟨⟨(R Z572 u28 28),(R Z5498 u127 127),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1614,(R Z7091 u108 108),Z1614,Z1614⟩,(R u120 (R u116 Z2709 116) 120),Z3883⟩,⟨⟨(R u65 Z840 65),Z5978,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1814 u67 67),(R (R Z7737 u28 28) u108 108),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u57 Z3029 57),(R (R Z4720 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5193 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1128,Z6502,Z1128,Z1128⟩,Z2180,Z3505⟩,⟨⟨(R u7 Z338 7),(R (R Z5368 u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1430,(R (R Z6874 u104 104) u108 108),Z1430,Z1430⟩,(R (R (R Z2501 u104 104) u108 108) u128 128),Z3757⟩,⟨⟨(R Z646 u78 78),Z5606,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1657 u128 128),(R Z7333 u28 28),(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u62 Z2792 62),Z4196⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6054,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u116 Z1854 116),(R u62 (R u57 Z3129 57) 62),(R (R Z4797 u26 26) u90 90)⟩⟩,⟨⟨⟨Z185,(R Z5254 u117 117),Z185,Z185⟩,⟨(R u71 Z1167 71),Z6602,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2259,Z3579⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1484,Z6900,Z1484,Z1484⟩,(R Z2581 u52 52),Z3801⟩,⟨⟨(R u7 Z725 7),Z5687,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1724,(R Z7497 u108 108),Z1724,Z1724⟩,(R u120 (R u116 Z2911 116) 120),(R (R (R Z4300 u26 26) u90 90) u117 117)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6138,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,Z1945,(R Z3235 u64 64),(R Z4834 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4903 u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1054,Z6358,Z1054,Z1054⟩,(R u7 Z1987 7),Z3382⟩,⟨⟨Z289,(R (R Z5328 u26 26) u90 90),Z289,Z289⟩,⟨(R u120 Z1228 120),(R Z6783 u28 28),(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R u62 (R u14 Z2367 14) 62),Z3651⟩,⟨⟨(R u107 (R u75 Z523 75) 107),Z5457,(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨Z1574,Z7059,Z1574,Z1574⟩,(R u116 Z2648 116),Z3866⟩,⟨⟨Z801,(R Z5773 u127 127),Z801,Z801⟩,⟨Z1763,(R (R Z7592 u28 28) u104 104),Z1763,Z1763⟩,(R u121 Z2962 121),Z4531⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1104,(R Z6430 u104 104),Z1104,Z1104⟩,Z2048,Z3454⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5351 u26 26) u90 90) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1372,(R Z6842 u28 28),Z1372,Z1372⟩,(R u107 Z2432 107),Z3708⟩,⟨⟨(R u75 Z577 75),Z5519,(R u75 Z577 75),(R u75 Z577 75)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7114 u108 108),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2735,(R Z3979 u84 84)⟩,⟨⟨(R u65 Z849 65),Z5994,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,(R (R (R Z7759 u28 28) u104 104) u108 108),Z1822,Z1822⟩,(R u121 (R u107 Z3047 107) 121),(R Z4761 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5197 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1137 7),(R Z6518 u108 108),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2187 u105 105),Z3517⟩,⟨⟨(R u7 Z342 7),(R (R Z5375 u26 26) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1444 u84 84) u90 90),Z6887,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,(R (R (R Z2506 u104 104) u108 108) u128 128),Z3763⟩,⟨⟨(R u14 Z663 14),(R Z5634 u117 117),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u1 Z1666 1),(R Z7413 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 Z2815 126),(R (R Z4256 u26 26) u90 90)⟩,⟨⟨(R Z915 u90 90),Z6074,(R Z915 u90 90),(R Z915 u90 90)⟩,(R Z1893 u45 45),(R (R u62 (R Z3194 u30 30) 62) u64 64),Z4801⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z5270,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R u71 Z1174 71),Z6626,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2264 u43 43),Z3596⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R (R Z5410 u26 26) u90 90),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R Z1495 u125 125),Z6926,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u116 Z2589 116),Z3808⟩,⟨⟨(R u71 Z740 71),Z5693,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1735,(R Z7524 u28 28),Z1735,Z1735⟩,(R u57 Z2937 57),(R (R (R Z4311 u26 26) u90 90) u127 127)⟩,⟨⟨Z971,Z6158,Z971,Z971⟩,Z1956,Z3322,Z4842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5061 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1073 u117 117),Z6374,(R Z1073 u117 117),(R Z1073 u117 117)⟩,(R u7 Z1995 7),Z3388⟩,⟨⟨Z296,(R (R Z5334 u26 26) u90 90),Z296,Z296⟩,⟨(R u121 Z1276 121),Z6799,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u126 (R u109 Z2382 109) 126),Z3663⟩,⟨⟨(R u107 (R u75 Z535 75) 107),Z5467,(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨Z1590,Z7073,Z1590,Z1590⟩,(R u120 (R u116 Z2693 116) 120),Z3875⟩,⟨⟨(R Z806 u78 78),Z5838,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1788,(R Z7607 u104 104),Z1788,Z1788⟩,(R u62 (R u57 Z2970 57) 62),(R Z4587 u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5095 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1110,Z6450,Z1110,Z1110⟩,(R Z2055 u56 56),Z3471⟩,⟨⟨(R u71 Z330 71),(R (R Z5357 u26 26) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u75 Z1379 75),Z6848,(R u75 Z1379 75),(R u75 Z1379 75)⟩,Z2459,Z3715⟩,⟨⟨Z584,(R Z5571 u127 127),Z584,Z584⟩,⟨Z1638,(R Z7158 u104 104),Z1638,Z1638⟩,Z2744,(R Z4047 u127 127)⟩,⟨⟨(R u65 Z856 65),(R Z6014 u108 108),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1829,(R Z7798 u104 104),Z1829,Z1829⟩,(R u121 (R u107 Z3060 107) 121),(R (R Z4786 u26 26) u90 90)⟩⟩,⟨⟨⟨Z153,(R (R Z5203 u26 26) u90 90),Z153,Z153⟩,⟨(R u7 Z1145 7),(R Z6542 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u107 (R u75 Z2235 75) 107),Z3525⟩,⟨⟨(R u71 Z362 71),(R (R Z5380 u26 26) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1461,(R Z6891 u28 28),Z1461,Z1461⟩,(R u57 Z2518 57),Z3780⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z5653,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u65 Z1695 65),(R Z7446 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2836,(R (R Z4271 u26 26) u90 90)⟩,⟨⟨Z924,Z6090,Z924,Z924⟩,(R u109 Z1902 109),(R u126 Z3207 126),Z4807⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5313 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1187,(R (R Z6674 u104 104) u108 108),Z1187,Z1187⟩,(R u109 Z2325 109),Z3615⟩,⟨⟨(R u14 Z453 14),(R (R (R Z5417 u26 26) u90 90) u127 127),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R Z1499 u125 125),Z6937,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2613,Z3824⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R Z5707 u127 127),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1746,Z7539,Z1746,Z1746⟩,(R u57 Z2941 57),(R Z4356 u117 117)⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z6298,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,Z1968,Z3339,(R Z4848 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1077,Z6390,Z1077,Z1077⟩,(R u71 Z2018 71),Z3437⟩,⟨⟨(R u7 Z309 7),(R (R Z5340 u26 26) u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1282 u90 90),Z6810,(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2401,Z3675⟩,⟨⟨Z557,Z5488,Z557,Z557⟩,⟨(R Z1603 u127 127),Z7082,(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u116 Z2700 116),Z3879⟩,⟨⟨Z811,(R (R Z5859 u117 117) u127 127),Z811,Z811⟩,⟨(R u107 Z1796 107),(R Z7639 u108 108),(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4672 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5153 u84 84) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1124,Z6470,Z1124,Z1124⟩,Z2149,Z3491⟩,⟨⟨Z334,(R (R (R Z5362 u26 26) u90 90) u127 127),Z334,Z334⟩,⟨(R u75 Z1386 75),(R Z6858 u104 104),(R u75 Z1386 75),(R u75 Z1386 75)⟩,(R Z2475 u64 64),Z3750⟩,⟨⟨Z599,Z5596,Z599,Z599⟩,⟨Z1649,Z7298,Z1649,Z1649⟩,(R u62 Z2780 62),(R (R (R Z4128 u26 26) u84 84) u90 90)⟩,⟨⟨(R Z885 u26 26),Z6038,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1839 u52 52),(R Z7812 u108 108),(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R (R Z3094 u28 28) u64 64),(R (R Z4792 u26 26) u90 90)⟩⟩,⟨⟨⟨Z163,Z5215,Z163,Z163⟩,⟨(R u71 Z1158 71),(R Z6558 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2255,Z3550⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1472 u30 30),Z6895,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u121 Z2547 121),Z3786⟩,⟨⟨(R u7 Z713 7),Z5666,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1706 u105 105),(R Z7463 u104 104),(R Z1706 u105 105),(R Z1706 u105 105)⟩,(R Z2850 u56 56),(R (R Z4292 u26 26) u90 90)⟩,⟨⟨Z940,Z6118,Z940,Z940⟩,Z1928,Z3231,(R Z4825 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5317 u26 26) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1206 u56 56),(R Z6698 u108 108),(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R (R u109 (R Z2344 u105 105) 109) u125 125),Z3632⟩,⟨⟨Z481,Z5441,Z481,Z481⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z6961 u28 28),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,(R Z2637 u52 52),Z3854⟩,⟨⟨(R u14 Z761 14),Z5736,(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1755,(R (R Z7557 u104 104) u108 108),Z1755,Z1755⟩,(R u57 Z2946 57),Z4399⟩,⟨⟨Z1023,(R Z6310 u28 28),Z1023,Z1023⟩,(R Z1973 u104 104),Z3353,(R Z4864 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4885 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1046,Z6338,Z1046,Z1046⟩,(R u7 Z1981 7),Z3373⟩,⟨⟨Z270,(R (R Z5325 u26 26) u90 90),Z270,Z270⟩,⟨Z1222,Z6737,Z1222,Z1222⟩,(R u62 Z2362 62),Z3645⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z5452,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1560,(R Z7017 u104 104),Z1560,Z1560⟩,(R u116 Z2645 116),Z3862⟩,⟨⟨Z783,Z5769,Z783,Z783⟩,⟨Z1760,(R Z7589 u28 28),Z1760,Z1760⟩,(R u121 Z2953 121),Z4485⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R Z5081 u26 26) u84 84) u90 90),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1100 u30 30),Z6414,(R Z1100 u30 30),(R Z1100 u30 30)⟩,(R Z2024 u104 104),Z3447⟩,⟨⟨(R u71 Z318 71),(R (R Z5347 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1366 u11 11) u28 28),(R Z6835 u108 108),(R (R Z1366 u11 11) u28 28),(R (R Z1366 u11 11) u28 28)⟩,(R u109 (R u107 Z2428 107) 109),Z3692⟩,⟨⟨(R u75 Z573 75),(R Z5502 u127 127),(R u75 Z573 75),(R u75 Z573 75)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7094,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u116 (R Z2716 u84 84) 116),Z3884⟩,⟨⟨(R u65 Z843 65),Z5982,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,(R (R Z7744 u28 28) u108 108),Z1818,Z1818⟩,(R u57 Z3031 57),(R Z4732 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5194 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1129,Z6506,Z1129,Z1129⟩,(R (R Z2183 u105 105) u108 108),Z3506⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5369 u26 26) u90 90) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1439,(R Z6880 u108 108),Z1439,Z1439⟩,(R (R Z2503 u108 108) u128 128),Z3759⟩,⟨⟨(R u14 Z653 14),Z5610,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R Z1658 u128 128),(R Z7353 u28 28),(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R u126 (R u120 Z2809 120) 126),(R Z4252 u127 127)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6058,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u116 Z1860 116),(R u62 (R u57 Z3131 57) 62),(R (R (R Z4798 u26 26) u90 90) u127 127)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z5262,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R u71 Z1169 71),Z6606,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2260,Z3589⟩,⟨⟨(R u65 Z418 65),(R (R Z5406 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1485,Z6918,Z1485,Z1485⟩,(R Z2582 u52 52),Z3803⟩,⟨⟨(R u71 Z733 71),(R Z5689 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1726,(R Z7508 u108 108),Z1726,Z1726⟩,(R u120 (R u116 Z2917 116) 120),(R (R Z4307 u26 26) u90 90)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6146,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,Z1948,Z3318,Z4836⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1060,(R Z6362 u28 28),Z1060,Z1060⟩,(R u7 Z1990 7),Z3384⟩,⟨⟨Z292,(R (R Z5329 u26 26) u90 90),Z292,Z292⟩,⟨(R Z1229 u84 84),(R Z6789 u108 108),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u62 (R u14 Z2368 14) 62),Z3654⟩,⟨⟨(R u107 (R u75 Z526 75) 107),Z5458,(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨Z1577,(R Z7064 u108 108),Z1577,Z1577⟩,(R u116 Z2649 116),Z3868⟩,⟨⟨Z802,Z5777,Z802,Z802⟩,⟨Z1764,(R (R Z7593 u28 28) u108 108),Z1764,Z1764⟩,(R (R u121 (R Z2964 u105 105) 121) u125 125),(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1105,(R Z6434 u108 108),Z1105,Z1105⟩,Z2052,Z3456⟩,⟨⟨(R u71 Z324 71),(R (R Z5352 u26 26) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u75 Z1373 75),(R (R Z6843 u28 28) u104 104),(R u75 Z1373 75),(R u75 Z1373 75)⟩,(R u109 (R u107 Z2438 107) 109),Z3710⟩,⟨⟨(R u75 Z578 75),Z5537,(R u75 Z578 75),(R u75 Z578 75)⟩,⟨Z1634,(R Z7124 u108 108),Z1634,Z1634⟩,Z2740,Z3997⟩,⟨⟨(R u65 Z851 65),Z5998,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1823,Z7769,Z1823,Z1823⟩,(R u121 Z3048 121),(R (R Z4768 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5198 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),Z6522,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u107 Z2232 107),Z3519⟩,⟨⟨(R u7 Z343 7),(R (R Z5376 u26 26) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1445 u84 84),Z6888,(R Z1445 u84 84),(R Z1445 u84 84)⟩,Z2507,Z3775⟩,⟨⟨(R u14 Z665 14),Z5636,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R u1 Z1672 1),(R Z7419 u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 Z2816 126),(R (R Z4259 u26 26) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6078,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z1894,(R u126 Z3204 126),Z4802⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z5301,(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨(R u71 Z1175 71),(R Z6634 u104 104),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2267 u43 43),Z3610⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5411 u26 26) u90 90) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1496 u125 125),(R Z6928 u108 108),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u116 Z2590 116),Z3809⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R Z5694 u117 117),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1738,(R (R Z7526 u28 28) u104 104),Z1738,Z1738⟩,(R u57 Z2938 57),Z4320⟩,⟨⟨Z973,Z6238,Z973,Z973⟩,Z1957,Z3326,Z4843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5062 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1074 u117 117),Z6378,(R Z1074 u117 117),(R Z1074 u117 117)⟩,(R u7 Z1996 7),Z3390⟩,⟨⟨(R Z297 u78 78),(R (R (R Z5336 u26 26) u90 90) u117 117),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u121 Z1277 121),(R Z6801 u104 104),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u126 Z2386 126),Z3668⟩,⟨⟨(R u107 (R u75 Z538 75) 107),Z5468,(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨Z1600,(R Z7077 u104 104),Z1600,Z1600⟩,(R u116 Z2694 116),Z3876⟩,⟨⟨(R Z807 u78 78),Z5845,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R Z1789 u43 43),(R Z7608 u108 108),(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4588 u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5105 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1113,(R Z6454 u28 28),Z1113,Z1113⟩,Z2136,Z3472⟩,⟨⟨(R u71 Z331 71),(R (R Z5358 u26 26) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u75 Z1381 75),Z6849,(R u75 Z1381 75),(R u75 Z1381 75)⟩,Z2461,Z3725⟩,⟨⟨Z586,(R Z5586 u127 127),Z586,Z586⟩,⟨Z1640,(R Z7164 u104 104),Z1640,Z1640⟩,Z2745,(R Z4124 u84 84)⟩,⟨⟨Z859,Z6018,Z859,Z859⟩,⟨Z1831,(R Z7799 u108 108),Z1831,Z1831⟩,Z3071,(R (R Z4787 u26 26) u90 90)⟩⟩,⟨⟨⟨Z158,(R (R (R Z5204 u26 26) u90 90) u117 117),Z158,Z158⟩,⟨(R u7 Z1146 7),(R Z6546 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R u107 (R Z2236 u105 105) 107) u108 108),Z3534⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5381 u26 26) u90 90) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1469 u30 30),Z6892,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u121 Z2535 121),Z3782⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z5656,(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨(R u65 Z1698 65),(R Z7447 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2843,(R (R Z4275 u26 26) u90 90)⟩,⟨⟨Z926,Z6098,Z926,Z926⟩,(R Z1920 u117 117),(R u126 Z3208 126),(R Z4812 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5314 u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1193,(R Z6678 u104 104),Z1193,Z1193⟩,(R u109 Z2330 109),Z3616⟩,⟨⟨(R u14 Z458 14),Z5424,(R u14 Z458 14),(R u14 Z458 14)⟩,⟨(R u126 Z1530 126),(R Z6942 u108 108),(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2632,Z3825⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z5710,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1749,(R Z7541 u104 104),Z1749,Z1749⟩,(R u57 Z2942 57),Z4364⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z6302,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,Z1969,Z3341,Z4861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1079,Z6398,Z1079,Z1079⟩,(R u71 Z2019 71),Z3439⟩,⟨⟨(R u7 Z312 7),(R (R Z5341 u26 26) u90 90),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1341,(R Z6813 u104 104),Z1341,Z1341⟩,Z2409,Z3677⟩,⟨⟨Z559,Z5489,Z559,Z559⟩,⟨(R Z1604 u127 127),Z7084,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u120 (R u116 Z2703 116) 120),Z3880⟩,⟨⟨(R u1 Z814 1),Z5958,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z1799 107),(R Z7691 u28 28),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u57 Z3019 57),(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5172 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1125,(R Z6474 u104 104),Z1125,Z1125⟩,Z2151,Z3498⟩,⟨⟨(R u7 Z335 7),(R (R Z5363 u26 26) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1389,(R Z6859 u108 108),Z1389,Z1389⟩,(R Z2477 u64 64),Z3753⟩,⟨⟨(R Z625 u45 45),Z5601,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R Z1654 u128 128),(R Z7303 u108 108),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u62 Z2781 62),(R Z4172 u84 84)⟩,⟨⟨(R Z889 u26 26),Z6042,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z1844 u52 52),(R (R Z7823 u104 104) u108 108),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z4793 u26 26) u90 90)⟩⟩,⟨⟨⟨Z164,Z5228,Z164,Z164⟩,⟨(R u71 Z1161 71),(R Z6566 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2256,Z3572⟩,⟨⟨(R Z386 u104 104),(R (R Z5401 u26 26) u90 90),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1475,(R Z6896 u104 104),Z1475,Z1475⟩,(R u121 Z2548 121),Z3787⟩,⟨⟨(R u7 Z714 7),(R Z5668 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1712,(R Z7464 u108 108),Z1712,Z1712⟩,(R u120 Z2857 120),(R (R Z4295 u26 26) u90 90)⟩,⟨⟨Z942,Z6126,Z942,Z942⟩,Z1931,(R Z3232 u64 64),Z4826⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5320 u26 26) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1207 u56 56),Z6713,(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R (R u109 (R Z2346 u105 105) 109) u125 125),Z3633⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z5443,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1553,Z6976,Z1553,Z1553⟩,(R u116 Z2640 116),Z3858⟩,⟨⟨(R u14 Z770 14),Z5741,(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1756,(R Z7568 u28 28),Z1756,Z1756⟩,(R u57 Z2947 57),(R Z4407 u117 117)⟩,⟨⟨Z1027,Z6318,Z1027,Z1027⟩,(R Z1974 u104 104),Z3355,Z4866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4887,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1049,Z6350,Z1049,Z1049⟩,(R u7 Z1984 7),Z3375⟩,⟨⟨Z285,(R (R (R Z5326 u26 26) u90 90) u127 127),Z285,Z285⟩,⟨(R u120 Z1223 120),(R Z6744 u108 108),(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u62 (R u14 Z2364 14) 62),Z3647⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z5453 u127 127),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1566,Z7054,Z1566,Z1566⟩,(R u116 Z2646 116),Z3863⟩,⟨⟨Z791,(R Z5770 u117 117),Z791,Z791⟩,⟨Z1761,(R Z7590 u28 28),Z1761,Z1761⟩,(R u121 Z2955 121),Z4487⟩⟩,⟨⟨⟨Z35,(R (R (R Z5082 u26 26) u84 84) u90 90),Z35,Z35⟩,⟨(R Z1102 u30 30),Z6418,(R Z1102 u30 30),(R Z1102 u30 30)⟩,Z2035,Z3449⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1369,(R Z6839 u28 28),Z1369,Z1369⟩,(R u109 Z2429 109),Z3694⟩,⟨⟨(R u75 Z574 75),(R Z5508 u127 127),(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7096,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2723,Z3885⟩,⟨⟨(R u65 Z845 65),Z5986,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1819,(R (R Z7749 u28 28) u104 104),Z1819,Z1819⟩,(R u57 Z3033 57),(R (R (R Z4752 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5195 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1132 7),Z6510,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2185 u105 105) u108 108),Z3509⟩,⟨⟨(R u7 Z340 7),(R (R Z5371 u26 26) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1441 u84 84) u90 90),Z6885,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,(R (R Z2504 u104 104) u128 128),Z3760⟩,⟨⟨(R u14 Z654 14),Z5615,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1659,(R (R Z7358 u28 28) u108 108),Z1659,Z1659⟩,(R u126 (R u120 Z2812 120) 126),(R (R Z4253 u26 26) u90 90)⟩,⟨⟨(R Z913 u84 84),(R Z6062 u28 28),(R Z913 u84 84),(R Z913 u84 84)⟩,(R (R Z1866 u104 104) u108 108),(R u62 Z3181 62),Z4799⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5266,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u71 Z1171 71),(R Z6610 u104 104),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2261,Z3591⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5407 u26 26) u90 90) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1487,Z6920,Z1487,Z1487⟩,Z2585,Z3805⟩,⟨⟨(R u75 (R u71 Z736 71) 75),Z5691,(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1729,(R Z7512 u28 28),Z1729,Z1729⟩,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R Z4308 u26 26) u90 90)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z6150 u104 104),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,Z1949,Z3319,(R Z4837 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5058 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1070,Z6366,Z1070,Z1070⟩,(R u7 Z1992 7),Z3385⟩,⟨⟨(R Z294 u78 78),(R (R Z5330 u26 26) u90 90),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u57 Z1248 57),(R Z6796 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u126 (R u109 Z2377 109) 126),Z3658⟩,⟨⟨(R u107 (R u75 Z529 75) 107),Z5462,(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨Z1580,Z7068,Z1580,Z1580⟩,Z2658,Z3873⟩,⟨⟨Z803,(R Z5782 u127 127),Z803,Z803⟩,⟨Z1765,(R Z7594 u28 28),Z1765,Z1765⟩,Z2965,Z4567⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z5087 u26 26) u84 84) u90 90) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1107,Z6438,Z1107,Z1107⟩,(R Z2053 u56 56),Z3458⟩,⟨⟨(R u71 Z325 71),(R (R Z5353 u26 26) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u75 Z1375 75),(R (R Z6844 u28 28) u108 108),(R u75 Z1375 75),(R u75 Z1375 75)⟩,(R u109 (R u107 Z2440 107) 109),Z3712⟩,⟨⟨(R u75 Z580 75),Z5544,(R u75 Z580 75),(R u75 Z580 75)⟩,⟨Z1635,(R Z7128 u28 28),Z1635,Z1635⟩,Z2741,Z4004⟩,⟨⟨(R u65 Z853 65),Z6002,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1825,(R Z7771 u104 104),Z1825,Z1825⟩,(R u121 (R u107 Z3058 107) 121),(R (R Z4784 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5201 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),(R Z6534 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u107 (R u75 Z2233 75) 107),Z3522⟩,⟨⟨(R u7 Z344 7),(R (R Z5377 u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1446 u84 84) u90 90),Z6889,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,(R u57 Z2509 57),Z3776⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R Z5637 u127 127),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨(R u65 Z1689 65),(R Z7444 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 Z2818 126),(R (R Z4260 u26 26) u90 90)⟩,⟨⟨Z917,(R Z6082 u104 104),Z917,Z917⟩,(R Z1897 u45 45),(R u126 Z3205 126),Z4803⟩⟩,⟨⟨⟨Z194,(R Z5302 u127 127),Z194,Z194⟩,⟨Z1182,(R Z6638 u108 108),Z1182,Z1182⟩,Z2268,Z3613⟩,⟨⟨Z440,(R (R (R Z5413 u26 26) u90 90) u117 117),Z440,Z440⟩,⟨(R Z1497 u125 125),Z6932,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u116 Z2602 116),Z3821⟩,⟨⟨(R u71 Z745 71),Z5696,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1739,(R (R Z7527 u28 28) u108 108),Z1739,Z1739⟩,(R u57 Z2939 57),Z4332⟩,⟨⟨Z976,(R Z6254 u28 28),Z976,Z976⟩,Z1959,Z3328,(R Z4845 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5072 u84 84) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1075 u117 117),(R Z6382 u104 104),(R Z1075 u117 117),(R Z1075 u117 117)⟩,(R u7 Z1997 7),Z3413⟩,⟨⟨(R Z298 u78 78),(R (R Z5338 u26 26) u90 90),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u121 Z1279 121),(R Z6802 u108 108),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u126 Z2388 126),Z3670⟩,⟨⟨(R u75 (R Z540 u67 67) 75),Z5471,(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨(R Z1601 u127 127),(R Z7078 u108 108),(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R u120 (R u116 Z2697 116) 120),Z3877⟩,⟨⟨(R Z808 u78 78),(R Z5846 u127 127),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R Z1790 u43 43),(R (R Z7623 u104 104) u108 108),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5120 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,Z6462,Z1114,Z1114⟩,Z2145,Z3475⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5359 u26 26) u90 90) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u75 Z1384 75),(R Z6851 u104 104),(R u75 Z1384 75),(R u75 Z1384 75)⟩,Z2463,Z3727⟩,⟨⟨Z589,Z5588,Z589,Z589⟩,⟨Z1643,Z7293,Z1643,Z1643⟩,Z2772,(R (R (R Z4125 u26 26) u84 84) u90 90)⟩,⟨⟨Z864,Z6026,Z864,Z864⟩,⟨Z1833,(R (R Z7808 u104 104) u108 108),Z1833,Z1833⟩,(R (R Z3092 u52 52) u64 64),(R (R Z4788 u26 26) u90 90)⟩⟩,⟨⟨⟨Z161,(R (R Z5206 u26 26) u90 90),Z161,Z161⟩,⟨(R u7 Z1148 7),(R (R Z6550 u28 28) u104 104),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2253,Z3545⟩,⟨⟨(R u71 Z365 71),(R (R Z5397 u26 26) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1470 u30 30),Z6893,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u121 Z2541 121),Z3783⟩,⟨⟨Z705,Z5661,Z705,Z705⟩,⟨(R u65 Z1701 65),(R (R Z7448 u28 28) u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2848 u56 56),(R (R Z4289 u26 26) u90 90)⟩,⟨⟨Z935,Z6110,Z935,Z935⟩,Z1924,(R u126 Z3209 126),Z4813⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5315 u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1203,(R Z6686 u104 104),Z1203,Z1203⟩,(R u109 Z2336 109),Z3619⟩,⟨⟨(R Z464 u26 26),Z5429,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u126 Z1535 126),(R Z6949 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R Z2634 u52 52),Z3830⟩,⟨⟨(R u71 Z751 71),Z5715,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1751,(R Z7542 u108 108),Z1751,Z1751⟩,(R u57 Z2943 57),(R Z4368 u127 127)⟩,⟨⟨(R (R Z995 u28 28) u52 52),Z6306,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,(R Z1971 u104 104),Z3351,Z4862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1082,Z6402,Z1082,Z1082⟩,(R u71 Z2021 71),Z3443⟩,⟨⟨(R u7 Z314 7),(R (R Z5342 u26 26) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1362 u11 11) u28 28),(R Z6814 u108 108),(R (R Z1362 u11 11) u28 28),(R (R Z1362 u11 11) u28 28)⟩,(R (R Z2423 u43 43) u45 45),Z3689⟩,⟨⟨Z561,Z5492,Z561,Z561⟩,⟨(R Z1605 u127 127),(R Z7085 u28 28),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u120 (R u116 Z2704 116) 120),Z3881⟩,⟨⟨(R u1 Z817 1),Z5970,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u107 Z1802 107),(R Z7696 u28 28),(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R u57 Z3020 57),(R Z4691 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5173 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1126,(R Z6494 u28 28),Z1126,Z1126⟩,Z2157,Z3500⟩,⟨⟨(R u7 Z336 7),(R (R Z5366 u26 26) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1426,(R Z6864 u104 104),Z1426,Z1426⟩,(R Z2480 u64 64),Z3754⟩,⟨⟨(R u109 Z641 109),Z5602,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R Z1655 u128 128),(R Z7310 u28 28),(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R u62 Z2789 62),(R (R Z4176 u84 84) u117 117)⟩,⟨⟨Z897,Z6046,Z897,Z897⟩,(R u116 Z1847 116),(R (R Z3120 u108 108) u128 128),(R (R Z4794 u26 26) u90 90)⟩⟩,⟨⟨⟨Z165,(R Z5231 u117 117),Z165,Z165⟩,⟨(R u71 Z1163 71),(R Z6586 u108 108),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2257,Z3574⟩,⟨⟨Z387,(R (R (R Z5402 u26 26) u90 90) u127 127),Z387,Z387⟩,⟨Z1479,(R Z6897 u108 108),Z1479,Z1479⟩,(R Z2556 u117 117),Z3789⟩,⟨⟨(R u7 Z719 7),Z5670,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1717,Z7465,Z1717,Z1717⟩,(R u120 Z2858 120),(R (R (R Z4297 u26 26) u90 90) u117 117)⟩,⟨⟨Z943,(R Z6130 u28 28),Z943,Z943⟩,Z1937,(R Z3233 u64 64),Z4828⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5321 u26 26) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1210,Z6733,Z1210,Z1210⟩,(R (R u109 (R Z2347 u105 105) 109) u125 125),Z3635⟩,⟨⟨(R Z488 u78 78),Z5444,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1554,(R Z6978 u108 108),Z1554,Z1554⟩,(R u116 Z2642 116),Z3859⟩,⟨⟨(R u14 Z771 14),(R Z5742 u127 127),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1757,(R Z7578 u28 28),Z1757,Z1757⟩,(R u57 Z2948 57),Z4421⟩,⟨⟨Z1030,Z6326,Z1030,Z1030⟩,Z1975,Z3357,(R Z4867 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4888 u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1051,Z6354,Z1051,Z1051⟩,(R u7 Z1986 7),Z3380⟩,⟨⟨Z286,(R (R Z5327 u26 26) u90 90),Z286,Z286⟩,⟨(R u120 Z1224 120),Z6780,(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R u62 Z2365 62),Z3649⟩,⟨⟨(R u75 Z522 75),Z5454,(R u75 Z522 75),(R u75 Z522 75)⟩,⟨Z1572,Z7056,Z1572,Z1572⟩,(R u116 Z2647 116),Z3864⟩,⟨⟨Z794,Z5772,Z794,Z794⟩,⟨Z1762,(R Z7591 u28 28),Z1762,Z1762⟩,(R u121 Z2957 121),Z4488⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1103,Z6422,Z1103,Z1103⟩,Z2041,Z3452⟩,⟨⟨(R u71 Z321 71),(R (R Z5350 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u75 Z1370 75),(R Z6841 u28 28),(R u75 Z1370 75),(R u75 Z1370 75)⟩,(R u109 Z2431 109),Z3696⟩,⟨⟨(R u75 Z575 75),Z5514,(R u75 Z575 75),(R u75 Z575 75)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z7097 u28 28),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2729,Z3886⟩,⟨⟨(R u65 Z847 65),(R Z5990 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1820,(R (R Z7750 u28 28) u108 108),Z1820,Z1820⟩,(R u121 Z3046 121),(R Z4755 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5196 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1135 7),(R Z6514 u104 104),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2186 u105 105) u108 108),Z3515⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5372 u26 26) u90 90) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6886,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R (R (R Z2505 u104 104) u108 108) u128 128),Z3762⟩,⟨⟨(R u14 Z657 14),Z5632,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u1 Z1663 1),(R Z7401 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 (R u120 Z2813 120) 126),(R (R Z4255 u26 26) u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6070,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z1871,(R u62 Z3191 62),Z4800⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z5267 u127 127),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u71 Z1172 71),(R Z6614 u108 108),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2262,Z3594⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1490,Z6923,Z1490,Z1490⟩,(R Z2586 u52 52),Z3806⟩,⟨⟨(R u71 Z739 71),(R Z5692 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1734,(R Z7518 u108 108),Z1734,Z1734⟩,(R u57 Z2933 57),(R (R (R Z4309 u26 26) u90 90) u127 127)⟩,⟨⟨(R Z969 u67 67),(R Z6154 u108 108),(R Z969 u67 67),(R Z969 u67 67)⟩,Z1950,Z3321,Z4839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5059 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1072 u117 117),Z6370,(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R u7 Z1993 7),Z3386⟩,⟨⟨(R Z295 u78 78),(R (R Z5333 u26 26) u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u121 Z1274 121),Z6798,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u126 (R u109 Z2380 109) 126),Z3661⟩,⟨⟨(R u75 Z531 75),Z5466,(R u75 Z531 75),(R u75 Z531 75)⟩,⟨Z1581,(R Z7072 u28 28),Z1581,Z1581⟩,Z2665,Z3874⟩,⟨⟨(R Z805 u78 78),(R Z5788 u127 127),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R Z1787 u43 43),(R Z7596 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4575 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5092 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1108,Z6446,Z1108,Z1108⟩,(R Z2054 u56 56),Z3469⟩,⟨⟨(R u71 Z326 71),(R (R Z5356 u26 26) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u75 Z1377 75),(R Z6847 u28 28),(R u75 Z1377 75),(R u75 Z1377 75)⟩,Z2454,Z3713⟩,⟨⟨Z583,Z5549,Z583,Z583⟩,⟨Z1637,(R (R Z7133 u28 28) u108 108),Z1637,Z1637⟩,Z2743,Z4024⟩,⟨⟨(R u65 Z854 65),(R Z6010 u104 104),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1827,(R Z7777 u104 104),Z1827,Z1827⟩,(R u121 Z3059 121),(R (R Z4785 u26 26) u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z5202 u26 26) u90 90),Z141,Z141⟩,⟨(R u7 Z1143 7),(R Z6538 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u107 (R u75 Z2234 75) 107),Z3524⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5378 u26 26) u90 90) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1447,Z6890,Z1447,Z1447⟩,(R u57 Z2512 57),Z3778⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R Z5652 u127 127),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R u65 Z1692 65),(R Z7445 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2825,(R (R Z4263 u26 26) u90 90)⟩,⟨⟨Z922,(R Z6086 u108 108),Z922,Z922⟩,(R u109 Z1899 109),(R u126 Z3206 126),Z4806⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5309 u117 117) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1183,(R Z6654 u104 104),Z1183,Z1183⟩,(R u109 Z2323 109),Z3614⟩,⟨⟨(R u14 Z447 14),(R (R (R (R Z5414 u26 26) u90 90) u117 117) u127 127),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R Z1498 u125 125),(R Z6936 u28 28),(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2611,Z3823⟩,⟨⟨(R u71 Z746 71),(R Z5697 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1744,(R Z7530 u28 28),Z1744,Z1744⟩,(R u57 Z2940 57),Z4344⟩,⟨⟨Z982,Z6294,Z982,Z982⟩,Z1960,Z3337,Z4847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1076,(R Z6386 u108 108),Z1076,Z1076⟩,(R u71 Z2016 71),Z3434⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5339 u26 26) u90 90) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1280 121),(R Z6808 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u126 Z2391 126),Z3672⟩,⟨⟨Z546,(R Z5472 u127 127),Z546,Z546⟩,⟨(R Z1602 u127 127),Z7079,(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u120 (R u116 Z2698 116) 120),Z3878⟩,⟨⟨(R Z810 u78 78),(R Z5852 u127 127),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R Z1791 u43 43),(R Z7633 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4671 u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5131 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1123,Z6466,Z1123,Z1123⟩,Z2147,Z3489⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5361 u26 26) u90 90),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1385,Z6856,Z1385,Z1385⟩,Z2472,Z3729⟩,⟨⟨(R Z598 u108 108),Z5591,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1646,Z7295,Z1646,Z1646⟩,(R u62 Z2777 62),(R (R (R Z4127 u26 26) u84 84) u90 90)⟩,⟨⟨Z877,Z6030,Z877,Z877⟩,⟨Z1836,(R Z7809 u104 104),Z1836,Z1836⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z4789 u26 26) u90 90)⟩⟩,⟨⟨⟨Z162,(R (R (R Z5207 u26 26) u90 90) u127 127),Z162,Z162⟩,⟨(R u7 Z1149 7),(R (R Z6554 u28 28) u108 108),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2254,Z3547⟩,⟨⟨(R u71 Z366 71),(R (R Z5398 u26 26) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1471 u30 30),Z6894,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u121 Z2542 121),Z3784⟩,⟨⟨(R u7 Z707 7),Z5665,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),(R (R Z7449 u28 28) u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2849 u56 56),(R (R Z4291 u26 26) u90 90)⟩,⟨⟨Z938,Z6114,Z938,Z938⟩,Z1925,(R (R u126 (R Z3210 u125 125) 126) u128 128),Z4824⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5316 u26 26) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1205 u56 56),(R Z6690 u108 108),(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R (R u109 (R Z2342 u105 105) 109) u125 125),Z3620⟩,⟨⟨Z470,Z5436,Z470,Z470⟩,⟨(R u126 Z1541 126),(R Z6955 u108 108),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2635 u52 52),Z3837⟩,⟨⟨Z758,Z5732,Z758,Z758⟩,⟨Z1752,(R Z7547 u104 104),Z1752,Z1752⟩,(R u57 Z2945 57),Z4380⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z6309 u28 28),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,(R Z1972 u104 104),Z3352,Z4863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,Z6406,Z1088,Z1088⟩,(R u71 Z2022 71),Z3445⟩,⟨⟨(R u7 Z315 7),(R (R Z5345 u26 26) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1363 u28 28),(R Z6819 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R Z2426 u43 43),Z3690⟩,⟨⟨Z564,(R Z5493 u127 127),Z564,Z564⟩,⟨Z1606,Z7088,Z1606,Z1606⟩,(R u116 Z2706 116),Z3882⟩,⟨⟨(R u1 Z823 1),Z5974,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1808 107),(R (R Z7736 u28 28) u104 104),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u57 Z3022 57),(R (R Z4719 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5176 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1127,Z6498,Z1127,Z1127⟩,Z2162,Z3501⟩,⟨⟨(R u7 Z337 7),(R (R Z5367 u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1427,(R Z6865 u108 108),Z1427,Z1427⟩,Z2484,Z3756⟩,⟨⟨(R u109 Z644 109),Z5603,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1656 u128 128),(R Z7322 u28 28),(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R u62 Z2790 62),(R (R Z4191 u26 26) u90 90)⟩,⟨⟨Z909,Z6050,Z909,Z909⟩,Z1848,(R u62 (R u57 Z3125 57) 62),(R (R (R Z4795 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨Z166,Z5252,Z166,Z166⟩,⟨(R u71 Z1165 71),Z6590,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2258,Z3575⟩,⟨⟨(R u1 Z392 1),(R (R Z5403 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1481,Z6898,Z1481,Z1481⟩,Z2560,Z3792⟩,⟨⟨(R u7 Z720 7),(R Z5671 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1723,(R Z7491 u28 28),Z1723,Z1723⟩,(R (R Z2877 u117 117) u127 127),(R (R (R Z4299 u26 26) u90 90) u117 117)⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z6134,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,Z1940,(R Z3234 u64 64),Z4832⟩⟩,⟨⟨⟨Z247,(R (R Z5322 u26 26) u90 90),Z247,Z247⟩,⟨(R u120 Z1212 120),Z6734,(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2348,Z3642⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z5447,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1557,(R Z6988 u108 108),Z1557,Z1557⟩,(R u116 Z2643 116),Z3860⟩,⟨⟨(R u14 Z774 14),(R Z5746 u127 127),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1758,(R Z7584 u108 108),Z1758,Z1758⟩,(R u121 Z2949 121),Z4441⟩,⟨⟨Z1032,(R Z6330 u104 104),Z1032,Z1032⟩,(R Z1976 u104 104),Z3359,Z4883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26472 ok26472)
