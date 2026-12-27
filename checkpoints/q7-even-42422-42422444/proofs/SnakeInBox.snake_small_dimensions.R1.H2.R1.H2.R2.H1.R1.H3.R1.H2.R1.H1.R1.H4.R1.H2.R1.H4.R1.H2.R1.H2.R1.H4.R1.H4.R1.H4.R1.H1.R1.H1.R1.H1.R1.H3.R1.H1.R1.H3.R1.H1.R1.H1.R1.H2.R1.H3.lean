import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s33636 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15704342552) (lf 90117) (lf 90117)) (node (lf 130304007577741) (lf 17046683724) (lf 130304007577741) (lf 130304007577741)) (node (lf 103972048137830297584074776) (lf 134702523695130) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3227907) (lf 7674755349754201849888) (lf 3227907) (lf 3227907))) (node (node (lf 3288473613) (lf 123155772080156) (lf 3288473613) (lf 3288473613)) (node (lf 12886417590) (lf 1080963973643943990) (lf 12886417590) (lf 12886417590)) (node (lf 1013431976714764448) (lf 6272559594774731063308) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3309875) (lf 7674728331454972461094) (lf 3309875) (lf 3309875))) (node (node (lf 10537361555) (lf 128649974612008) (lf 10537361555) (lf 10537361555)) (node (lf 55531042086981) (lf 1144034160575987784) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307900137643) (lf 828750302298767380) (lf 130307900137643) (lf 130307900137643)) (node (lf 3375461) (lf 999913478834339920) (lf 3375461) (lf 3375461))) (node (node (lf 11476983971) (lf 1116987273641558060) (lf 11476983971) (lf 11476983971)) (node (lf 12396716473473078722576) (lf 139646433263702) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2023669) (lf 127555698081814) (lf 2023669) (lf 2023669)) (lf 15704342539))) (node (node (node (lf 1597603) (lf 131948912115736) (lf 1597603) (lf 1597603)) (node (lf 7449600047) (lf 16643981398) (lf 7449600047) (lf 7449600047)) (node (lf 122610245001371) (lf 1103489671985922086) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 828759099465662500) (lf 3195149) (lf 3195149))) (node (node (lf 10403094675) (lf 1008892084881113116) (lf 10403094675) (lf 10403094675)) (node (lf 368669) (lf 1053947873035092032) (lf 368669) (lf 368669)) (node (lf 15772442787) (lf 7969669056758351577100) (lf 15772442787) (lf 15772442787)) (node (lf 3211591) (lf 8781505956480817807402) (lf 3211591) (lf 3211591))) (node (node (lf 88521223397525) (lf 1053965465221333032) (lf 88521223397525) (lf 88521223397525)) (node (lf 1468229559387742274) (lf 1035944469373550668) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 69826572574827) (lf 936849887495585812) (lf 69826572574827) (lf 69826572574827)) (node (lf 3260783) (lf 7674755369545411149892) (lf 3260783) (lf 3260783))) (node (node (lf 30239321546787) (lf 1080958476085919788) (lf 30239321546787) (lf 30239321546787)) (node (lf 48933972254741) (lf 1053965465221365856) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147479) (lf 8781623039076013375510) (lf 8121147479) (lf 8121147479)) (lf 119852807847947))) (node (node (node (lf 13221666949) (lf 123151745466392) (lf 13221666949) (lf 13221666949)) (node (lf 16107577516) (lf 15704342628) (lf 16107577516) (lf 16107577516)) (node (lf 69825498701915) (lf 134703329247300) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227927) (lf 1044942876695887908) (lf 3227927) (lf 3227927))) (node (node (lf 954848892909928580) (lf 1116987273641295912) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362592289) (lf 9371900858127027437632) (lf 4362592289) (lf 4362592289)) (node (lf 135805726957799) (lf 1044928581433901068) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457357) (lf 8191237171017337569328) (lf 3457357) (lf 3457357))) (node (node (lf 2214846487) (lf 123156845821996) (lf 2214846487) (lf 2214846487)) (node (lf 12175328519691929477130) (lf 131948912345164) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 17114734831) (lf 8191291198819703324692) (lf 17114734831) (lf 17114734831)) (node (lf 3375481) (lf 1044953874094030918) (lf 3375481) (lf 3375481))) (node (node (lf 3288670247) (lf 12885491776) (lf 3288670247) (lf 3288670247)) (node (lf 9003002018649834406036) (lf 9372063010803357253738) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 25233924214) (lf 1044943975536443418) (lf 25233924214) (lf 25233924214)) (lf 1053965465221333003))) (node (node (node (lf 1155085) (lf 10469310492) (lf 1155085) (lf 1155085)) (node (lf 101717107957911) (lf 864791190724673590) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332689952801) (lf 1103496271203270726) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195173) (lf 7969759143044550311974) (lf 3195173) (lf 3195173))) (node (node (lf 1491095) (lf 100061329932328) (lf 1491095) (lf 1491095)) (node (lf 6644359235) (lf 136347495530568) (lf 6644359235) (lf 6644359235)) (node (lf 136355549880550) (lf 8191264172823892541452) (lf 136355549880550) (lf 136355549880550)) (node (lf 3539287) (lf 891820490707484740) (lf 3539287) (lf 3539287))) (node (node (lf 87045020344130017658339344) (lf 8043645201829859950636) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1958097) (lf 1080980466318475348) (lf 1958097) (lf 1958097)) (node (lf 132507191877809) (lf 828752501456273430) (lf 132507191877809) (lf 132507191877809)) (lf 10469212171)) (node (node (lf 3020251173) (lf 15033172040) (lf 3020251173) (lf 3020251173)) (node (lf 66526963769431) (lf 134702523645972) (lf 66526963769431) (lf 66526963769431)) (node (lf 69826438225983) (lf 7674638256163890004000) (lf 69826438225983) (lf 69826438225983)) (lf 11543085080)))) (node (node (node (node (lf 155659) (lf 105558888153112) (lf 155659) (lf 155659)) (node (lf 1062946280693907596) (lf 14227898452) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16644776148) (lf 1103473179177041956) (lf 16644776148) (lf 16644776148)) (node (lf 3326211) (lf 8191291205416773091360) (lf 3326211) (lf 3326211))) (node (node (lf 663569) (lf 131951865233436) (lf 663569) (lf 663569)) (node (lf 136352328261814) (lf 9150566945342316298294) (lf 136352328261814) (lf 136352328261814)) (node (lf 1859683) (lf 7231790286609372577804) (lf 1859683) (lf 1859683)) (node (lf 3244351) (lf 7969885243834116915238) (lf 3244351) (lf 3244351))) (node (node (lf 119857237680274) (lf 981901273039798312) (lf 119857237680274) (lf 119857237680274)) (node (lf 14228693186) (lf 136347495727176) (lf 14228693186) (lf 14228693186)) (node (lf 129207851638955) (lf 6493992585651732906004) (lf 129207851638955) (lf 129207851638955)) (node (lf 3506533) (lf 127557845844056) (lf 3506533) (lf 3506533))) (node (node (lf 8338730055520019054755) (lf 8634031084182186917932) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5839167571) (lf 1117021358502264918) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 7453367393773962166294) (lf 2023651) (lf 2023651)) (lf 100060390408203))) (node (node (node (lf 172037) (lf 5771984920) (lf 172037) (lf 172037)) (node (lf 35737416605737) (lf 126458467762266) (lf 35737416605737) (lf 35737416605737)) (node (lf 999920078253801626) (lf 134705745018918) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326221) (lf 1044931881579446308) (lf 3326221) (lf 3326221))) (node (node (lf 12013723795) (lf 8855446047466539712540) (lf 12013723795) (lf 12013723795)) (node (lf 69823216672815) (lf 1008911876090331200) (lf 69823216672815) (lf 69823216672815)) (node (lf 1603336999258325028) (lf 828752500785184780) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342663) (lf 7969903260431649685546) (lf 3342663) (lf 3342663))) (node (node (lf 121506572230805) (lf 1053968763756265512) (lf 121506572230805) (lf 121506572230805)) (node (lf 4899528773) (lf 1144030862041055308) (lf 4899528773) (lf 4899528773)) (node (lf 69826438324327) (lf 1044939577087213588) (lf 69826438324327) (lf 69826438324327)) (node (lf 3375473) (lf 8191291225207982391364) (lf 3375473) (lf 3375473))) (node (node (lf 10847144907794660253730) (lf 12214403126) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 1531272257522401300) (lf 8855473106447699329120) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8523800631) (lf 828753601236353050) (lf 8523800631) (lf 8523800631)) (lf 131948912148491))) (node (node (node (lf 4899282949) (lf 136347495612440) (lf 4899282949) (lf 4899282949)) (node (lf 1466419) (lf 128658296356966) (lf 1466419) (lf 1466419)) (node (lf 69825498701855) (lf 134704671424600) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522841) (lf 1044943976207532068) (lf 3522841) (lf 3522841))) (node (node (lf 116558702747780) (lf 589864) (lf 116558702747780) (lf 116558702747780)) (node (lf 106115691389105) (lf 8486511185782886891584) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805324288167) (lf 882806691430170636) (lf 135805324288167) (lf 135805324288167)) (node (lf 3244369) (lf 7969903263730184568880) (lf 3244369) (lf 3244369))) (node (node (lf 4228112411) (lf 131952938975276) (lf 4228112411) (lf 4228112411)) (node (lf 128657491845314) (lf 1080992560946430028) (lf 128657491845314) (lf 128657491845314)) (node (lf 17114718439) (lf 7969687076654419230742) (lf 17114718439) (lf 17114718439)) (node (lf 3473785) (lf 8191327257303536304202) (lf 3473785) (lf 3473785))) (node (node (lf 10994466657705893576714) (lf 119859653066816) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 52232775721031) (lf 1103478675124649996) (lf 52232775721031) (lf 52232775721031)) (node (lf 136905775456441) (lf 6493992592248802672672) (lf 136905775456441) (lf 136905775456441)) (lf 131948912345099))) (node (node (node (lf 81000834017446539126980612) (lf 1116978477548240924) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135802102669479) (lf 1008906378532159542) (lf 135802102669479) (lf 135802102669479)) (node (lf 1585320401457250336) (lf 1103496271471706186) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260711) (lf 1044931881713664038) (lf 3260711) (lf 3260711))) (node (node (lf 2214797335) (lf 1144014369366392872) (lf 2214797335) (lf 2214797335)) (node (lf 15235326147) (lf 1080980466318344264) (lf 15235326147) (lf 15235326147)) (node (lf 16644964585) (lf 1044957168736649228) (lf 16644964585) (lf 16644964585)) (node (lf 3391835) (lf 999906881764573252) (lf 3391835) (lf 3391835))) (node (node (lf 15033704604) (lf 94563771940908) (lf 15033704604) (lf 15033704604)) (node (lf 1827015) (lf 119853479051350) (lf 1827015) (lf 1827015)) (node (lf 132506789224625) (lf 6494001593950499291158) (lf 132506789224625) (lf 132506789224625)) (lf 11543085067)) (node (node (lf 26941055082509) (lf 16107044936) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526426882073) (lf 1103496267847827476) (lf 66526426882073) (lf 66526426882073)) (node (lf 1720444884026638398) (lf 891813892027105312) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 94563771711512)))) (node (node (node (node (lf 548883) (lf 1144019866924613656) (lf 548883) (lf 548883)) (node (lf 3288719399) (lf 136353669906516) (lf 3288719399) (lf 3288719399)) (node (lf 52232909840411) (lf 1103490771363348516) (lf 52232909840411) (lf 52232909840411)) (node (lf 3383707) (lf 1071984265401319456) (lf 3383707) (lf 3383707))) (node (node (lf 1204243) (lf 864776896133988380) (lf 1204243) (lf 1204243)) (node (lf 12819194011) (lf 9371981917422762115126) (lf 12819194011) (lf 12819194011)) (node (lf 6778806307) (lf 7969660049559096819724) (lf 6778806307) (lf 6778806307)) (node (lf 3506497) (lf 1044949473899970598) (lf 3506497) (lf 3506497))) (node (node (lf 15944730714125) (lf 123151745466408) (lf 15944730714125) (lf 15944730714125)) (node (lf 116561454579844) (lf 1144040757645852744) (lf 116561454579844) (lf 116561454579844)) (node (lf 1062978719843958954) (lf 7969741118750436147220) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3457383) (lf 7969876249829001691198) (lf 3457383) (lf 3457383))) (node (node (lf 10773096719422698307588) (lf 1053936877918928940) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 6107586579) (lf 8486511200076538052698) (lf 6107586579) (lf 6107586579)) (node (lf 1859763) (lf 7969885235038023893014) (lf 1859763) (lf 1859763)) (lf 1080963973643681803))) (node (node (node (lf 2483134469) (lf 131948912148504) (lf 2483134469) (lf 2483134469)) (node (lf 62125695639569) (lf 139652607492186) (lf 62125695639569) (lf 62125695639569)) (node (lf 14832853205) (lf 1103496269324222506) (lf 14832853205) (lf 14832853205)) (node (lf 3260687) (lf 972878685588357156) (lf 3260687) (lf 3260687))) (node (node (lf 7748434236364146507923) (lf 11543085096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 96114251527134608588390430) (lf 1116998268757835840) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 61029808365639) (lf 828753600296828940) (lf 61029808365639) (lf 61029808365639)) (node (lf 3162443) (lf 891813893100847152) (lf 3162443) (lf 3162443))) (node (node (lf 121506840682637) (lf 1144046255204073512) (lf 121506840682637) (lf 121506840682637)) (node (lf 5436416069) (lf 131948912230476) (lf 5436416069) (lf 5436416069)) (node (lf 13503584177088541573166) (lf 7969876226739257507860) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3482023) (lf 8781623064364780814404) (lf 3482023) (lf 3482023))) (node (node (lf 127005875298467) (lf 119858981978166) (lf 127005875298467) (lf 127005875298467)) (node (lf 121510330785989) (lf 9150666047623862812768) (lf 121510330785989) (lf 121510330785989)) (node (lf 17114800375) (lf 882806692369694746) (lf 17114800375) (lf 17114800375)) (lf 6711590923))) (node (node (node (lf 1188972293469110276) (lf 123152013983768) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 12282388643) (lf 136355146301546) (lf 12282388643) (lf 12282388643)) (node (lf 15101321435) (lf 134705745215550) (lf 15101321435) (lf 15101321435)) (node (lf 3277083) (lf 1044949473765752868) (lf 3277083) (lf 3277083))) (node (node (lf 47832446984211) (lf 14630469672) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115624272048) (lf 1053947873035321408) (lf 106115624272048) (lf 106115624272048)) (node (lf 135805189808295) (lf 127555697999884) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391829) (lf 1044949474571059248) (lf 3391829) (lf 3391829))) (node (node (lf 6375858207) (lf 819749695282135084) (lf 6375858207) (lf 6375858207)) (node (lf 44535388872717) (lf 1144046255204073548) (lf 44535388872717) (lf 44535388872717)) (node (lf 202317723713616) (lf 6493974572352735019030) (lf 202317723713616) (lf 202317723713616)) (node (lf 3416479) (lf 1044953874765119568) (lf 3416479) (lf 3416479))) (node (node (lf 129204227498147) (lf 128655746220096) (lf 129204227498147) (lf 129204227498147)) (node (lf 103367511432038939215151174) (lf 1103492968776024076) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1121531563521933496) (lf 8191093047033168429088) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 10469212184))) (node (node (node (lf 11544002701) (lf 774704904525938716) (lf 11544002701) (lf 11544002701)) (node (lf 135802505322647) (lf 1144014369366540342) (lf 135802505322647) (lf 135802505322647)) (node (lf 123710025179345) (lf 1103512764549021776) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195179) (lf 909828290939273254) (lf 3195179) (lf 3195179))) (node (node (lf 5972893717) (lf 1053947873035026472) (lf 5972893717) (lf 5972893717)) (node (lf 15235375299) (lf 123151745466440) (lf 15235375299) (lf 15235375299)) (node (lf 58830516477995) (lf 6272568606372032331796) (lf 58830516477995) (lf 58830516477995)) (node (lf 3318163) (lf 936857586492899398) (lf 3318163) (lf 3318163))) (node (node (lf 1335331) (lf 1080958476085690412) (lf 1335331) (lf 1335331)) (node (lf 1712209) (lf 1117012562409111638) (lf 1712209) (lf 1712209)) (node (lf 1085498367650955440) (lf 7969786155846221561878) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 12885426187)) (node (node (lf 97318390292645) (lf 704588) (lf 97318390292645) (lf 97318390292645)) (node (lf 66526426865737) (lf 1103473178237517846) (lf 66526426865737) (lf 66526426865737)) (node (lf 140204243271902) (lf 127555698163744) (lf 140204243271902) (lf 140204243271902)) (lf 589848)))) (node (node (node (node (lf 1335429) (lf 123151745351704) (lf 1335429) (lf 1335429)) (node (lf 4228243499) (lf 819286) (lf 4228243499) (lf 4228243499)) (node (lf 1558295504352788506) (lf 1103512761596231716) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260681) (lf 8191102056431446442020) (lf 3260681) (lf 3260681))) (node (node (lf 5570207763) (lf 9371810766343270563868) (lf 5570207763) (lf 5570207763)) (node (lf 12752076954) (lf 105558217130048) (lf 12752076954) (lf 12752076954)) (node (lf 15772475619) (lf 5903633720499123699724) (lf 15772475619) (lf 15772475619)) (node (lf 3195205) (lf 7969786166841337839658) (lf 3195205) (lf 3195205))) (node (node (lf 2214830101) (lf 136347495612456) (lf 2214830101) (lf 2214830101)) (node (lf 56630687883331) (lf 1117024657037197384) (lf 56630687883331) (lf 56630687883331)) (node (lf 16175177901) (lf 1044931880505704468) (lf 16175177901) (lf 16175177901)) (node (lf 3457387) (lf 7674737355146901635140) (lf 3457387) (lf 3457387))) (node (node (lf 11074289796) (lf 9371927868729675431980) (lf 11074289796) (lf 11074289796)) (node (lf 14698569923) (lf 9371981937213971415130) (lf 14698569923) (lf 14698569923)) (node (lf 2007253) (lf 8191264178321450680342) (lf 2007253) (lf 2007253)) (lf 1008911876090232843))) (node (node (node (lf 10000375941) (lf 1035944469373550616) (lf 10000375941) (lf 10000375941)) (node (lf 91882494649641645491159056) (lf 131956428636256) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14832803997) (lf 1103490772168654896) (lf 14832803997) (lf 14832803997)) (node (lf 3227925) (lf 7674701308757696561188) (lf 3227925) (lf 3227925))) (node (node (lf 83418980732527781374738436) (lf 1008900880973791272) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 17114325175) (lf 8486457142587358347328) (lf 17114325175) (lf 17114325175)) (node (lf 13208400238163494748198) (lf 7453250294686092181516) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3342667) (lf 7969849220534656024624) (lf 3342667) (lf 3342667))) (node (node (lf 990879889489084556) (lf 11543347244) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1663051) (lf 1053965465221333068) (lf 1663051) (lf 1663051)) (node (lf 140203907735787) (lf 7969885233938512265236) (lf 140203907735787) (lf 140203907735787)) (node (lf 3391859) (lf 7969930297422576746566) (lf 3391859) (lf 3391859))) (node (node (lf 15436529831) (lf 128655075131446) (lf 15436529831) (lf 15436529831)) (node (lf 121510599237781) (lf 1117024657037197412) (lf 121510599237781) (lf 121510599237781)) (node (lf 17114783927) (lf 127555698114586) (lf 17114783927) (lf 17114783927)) (lf 1008926169741606923))) (node (node (node (lf 106507) (lf 1053968763756265496) (lf 106507) (lf 106507)) (node (lf 1499191) (lf 139654620758136) (lf 1499191) (lf 1499191)) (node (lf 139653010940122) (lf 1103496271069052996) (lf 139653010940122) (lf 139653010940122)) (node (lf 3178785) (lf 1044957170347261988) (lf 3178785) (lf 3178785))) (node (node (lf 10256777044239291965458) (lf 15704342568) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1597507) (lf 119852807848008) (lf 1597507) (lf 1597507)) (node (lf 9076843046387410583718) (lf 7969885229540465754124) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359063) (lf 891817192172601406) (lf 3359063) (lf 3359063))) (node (node (lf 53328528777241) (lf 864785691287486508) (lf 53328528777241) (lf 53328528777241)) (node (lf 1495239061920055308) (lf 1117009263874195540) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507192107217) (lf 1044923084546768918) (lf 132507192107217) (lf 132507192107217)) (node (lf 3441023) (lf 1044957173836922968) (lf 3441023) (lf 3441023))) (node (node (lf 1417261) (lf 622664) (lf 1417261) (lf 1417261)) (node (lf 48934106603593) (lf 1103512759985618956) (lf 48934106603593) (lf 48934106603593)) (node (lf 2007261) (lf 828753601639006240) (lf 2007261) (lf 2007261)) (lf 1144000075715018776))) (node (node (node (lf 385055) (lf 10469605404) (lf 385055) (lf 385055)) (node (lf 9076626847213796245654) (lf 981884780365398070) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709890961569) (lf 5682263784414951669772) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178801) (lf 127555698212902) (lf 3178801) (lf 3178801))) (node (node (lf 50029859676187) (lf 116553870311464) (lf 50029859676187) (lf 50029859676187)) (node (lf 55531042021443) (lf 139646433149000) (lf 55531042021443) (lf 55531042021443)) (node (lf 1630361895557480490) (lf 7674521155976508391444) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3440993) (lf 936859785516154954) (lf 3440993) (lf 3440993))) (node (node (lf 11208532131) (lf 1008900880974053420) (lf 11208532131) (lf 11208532131)) (node (lf 62128917192777) (lf 1117015860944044118) (lf 62128917192777) (lf 62128917192777)) (node (lf 811091) (lf 909828289865531414) (lf 811091) (lf 811091)) (lf 704523)) (node (node (lf 130303739125925) (lf 15435874380) (lf 130303739125925) (lf 130303739125925)) (node (lf 53332287234073) (lf 1103490770423824406) (lf 53332287234073) (lf 53332287234073)) (node (lf 1148553160883421374) (lf 7969876233336327274528) (lf 1148553160883421374) (lf 1148553160883421374)) (lf 14630469656))))) (node (node (node (node (node (lf 155653) (lf 16107044888) (lf 155653) (lf 155653)) (node (lf 130303739076749) (lf 14227783764) (lf 130303739076749) (lf 130303739076749)) (node (lf 136904298930389) (lf 1103472079396962336) (lf 136904298930389) (lf 136904298930389)) (node (lf 3252619) (lf 7969903254934091546656) (lf 3252619) (lf 3252619))) (node (node (lf 5435957261) (lf 10469802012) (lf 5435957261) (lf 5435957261)) (node (lf 136352328261814) (lf 1116992771199778870) (lf 136352328261814) (lf 136352328261814)) (node (lf 1013431976714698912) (lf 6493920523659648335884) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3359031) (lf 7969876236634862157862) (lf 3359031) (lf 3359031))) (node (node (lf 120407060603027) (lf 131948912148520) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042021381) (lf 1053965465221333064) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407411962059) (lf 7674566191972782178324) (lf 131407411962059) (lf 131407411962059)) (node (lf 3391845) (lf 127557308973136) (lf 3391845) (lf 3391845))) (node (node (lf 12013854883) (lf 1144008871808434220) (lf 12013854883) (lf 12013854883)) (node (lf 16175079633) (lf 1080990361923141718) (lf 16175079633) (lf 16175079633)) (node (lf 2007267) (lf 1071957876451164182) (lf 2007267) (lf 2007267)) (lf 16107044875))) (node (node (node (lf 106663500726404) (lf 136347495497752) (lf 106663500726404) (lf 106663500726404)) (node (lf 1450033) (lf 17046683734) (lf 1450033) (lf 1450033)) (node (lf 120410684874907) (lf 1103492970520854566) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244301) (lf 7231916400593078714404) (lf 3244301) (lf 3244301))) (node (node (lf 12013707411) (lf 85768618557468) (lf 12013707411) (lf 12013707411)) (node (lf 173727132516380) (lf 1116998268757803072) (lf 173727132516380) (lf 173727132516380)) (node (lf 1053968771877191842) (lf 7453178237092054122508) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3227975) (lf 7453367404769078444074) (lf 3227975) (lf 3227975))) (node (node (lf 88521223397517) (lf 1117015860944044072) (lf 88521223397517) (lf 88521223397517)) (node (lf 15436669122) (lf 1053958868151468108) (lf 15436669122) (lf 15436669122)) (node (lf 69826572574823) (lf 972878684514615316) (lf 69826572574823) (lf 69826572574823)) (node (lf 3285391) (lf 7969903274725300846660) (lf 3285391) (lf 3285391))) (node (node (lf 56627600613411) (lf 1116987273641754668) (lf 56627600613411) (lf 56627600613411)) (node (lf 1531272257522516036) (lf 1080987063388242016) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8121147447) (lf 7453205266386399789082) (lf 8121147447) (lf 8121147447)) (lf 123151745384459))) (node (node (node (lf 13221798021) (lf 6711590936) (lf 13221798021) (lf 13221798021)) (node (lf 131954281685164) (lf 16107044964) (lf 131954281685164) (lf 131954281685164)) (node (lf 53332690034719) (lf 134703463465030) (lf 53332690034719) (lf 53332690034719)) (node (lf 3277079) (lf 7674737337554715590692) (lf 3277079) (lf 3277079))) (node (node (lf 116558702747794) (lf 1144008871808172072) (lf 116558702747794) (lf 116558702747794)) (node (lf 35738356162593) (lf 105559827857472) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407277777095) (lf 8781415867995595816972) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490125) (lf 1044942877501194288) (lf 3490125) (lf 3490125))) (node (node (lf 4228128799) (lf 11543543852) (lf 4228128799) (lf 4228128799)) (node (lf 12175328519691862294538) (lf 136347495727180) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 140203773485287) (lf 1044949472692011028) (lf 140203773485287) (lf 140203773485287)) (node (lf 3408249) (lf 1044957172628963398) (lf 3408249) (lf 3408249))) (node (node (lf 3288670245) (lf 12885524544) (lf 3288670245) (lf 3288670245)) (node (lf 9002984002601856041108) (lf 1103463281961631756) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 206716307161176) (lf 1044949473094664218) (lf 206716307161176) (lf 206716307161176)) (lf 1080987063388209163))) (node (node (node (lf 42334217805837) (lf 864776894657396764) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015777091751) (lf 9371810780636921724982) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287299617) (lf 1103500669249847366) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162407) (lf 828759099599880230) (lf 3162407) (lf 3162407))) (node (node (lf 12215050386) (lf 1008906378532012072) (lf 12215050386) (lf 12215050386)) (node (lf 13356277955) (lf 139646433067080) (lf 13356277955) (lf 13356277955)) (node (lf 136355549880550) (lf 8781559983183671934988) (lf 136355549880550) (lf 136355549880550)) (node (lf 3178841) (lf 909834889216999492) (lf 3178841) (lf 3178841))) (node (node (lf 87046200935750735069642768) (lf 8265006130714777223212) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1663175) (lf 1117009263874310228) (lf 1663175) (lf 1663175)) (node (lf 132507057856721) (lf 7969732112650693017622) (lf 132507057856721) (lf 132507057856721)) (lf 954848888546885643)) (node (node (lf 24741897609229) (lf 819272) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332287348761) (lf 1103486372243030036) (lf 53332287348761) (lf 53332287348761)) (node (lf 1720444884563640414) (lf 7969786161343779700768) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 864785690750451736)))) (node (node (node (node (lf 286731) (lf 105559827677208) (lf 286731) (lf 286731)) (node (lf 1062944631225090188) (lf 126458065109076) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16644833497) (lf 1103478676735262756) (lf 16644833497) (lf 16644833497)) (node (lf 3350935) (lf 1044949473497317408) (lf 3350935) (lf 3350935))) (node (node (lf 3288604689) (lf 136349911810076) (lf 3288604689) (lf 3288604689)) (node (lf 16644571321) (lf 8855446061760190873654) (lf 16644571321) (lf 16644571321)) (node (lf 6913040483) (lf 7305577262904345001996) (lf 6913040483) (lf 6913040483)) (node (lf 3277119) (lf 8191264187117543702566) (lf 3277119) (lf 3277119))) (node (node (lf 1286173) (lf 116554944118824) (lf 1286173) (lf 1286173)) (node (lf 116561454579844) (lf 139646433263688) (lf 116561454579844) (lf 116561454579844)) (node (lf 1071986469458690250) (lf 1044925283435839508) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3359079) (lf 1071975470918910040) (lf 3359079) (lf 3359079))) (node (node (lf 1351717) (lf 8855392013067104190508) (lf 1351717) (lf 1351717)) (node (lf 6107603027) (lf 1144046255204073558) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 7674728322658879438870) (lf 2023635) (lf 2023635)) (lf 100060658843659))) (node (node (node (lf 303109) (lf 123151745384472) (lf 303109) (lf 303109)) (node (lf 62125695672361) (lf 128657491050586) (lf 62125695672361) (lf 62125695672361)) (node (lf 990912328639266970) (lf 1103512761730449446) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162383) (lf 882806693040783396) (lf 3162383) (lf 3162383))) (node (node (lf 14161207443) (lf 9371954881531346681884) (lf 14161207443) (lf 14161207443)) (node (lf 69823216672799) (lf 105559827775552) (lf 69823216672799) (lf 69823216672799)) (node (lf 1603336999258325028) (lf 7231862344203410636812) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408201) (lf 8781623050071129653290) (lf 3408201) (lf 3408201))) (node (node (lf 121506572230797) (lf 1080990361923141672) (lf 121506572230797) (lf 121506572230797)) (node (lf 48933703852103) (lf 123151745466444) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030076833839) (lf 7305793440084505690132) (lf 61030076833839) (lf 61030076833839)) (node (lf 3408241) (lf 1044949475913236548) (lf 3408241) (lf 3408241))) (node (node (lf 10847144912192706764834) (lf 12214435894) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 121510599237843) (lf 9150621011627589025888) (lf 121510599237843) (lf 121510599237843)) (node (lf 7986798679) (lf 7453250302382673575962) (lf 7986798679) (lf 7986798679)) (lf 139646433067019))) (node (node (node (lf 4899151889) (lf 139646433148952) (lf 4899151889) (lf 4899151889)) (node (lf 3691405347) (lf 131956831289446) (lf 3691405347) (lf 3691405347)) (node (lf 69825364451415) (lf 134705074077790) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162395) (lf 7969903257133114802212) (lf 3162395) (lf 3162395))) (node (node (lf 1237015) (lf 622632) (lf 1237015) (lf 1237015)) (node (lf 106115691389089) (lf 8855446067257749012544) (lf 106115691389089) (lf 106115691389089)) (node (lf 128108608413863) (lf 891813890684928012) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293521) (lf 8191264192615101841456) (lf 3293521) (lf 3293521))) (node (node (lf 6375596059) (lf 136350985551916) (lf 6375596059) (lf 6375596059)) (node (lf 44535388921925) (lf 1117021358502264908) (lf 44535388921925) (lf 44535388921925)) (node (lf 1144046262788374758) (lf 8191048005539336503318) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3506553) (lf 1044953874362466378) (lf 3506553) (lf 3506553))) (node (node (lf 90068884478223274941366282) (lf 123158187999296) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 52232775720983) (lf 134702523580428) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905775325369) (lf 828752502127362080) (lf 136905775325369) (lf 136905775325369)) (lf 1080992560946429963))) (node (node (node (lf 95118293049477) (lf 94568469331996) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015642841255) (lf 1035927976699035702) (lf 105015642841255) (lf 105015642841255)) (node (lf 12986944728738332016672) (lf 1103500669920936016) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3309863) (lf 855785095410728998) (lf 3309863) (lf 3309863))) (node (node (lf 48930482233367) (lf 105558888153128) (lf 48930482233367) (lf 48930482233367)) (node (lf 14161600707) (lf 1117009263874179144) (lf 14161600707) (lf 14161600707)) (node (lf 1925227) (lf 8781650055176219508748) (lf 1925227) (lf 1925227)) (node (lf 3440987) (lf 127556503666756) (lf 3440987) (lf 3440987))) (node (node (lf 123158188531868) (lf 981879282807144492) (lf 123158188531868) (lf 123158188531868)) (node (lf 1958087) (lf 1035947767908483158) (lf 1958087) (lf 1958087)) (node (lf 1085498367919587536) (lf 828753600967917590) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 954857684640038923)) (node (node (lf 3288702989) (lf 16643981384) (lf 3288702989) (lf 3288702989)) (node (lf 53332287332425) (lf 1103503964429336596) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310388927) (lf 936849888300892192) (lf 140204310388927) (lf 140204310388927)) (lf 1080958476085461016)))) (node (node (node (node (lf 548899) (lf 5100863512) (lf 548899) (lf 548899)) (node (lf 4228259887) (lf 139652204838996) (lf 4228259887) (lf 4228259887)) (node (lf 1558297154224275530) (lf 1103496268921569316) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178761) (lf 828753601907441700) (lf 3178761) (lf 3178761))) (node (node (lf 1543675923) (lf 864776897073512476) (lf 1543675923) (lf 1543675923)) (node (lf 12013887643) (lf 9150639002936354357302) (lf 12013887643) (lf 12013887643)) (node (lf 7181492323) (lf 8191020978444014092300) (lf 7181492323) (lf 7181492323)) (node (lf 3522881) (lf 8781623047872106397734) (lf 3522881) (lf 3522881))) (node (node (lf 1946378261) (lf 126450683002920) (lf 1946378261) (lf 1946378261)) (node (lf 14228693124) (lf 1080992560946430024) (lf 14228693124) (lf 14228693124)) (node (lf 1071985919098699946) (lf 7969759133148945661972) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3359083) (lf 1044942878440718398) (lf 3359083) (lf 3359083))) (node (node (lf 94569074278532) (lf 1080958476085805100) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698586323) (lf 9150593986731289870426) (lf 14698586323) (lf 14698586323)) (node (lf 1728691) (lf 1044943975268007958) (lf 1728691) (lf 1728691)) (lf 105558217064459))) (node (node (node (lf 4630618117) (lf 116554004594712) (lf 4630618117) (lf 4630618117)) (node (lf 91880723694654925561987088) (lf 15033204832) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14832853149) (lf 134705745051690) (lf 14832853149) (lf 14832853149)) (node (lf 3293455) (lf 127555698196516) (lf 3293455) (lf 3293455))) (node (node (lf 1220629) (lf 94563100622888) (lf 1220629) (lf 1220629)) (node (lf 12953575607) (lf 1144019866924712000) (lf 12953575607) (lf 12953575607)) (node (lf 61029808136231) (lf 8191102043237306908684) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195211) (lf 972878686393663536) (lf 3195211) (lf 3195211))) (node (node (lf 121506572181645) (lf 100067101294636) (lf 121506572181645) (lf 121506572181645)) (node (lf 5973286981) (lf 139646433149004) (lf 5973286981) (lf 5973286981)) (node (lf 13503584177088541540398) (lf 8191237155624174780436) (lf 13503584177088541540398) (lf 13503584177088541540398)) (node (lf 3506545) (lf 1044957172494745668) (lf 3506545) (lf 3506545))) (node (node (lf 12215181474) (lf 123157516910646) (lf 12215181474) (lf 12215181474)) (node (lf 121510330785941) (lf 9372063005305799114848) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130791) (lf 891813891624452122) (lf 16712130791) (lf 16712130791)) (lf 128649974693899))) (node (node (node (lf 1188989885655154692) (lf 1035951066443415576) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 12282388627) (lf 139653681234026) (lf 12282388627) (lf 12282388627)) (node (lf 140202833862875) (lf 1103512763341062206) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293467) (lf 8781587017975575740452) (lf 3293467) (lf 3293467))) (node (node (lf 10256632915856673923090) (lf 15033172008) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 106115624272032) (lf 1080969471202197568) (lf 106115624272032) (lf 106115624272032)) (node (lf 9076870068535266394310) (lf 7453340366678639755276) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424597) (lf 8191327243009885143088) (lf 3424597) (lf 3424597))) (node (node (lf 1318945) (lf 7822239236948668891180) (lf 1318945) (lf 1318945)) (node (lf 1495239061920104516) (lf 1008922871206690900) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 202317723713584) (lf 828750302432985110) (lf 202317723713584) (lf 202317723713584)) (node (lf 3359103) (lf 1044957173300052048) (lf 3359103) (lf 3359103))) (node (node (lf 15772000427) (lf 131954281152576) (lf 15772000427) (lf 15772000427)) (node (lf 103367511432038939215151126) (lf 1103496267310956556) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1121531563521802424) (lf 1044925284241145888) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 85767678558232))) (node (node (node (lf 253969) (lf 100066027552796) (lf 253969) (lf 253969)) (node (lf 7010591510958326464662) (lf 1008906378532192310) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025179297) (lf 134705745428568) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244331) (lf 936849888703545382) (lf 3244331) (lf 3244331))) (node (node (lf 5972959257) (lf 1144019866924613672) (lf 5972959257) (lf 5972959257)) (node (lf 8338874188302428700867) (lf 6711590984) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630363545429098570) (lf 828744804740546580) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3342687) (lf 972886383511928902) (lf 3342687) (lf 3342687))) (node (node (lf 2617548835) (lf 1144008871808401452) (lf 2617548835) (lf 2617548835)) (node (lf 53331750395977) (lf 123152013983830) (lf 53331750395977) (lf 53331750395977)) (node (lf 1085497268139327664) (lf 855785094336987158) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 589835)) (node (node (lf 97318390292621) (lf 14630469708) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972287513) (lf 1103478675795738646) (lf 48933972287513) (lf 48933972287513)) (node (lf 140204243271870) (lf 1071957877122252832) (lf 140204243271870) (lf 140204243271870)) (lf 622616)))) (node (node (node (node (lf 1597573) (lf 6711476248) (lf 1597573) (lf 1597573)) (node (lf 7449468971) (lf 15435874390) (lf 7449468971) (lf 7449468971)) (node (lf 122610379350171) (lf 1103475378334548006) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293449) (lf 1044926384021225508) (lf 3293449) (lf 3293449))) (node (node (lf 1812127763) (lf 1053928081825824796) (lf 1812127763) (lf 1812127763)) (node (lf 11946770586) (lf 954868679756546112) (lf 11946770586) (lf 11946770586)) (node (lf 15504007363) (lf 7231799293808627335180) (lf 15504007363) (lf 15504007363)) (node (lf 3227973) (lf 1044931881982099498) (lf 3227973) (lf 3227973))) (node (node (lf 2214830093) (lf 1035947767908483112) (lf 2214830093) (lf 2214830093)) (node (lf 1468220762355195970) (lf 1144046255204073544) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 131957302050988) (lf 855785094202769428) (lf 131957302050988) (lf 131957302050988)) (node (lf 3506539) (lf 7969885260326791331908) (lf 3506539) (lf 3506539))) (node (node (lf 94569074278532) (lf 1008900881242652716) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698569875) (lf 8855491117547673960538) (lf 14698569875) (lf 14698569875)) (node (lf 2023543) (lf 7969930271034297679894) (lf 2023543) (lf 2023543)) (lf 1053947873035026443))) (node (node (node (lf 11074117765) (lf 1053958868151468056) (lf 11074117765) (lf 11074117765)) (node (lf 91882494649641645356941328) (lf 136354475212896) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1008927827197329564) (lf 1103496269726875696) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3277077) (lf 8191210142822503530532) (lf 3277077) (lf 3277077))) (node (node (lf 117108525670547) (lf 94564711235624) (lf 117108525670547) (lf 117108525670547)) (node (lf 139650863194294) (lf 8634031095177303195712) (lf 139650863194294) (lf 139650863194294)) (node (lf 131407277777123) (lf 7674611223571009454092) (lf 131407277777123) (lf 131407277777123)) (node (lf 3375437) (lf 7305793455477668479024) (lf 3375437) (lf 3375437))) (node (node (lf 990878240020267148) (lf 116559775957036) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 58829979623499) (lf 1080987063388209228) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194347) (lf 7674755343157132083220) (lf 16175194347) (lf 16175194347)) (node (lf 3424627) (lf 8191291226307494019142) (lf 3424627) (lf 3424627))) (node (node (lf 126456052375714) (lf 131953610063926) (lf 126456052375714) (lf 126456052375714)) (node (lf 119311307415701) (lf 1144046255204073572) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781943) (lf 8191210137324945391642) (lf 16577781943) (lf 16577781943)) (lf 1053962166686400523))) (node (node (node (lf 221195) (lf 1144040757645852696) (lf 221195) (lf 221195)) (node (lf 34638307581975) (lf 864791188845625398) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843297) (lf 1103500669115629636) (lf 1843297) (lf 1843297)) (node (lf 3211553) (lf 8781650068370359042084) (lf 3211553) (lf 3211553))) (node (node (lf 12215050386) (lf 16107044904) (lf 12215050386) (lf 12215050386)) (node (lf 4765294659) (lf 123151745384520) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266164902) (lf 8191246158425383026700) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408215) (lf 972881985465417790) (lf 3408215) (lf 3408215))) (node (node (lf 53330676293661) (lf 864785691555921964) (lf 53330676293661) (lf 53330676293661)) (node (lf 1712331) (lf 9150566961834990714964) (lf 1712331) (lf 1712331)) (node (lf 132507192107185) (lf 8781370837496880168982) (lf 132507192107185) (lf 132507192107185)) (node (lf 3473791) (lf 1071984269562069086) (lf 3473791) (lf 3473791))) (node (node (lf 26941055131685) (lf 14227767368) (lf 26941055131685) (lf 26941055131685)) (node (lf 66526426882133) (lf 1103472078591655956) (lf 66526426882133) (lf 66526426882133)) (node (lf 1941725) (lf 7674593220167616217120) (lf 1941725) (lf 1941725)) (lf 327704))) (node (node (node (lf 1215997190170869770) (lf 116558702215196) (lf 1215997190170869770) (lf 1215997190170869770)) (node (lf 9076653869361651826838) (lf 1008906378532274230) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709890896033) (lf 5903624713299868942348) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211569) (lf 1071957877524906022) (lf 3211569) (lf 3211569))) (node (node (lf 10404098780955983101962) (lf 5771984936) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 46734412161093) (lf 1008926169741606984) (lf 46734412161093) (lf 46734412161093)) (node (lf 13355938164155175485482) (lf 7969669061156398088212) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3473761) (lf 972888582535184458) (lf 3473761) (lf 3473761))) (node (node (lf 11476967587) (lf 94564711497772) (lf 11476967587) (lf 11476967587)) (node (lf 12396644407632368042000) (lf 1144037459110920278) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 811059) (lf 936849887629803542) (lf 811059) (lf 811059)) (lf 14630469643)) (node (node (lf 130303739125901) (lf 15704342604) (lf 130303739125901) (lf 130303739125901)) (node (lf 66526963769369) (lf 1103496267982045206) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162371) (lf 1044942876427452448) (lf 3162371) (lf 3162371)) (lf 15033171992))))) (node (node (node (node (node (lf 286725) (lf 16643981336) (lf 286725) (lf 286725)) (node (lf 792728653582860428) (lf 119860995244116) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 136354476007636) (lf 134702523744288) (lf 136354476007636) (lf 136354476007636)) (node (lf 3260675) (lf 8191264183819008819232) (lf 3260675) (lf 3260675))) (node (node (lf 270353) (lf 126454307012636) (lf 270353) (lf 270353)) (node (lf 136352328261814) (lf 981884781036519478) (lf 136352328261814) (lf 136352328261814)) (node (lf 1013431976446263456) (lf 828743704692031500) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3424567) (lf 8191237165519779430438) (lf 3424567) (lf 3424567))) (node (node (lf 14698127515) (lf 136347495530536) (lf 14698127515) (lf 14698127515)) (node (lf 97926090784102505085681668) (lf 1117015860944044104) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407411962027) (lf 7969714097152671875092) (lf 131407411962027) (lf 131407411962027)) (node (lf 3424613) (lf 1071971072872398928) (lf 3424613) (lf 3424613))) (node (node (lf 15235080355) (lf 954857684774584364) (lf 15235080355) (lf 15235080355)) (node (lf 16107962577) (lf 1144040757645852758) (lf 16107962577) (lf 16107962577)) (node (lf 2007251) (lf 7969849206241004863510) (lf 2007251) (lf 2007251)) (lf 16643981323))) (node (node (node (lf 1089541) (lf 139646433034264) (lf 1089541) (lf 1089541)) (node (lf 35737416622121) (lf 123159932829786) (lf 35737416622121) (lf 35737416622121)) (node (lf 999920078253867210) (lf 1103496269055787046) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260685) (lf 7305703376888051138596) (lf 3260685) (lf 3260685))) (node (node (lf 14161191059) (lf 981870487385358364) (lf 14161191059) (lf 14161191059)) (node (lf 1564735) (lf 954868679756578880) (lf 1564735) (lf 1564735)) (node (lf 195719848542276) (lf 6272613637970259607564) (lf 195719848542276) (lf 195719848542276)) (node (lf 3260743) (lf 1044942877098541098) (lf 3260743) (lf 3260743))) (node (node (lf 121506840682651) (lf 128649974808616) (lf 121506840682651) (lf 121506840682651)) (node (lf 44535120453701) (lf 1080980466318344268) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856897071) (lf 999900282278887444) (lf 62129856897071) (lf 62129856897071)) (node (lf 3309935) (lf 1044946177378304068) (lf 3309935) (lf 3309935))) (node (node (lf 56628540153895) (lf 9372026947921477763116) (lf 56628540153895) (lf 56628540153895)) (node (lf 1531272257522515988) (lf 1117015860944076896) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8523800679) (lf 7674566195271317061658) (lf 8523800679) (lf 8523800679)) (lf 6711509003))) (node (node (node (lf 882795696851353733) (lf 128649974693912) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 16107700401) (lf 16643981412) (lf 16107700401) (lf 16107700401)) (node (lf 69825498701911) (lf 134703731900490) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293463) (lf 7969885242734605287460) (lf 3293463) (lf 3293463))) (node (node (lf 116558232961156) (lf 12214255656) (lf 116558232961156) (lf 116558232961156)) (node (lf 4362477601) (lf 1053947873035206720) (lf 4362477601) (lf 4362477601)) (node (lf 131407277777063) (lf 8191147079233580695564) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178833) (lf 7969885249331675054128) (lf 3178833) (lf 3178833))) (node (node (lf 6375612447) (lf 126455380754476) (lf 6375612447) (lf 6375612447)) (node (lf 15772377291) (lf 139646433263692) (lf 15772377291) (lf 15772377291)) (node (lf 16040943847) (lf 8781623037976501747732) (lf 16040943847) (lf 16040943847)) (node (lf 3424633) (lf 1071984267951456326) (lf 3424633) (lf 3424633))) (node (node (lf 1333091880732508196) (lf 116561118134336) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 9003002017000365523092) (lf 1103469879031496716) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 25233924184) (lf 1044953871141240858) (lf 25233924184) (lf 25233924184)) (lf 1117015860944044043))) (node (node (node (lf 80999653353768227677749252) (lf 85766739132444) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015777091735) (lf 100060658991158) (lf 105015777091735) (lf 105015777091735)) (node (lf 1585320401457315920) (lf 134705745281094) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211559) (lf 7305703377987562766374) (lf 3211559) (lf 3211559))) (node (node (lf 18143619768341) (lf 1035927976698888232) (lf 18143619768341) (lf 18143619768341)) (node (lf 13624713411) (lf 116554004594760) (lf 13624713411) (lf 13624713411)) (node (lf 16108036326) (lf 7969930265536739541004) (lf 16108036326) (lf 16108036326)) (node (lf 3277145) (lf 936856486981271620) (lf 3277145) (lf 3277145))) (node (node (lf 123708011454621) (lf 9371810775139363586092) (lf 123708011454621) (lf 123708011454621)) (node (lf 1827019) (lf 1144030862041186388) (lf 1827019) (lf 1827019)) (node (lf 132507057856689) (lf 8191093041535610290198) (lf 132507057856689) (lf 132507057856689)) (lf 327691)) (node (node (lf 3020251149) (lf 15435874376) (lf 3020251149) (lf 3020251149)) (node (lf 66526426882121) (lf 1103489670777962516) (lf 66526426882121) (lf 66526426882121)) (node (lf 1720444884563640382) (lf 855785095008075808) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 94562832187416)))) (node (node (node (node (lf 548875) (lf 1035933474257109016) (lf 548875) (lf 548875)) (node (lf 1062946280693858444) (lf 128657088397396) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 136354476007636) (lf 134702523777060) (lf 136354476007636) (lf 136354476007636)) (node (lf 3482023) (lf 8191327234213792120864) (lf 3482023) (lf 3482023))) (node (node (lf 5436088337) (lf 139648446742556) (lf 5436088337) (lf 5436088337)) (node (lf 12819259563) (lf 9150593966940080570422) (lf 12819259563) (lf 12819259563)) (node (lf 7181475939) (lf 7453151215494289850380) (lf 7181475939) (lf 7181475939)) (node (lf 3309887) (lf 7969930279830390702118) (lf 3309887) (lf 3309887))) (node (node (lf 18143888236565) (lf 1053958868151468072) (lf 18143888236565) (lf 18143888236565)) (node (lf 13222035588) (lf 1053968763756265544) (lf 13222035588) (lf 13222035588)) (node (lf 1071986469458690218) (lf 828753600833699860) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3408231) (lf 127558248497246) (lf 3408231) (lf 3408231))) (node (node (lf 55528088969251) (lf 9371900847131911159852) (lf 55528088969251) (lf 55528088969251)) (node (lf 6107619411) (lf 1144050653250650198) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 7969876227838769135638) (lf 2023603) (lf 2023603)) (lf 954863182198259723))) (node (node (node (lf 565253) (lf 6711509016) (lf 565253) (lf 565253)) (node (lf 62126769446957) (lf 131956025983066) (lf 62126769446957) (lf 62126769446957)) (node (lf 999919527894007962) (lf 134702523826218) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211535) (lf 891813892295540772) (lf 3211535) (lf 3211535))) (node (node (lf 12013756563) (lf 1035913683048103964) (lf 12013756563) (lf 12013756563)) (node (lf 11732417495893667069982) (lf 1053947873035124800) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 195719848296484) (lf 8191093036038052151308) (lf 195719848296484) (lf 195719848296484)) (node (lf 3457353) (lf 1044957170749915178) (lf 3457353) (lf 3457353))) (node (node (lf 88521223348365) (lf 1080992560946429992) (lf 88521223348365) (lf 88521223348365)) (node (lf 5436416071) (lf 6711590988) (lf 5436416071) (lf 5436416071)) (node (lf 110621361578709332567834670) (lf 7453367392674450538516) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3441009) (lf 8191327254005001420868) (lf 3441009) (lf 3441009))) (node (node (lf 10847144912193109426215) (lf 116560447045686) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 119311307530437) (lf 9371981940512506298464) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986798647) (lf 7453277323980437848090) (lf 7986798647) (lf 7986798647)) (lf 1053958868151468043))) (node (node (node (lf 4899282961) (lf 1008926169741606936) (lf 4899282961) (lf 4899282961)) (node (lf 1378131176212152338) (lf 136354877866086) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 69825364451359) (lf 16443572408) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195163) (lf 8191264186018032074788) (lf 3195163) (lf 3195163))) (node (node (lf 47830836387863) (lf 14227767336) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115691323553) (lf 9150593972437638709312) (lf 106115691323553) (lf 106115691323553)) (node (lf 127008828350631) (lf 909828289194442764) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342673) (lf 7969930285327948841008) (lf 3342673) (lf 3342673))) (node (node (lf 4228112407) (lf 139649520484396) (lf 4228112407) (lf 4228112407)) (node (lf 44535388921869) (lf 1144042956669141068) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974385) (lf 6051252714582900473878) (lf 1974385) (lf 1974385)) (node (lf 3187075) (lf 1044957172897398858) (lf 3187075) (lf 3187075))) (node (node (lf 10994736874783114616842) (lf 12885721152) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 48934106488855) (lf 1103489670241091596) (lf 48934106488855) (lf 48934106488855)) (node (lf 136904835801273) (lf 7010501426313609642016) (lf 136904835801273) (lf 136904835801273)) (lf 1144046255204073483))) (node (node (node (lf 10470137988) (lf 774704902915325980) (lf 10470137988) (lf 10470137988)) (node (lf 105015642841239) (lf 1053942375476953142) (lf 105015642841239) (lf 105015642841239)) (node (lf 1585320401054597152) (lf 1103503968455868496) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3457321) (lf 882806693175001126) (lf 3457321) (lf 3457321))) (node (node (lf 5972893719) (lf 1008911876090232872) (lf 5972893719) (lf 5972893719)) (node (lf 15235342531) (lf 1144030862041055304) (lf 15235342531) (lf 15235342531)) (node (lf 61030076801099) (lf 5903633724897170210836) (lf 61030076801099) (lf 61030076801099)) (node (lf 3473755) (lf 1071964475802632260) (lf 3473755) (lf 3473755))) (node (node (lf 15033958561) (lf 1008900880974020652) (lf 15033958561) (lf 15033958561)) (node (lf 1958111) (lf 1053962166686400598) (lf 1958111) (lf 1958111)) (node (lf 1085498367919587504) (lf 7969741119849947774998) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 94563771711499)) (node (node (lf 3020201997) (lf 17046683720) (lf 3020201997) (lf 3020201997)) (node (lf 66526963769429) (lf 134705744871444) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204310257855) (lf 972878685319921696) (lf 140204310257855) (lf 140204310257855)) (lf 12214255640)))) (node (node (node (node (lf 9518817198302440800260) (lf 116553870278680) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 7449485359) (lf 14630469718) (lf 7449485359) (lf 7449485359)) (node (lf 1558297154224275482) (lf 1103500666968145956) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211529) (lf 7305658340891777351716) (lf 3211529) (lf 3211529))) (node (node (lf 1812111379) (lf 8486367050803601473564) (lf 1812111379) (lf 1812111379)) (node (lf 12752142506) (lf 9371999931821271629878) (lf 12752142506) (lf 12752142506)) (node (lf 6913024067) (lf 1044916486805815308) (lf 6913024067) (lf 6913024067)) (node (lf 3547567) (lf 1044957170481479718) (lf 3547567) (lf 3547567))) (node (node (lf 1946378253) (lf 128649974693928) (lf 1946378253) (lf 1946378253)) (node (lf 1630279) (lf 1117021358502264904) (lf 1630279) (lf 1630279)) (node (lf 16175177963) (lf 7674638249566820237332) (lf 16175177963) (lf 16175177963)) (node (lf 3391851) (lf 1044943977952362558) (lf 3391851) (lf 3391851))) (node (node (lf 11544076450) (lf 981879283478380588) (lf 11544076450) (lf 11544076450)) (node (lf 14295916739) (lf 1144034160576069722) (lf 14295916739) (lf 14295916739)) (node (lf 1108019663920054450) (lf 7674755344256643710998) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 954868679756480523))) (node (node (node (lf 4630683653) (lf 1008922871206674456) (lf 4630683653) (lf 4630683653)) (node (lf 91882494582086001678942224) (lf 126458870415456) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 15101305045) (lf 1103512761998884906) (lf 15101305045) (lf 15101305045)) (node (lf 3326223) (lf 1071957877390688292) (lf 3326223) (lf 3326223))) (node (node (lf 46731190542357) (lf 954857684640038952) (lf 46731190542357) (lf 46731190542357)) (node (lf 17114341567) (lf 954868679890862144) (lf 17114341567) (lf 17114341567)) (node (lf 13208400242012121219142) (lf 1044926382410612748) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3244363) (lf 127555698294832) (lf 3244363) (lf 3244363))) (node (node (lf 720662262378037388) (lf 105564659515436) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5973352521) (lf 123152013983820) (lf 5973352521) (lf 5973352521)) (node (lf 13503584176538450182190) (lf 1044942875622146068) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3539313) (lf 1071984267817238596) (lf 3539313) (lf 3539313))) (node (node (lf 15436406946) (lf 12214632502) (lf 15436406946) (lf 15436406946)) (node (lf 117112149942421) (lf 1117019159478976612) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130743) (lf 936849887898239002) (lf 16712130743) (lf 16712130743)) (lf 131948912230411))) (node (node (node (lf 1188989886728896516) (lf 1080987063388209176) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 1466531) (lf 136355548954736) (lf 1466531) (lf 1466531)) (node (lf 17114603743) (lf 1103490773510832196) (lf 17114603743) (lf 17114603743)) (node (lf 3326235) (lf 8191327236412815376420) (lf 3326235) (lf 3326235))) (node (node (lf 10256777031044749778962) (lf 819240) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 106115624206496) (lf 9372026958916594040896) (lf 106115624206496) (lf 106115624206496)) (node (lf 9076870068535266394278) (lf 7969849200743446724620) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473749) (lf 8781623053369664536624) (lf 3473749) (lf 3473749))) (node (node (lf 53328528793625) (lf 8264961094718503436332) (lf 53328528793625) (lf 53328528793625)) (node (lf 1495239061920104460) (lf 116554944135252) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 202317723467824) (lf 7674566193072293806102) (lf 202317723467824) (lf 202317723467824)) (node (lf 3383707) (lf 8781650092559614853200) (lf 3383707) (lf 3383707))) (node (node (lf 15771984035) (lf 136352327729216) (lf 15771984035) (lf 15771984035)) (node (lf 1777753) (lf 1103503963892465676) (lf 1777753) (lf 1777753)) (node (lf 1121530463204868280) (lf 8781388857392947822624) (lf 1121530463204868280) (lf 1121530463204868280)) (lf 1035913683047514136))) (node (node (node (lf 385041) (lf 105563585773596) (lf 385041) (lf 385041)) (node (lf 9076653869361651925158) (lf 1080963973643862070) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025113761) (lf 134706148212846) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309867) (lf 972878685722574886) (lf 3309867) (lf 3309867))) (node (node (lf 10330573015638421454868) (lf 5100863528) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1613893) (lf 128649974693960) (lf 1613893) (lf 1613893)) (node (lf 1630363545429098538) (lf 7231799298206673846292) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3375457) (lf 999907981276201030) (lf 3375457) (lf 3375457))) (node (node (lf 2885984291) (lf 954857684640301100) (lf 2885984291) (lf 2885984291)) (node (lf 62127843418185) (lf 1035951066443415638) (lf 62127843418185) (lf 62127843418185)) (node (lf 974947) (lf 882806692101259286) (lf 974947) (lf 974947)) (lf 622603)) (node (node (lf 130304007577771) (lf 15033172044) (lf 130304007577771) (lf 130304007577771)) (node (lf 66526426865689) (lf 134702523662358) (lf 66526426865689) (lf 66526426865689)) (node (lf 140204243140798) (lf 1044939577892519968) (lf 140204243140798) (lf 140204243140798)) (lf 14227767320)))) (node (node (node (node (lf 1335443) (lf 126450682888216) (lf 1335443) (lf 1335443)) (node (lf 4228243495) (lf 15704342614) (lf 4228243495) (lf 4228243495)) (node (lf 121510733373595) (lf 1103478676869480486) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326217) (lf 7969759141945038684196) (lf 3326217) (lf 3326217))) (node (node (lf 3422773267) (lf 1116978477548535836) (lf 3422773267) (lf 3422773267)) (node (lf 532525) (lf 981890277923422272) (lf 532525) (lf 532525)) (node (lf 15504007331) (lf 7453160222693544607756) (lf 15504007331) (lf 15504007331)) (node (lf 3342661) (lf 972878685991010346) (lf 3342661) (lf 3342661))) (node (node (lf 1946329101) (lf 1080983764853276712) (lf 1946329101) (lf 1946329101)) (node (lf 1468229558448218178) (lf 116554004594764) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 1957999) (lf 882806691967041556) (lf 1957999) (lf 1957999)) (node (lf 3162479) (lf 8191246189211708604484) (lf 3162479) (lf 3162479))) (node (node (lf 11544076420) (lf 8486511174787770613804) (lf 11544076420) (lf 11544076420)) (node (lf 981901281160872082) (lf 9150639022727563657306) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8523817079) (lf 1044949472826228758) (lf 8523817079) (lf 8523817079)) (lf 1080969471201902603))) (node (node (node (lf 13221601413) (lf 1117009263874179096) (lf 13221601413) (lf 13221601413)) (node (lf 132504104607917) (lf 139653010145376) (lf 132504104607917) (lf 132504104607917)) (node (lf 1826911) (lf 134705745100848) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 7674728330355460833316) (lf 3162391) (lf 3162391))) (node (node (lf 117108525670533) (lf 1035922479140667432) (lf 117108525670533) (lf 117108525670533)) (node (lf 1581121) (lf 8855392024062220468288) (lf 1581121) (lf 1581121)) (node (lf 128108608643271) (lf 7969759128750899150860) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391821) (lf 7674728336952530599984) (lf 3391821) (lf 3391821))) (node (node (lf 990879889489035404) (lf 11543429164) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12175256454401242972170) (lf 1117015860944044108) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 140203907735783) (lf 7969903248337021779988) (lf 140203907735783) (lf 140203907735783)) (node (lf 3506547) (lf 1044949476047454278) (lf 3506547) (lf 3506547))) (node (node (lf 26940786663461) (lf 136351656640566) (lf 26940786663461) (lf 26940786663461)) (node (lf 121510330671253) (lf 1144050653250650212) (lf 121510330671253) (lf 121510330671253)) (node (lf 2039929) (lf 7674728324857902694426) (lf 2039929) (lf 2039929)) (lf 1080983764853276683))) (node (node (node (lf 352267) (lf 1117021358502264856) (lf 352267) (lf 352267)) (node (lf 11437512784544503578662) (lf 7822284278442500816950) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690018385) (lf 134705745264708) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244321) (lf 1071984265669754916) (lf 3244321) (lf 3244321))) (node (node (lf 1237138) (lf 16643981352) (lf 1237138) (lf 1237138)) (node (lf 5033730115) (lf 128649974612040) (lf 5033730115) (lf 5033730115)) (node (lf 9076870067985174806694) (lf 7674755338759085572108) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424599) (lf 999903583229689918) (lf 3424599) (lf 3424599))) (node (node (lf 53328528744465) (lf 7822284272944942678060) (lf 53328528744465) (lf 53328528744465)) (node (lf 1712327) (lf 1008922871475208276) (lf 1712327) (lf 1712327)) (node (lf 132507192074449) (lf 6125057705276382412822) (lf 132507192074449) (lf 132507192074449)) (lf 3506559)) (node (node (lf 3288703019) (lf 704584) (lf 3288703019) (lf 3288703019)) (node (lf 48934106603545) (lf 1103473178103300116) (lf 48934106603545) (lf 48934106603545)) (node (lf 16376496348) (lf 7969741125347505913888) (lf 16376496348) (lf 16376496348)) (lf 105557411561496))) (node (node (node (lf 139277) (lf 10469687324) (lf 139277) (lf 139277)) (node (lf 9076653868811560468630) (lf 100062269718582) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622460577) (lf 6051198665889813790732) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244337) (lf 7969849215037097885734) (lf 3244337) (lf 3244337))) (node (node (lf 85232590831888008332066826) (lf 123151745384488) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55530505183301) (lf 1053962166686400584) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407546245323) (lf 1044917586854330388) (lf 131407546245323) (lf 131407546245323)) (node (lf 3490145) (lf 127556906319946) (lf 3490145) (lf 3490145))) (node (node (lf 12013838499) (lf 1053936877918847020) (lf 12013838499) (lf 12013838499)) (node (lf 12396716465226405969936) (lf 128649974808662) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 679987) (lf 972878684648833046) (lf 679987) (lf 679987)) (lf 819211)) (node (node (lf 97318390243469) (lf 16107044940) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526426767385) (lf 134705744887830) (lf 66526426767385) (lf 66526426767385)) (node (lf 3187075) (lf 7969885240535582031904) (lf 3187075) (lf 3187075)) (lf 819224))))) (node (node (node (node (node (lf 548869) (lf 17046683672) (lf 548869) (lf 548869)) (node (lf 1062946280693907620) (lf 123159530176596) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15034163412) (lf 1103489671583268896) (lf 15034163412) (lf 15034163412)) (node (lf 3318163) (lf 7969930276531855818784) (lf 3318163) (lf 3318163))) (node (node (lf 401425) (lf 128653330300956) (lf 401425) (lf 401425)) (node (lf 16644513974) (lf 8634058111277509328950) (lf 16644513974) (lf 16644513974)) (node (lf 1013430876934635680) (lf 7010429357724455305228) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3309885) (lf 7674737338654227218470) (lf 3309885) (lf 3309885))) (node (node (lf 14698111123) (lf 116554004594728) (lf 14698111123) (lf 14698111123)) (node (lf 97926681079912863791333380) (lf 1144037459110920264) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407411765419) (lf 1044923084412551188) (lf 131407411765419) (lf 131407411765419)) (node (lf 3457381) (lf 999917876880851032) (lf 3457381) (lf 3457381))) (node (node (lf 15235113123) (lf 954857685714108460) (lf 15235113123) (lf 15235113123)) (node (lf 1728595) (lf 1080992560946430038) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 8191210135125922136086) (lf 2007219) (lf 2007219)) (lf 17046683659))) (node (node (node (lf 106501) (lf 116553870311448) (lf 106501) (lf 106501)) (node (lf 62125695688745) (lf 14630551642) (lf 62125695688745) (lf 62125695688745)) (node (lf 999920078253867162) (lf 1103503965637296166) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293453) (lf 7969786163542802956324) (lf 3293453) (lf 3293453))) (node (node (lf 10403111059) (lf 8486511165991677591580) (lf 10403111059) (lf 10403111059)) (node (lf 69823350956087) (lf 105558888251456) (lf 69823350956087) (lf 69823350956087)) (node (lf 195719848542244) (lf 7453205258689818394636) (lf 195719848542244) (lf 195719848542244)) (node (lf 3293511) (lf 7969885246033140170794) (lf 3293511) (lf 3293511))) (node (node (lf 86322065875085) (lf 136347495727144) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933166964805) (lf 1117009263874179148) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826572574767) (lf 127555698065428) (lf 69826572574767) (lf 69826572574767)) (node (lf 3342703) (lf 7969930296323065118788) (lf 3342703) (lf 3342703))) (node (node (lf 10846928735012546469922) (lf 105565330604086) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1531270608053633044) (lf 1144037459110953056) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523800663) (lf 7969732114849716273178) (lf 8523800663) (lf 8523800663)) (lf 128649974611979))) (node (node (node (lf 2751668229) (lf 131948912230424) (lf 2751668229) (lf 2751668229)) (node (lf 131954281685164) (lf 17046683748) (lf 131954281685164) (lf 131954281685164)) (node (lf 53332690001951) (lf 134704134553680) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326231) (lf 8191246171619522560036) (lf 3326231) (lf 3326231))) (node (node (lf 954848892909928580) (lf 12885426216) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1441187619047604256) (lf 1080969471202082880) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 135805324288199) (lf 1044931879968833548) (lf 135805324288199) (lf 135805324288199)) (node (lf 3211601) (lf 1044943977012838448) (lf 3211601) (lf 3211601))) (node (node (lf 2080595991) (lf 128654404042796) (lf 2080595991) (lf 2080595991)) (node (lf 129207314768067) (lf 1080990361923141708) (lf 129207314768067) (lf 129207314768067)) (node (lf 17114718443) (lf 7010456384819777716246) (lf 17114718443) (lf 17114718443)) (node (lf 3449251) (lf 1044949476315889738) (lf 3449251) (lf 3449251))) (node (node (lf 1400875) (lf 12885606464) (lf 1400875) (lf 1400875)) (node (lf 9003002018649834291348) (lf 1103472078054785036) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905775456473) (lf 6125057710773940551712) (lf 136905775456473) (lf 136905775456473)) (lf 1144037459110920203))) (node (node (node (lf 81000833945388945089052676) (lf 1008892084880736284) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101717107859607) (lf 981884780365283382) (lf 101717107859607) (lf 101717107859607)) (node (lf 1585320401457315872) (lf 1103512763877933126) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3227943) (lf 7969786164642314584102) (lf 3227943) (lf 3227943))) (node (node (lf 1677910037) (lf 1053942375476805672) (lf 1677910037) (lf 1677910037)) (node (lf 14161584323) (lf 1008922871206674504) (lf 14161584323) (lf 14161584323)) (node (lf 16644907238) (lf 8781623033578455236620) (lf 16644907238) (lf 16644907238)) (node (lf 3359067) (lf 972885284000301124) (lf 3359067) (lf 3359067))) (node (node (lf 12886220956) (lf 94563100852268) (lf 12886220956) (lf 12886220956)) (node (lf 1958091) (lf 9371999948313946046548) (lf 1958091) (lf 1958091)) (node (lf 132507057660081) (lf 1044925283570057238) (lf 132507057660081) (lf 132507057660081)) (lf 100059182333963)) (node (node (lf 3288703013) (lf 15704342600) (lf 3288703013) (lf 3288703013)) (node (lf 48934106505241) (lf 1103490770289606676) (lf 48934106505241) (lf 48934106505241)) (node (lf 1720444884563509310) (lf 882806692772347936) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 94563100622872)))) (node (node (node (node (lf 286739) (lf 1080969471201902616) (lf 286739) (lf 286739)) (node (lf 3288719403) (lf 131955623329876) (lf 3288719403) (lf 3288719403)) (node (lf 1794139) (lf 1103489671851704356) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 8781623044573571514400) (lf 3514795) (lf 3514795))) (node (node (lf 5436219409) (lf 864776895194464284) (lf 5436219409) (lf 5436219409)) (node (lf 12819259547) (lf 1144014369366769718) (lf 12819259547) (lf 12819259547)) (node (lf 6778806339) (lf 7674512144379207122956) (lf 6778806339) (lf 6778806339)) (node (lf 3350935) (lf 8191291208715307974694) (lf 3350935) (lf 3350935))) (node (node (lf 2214830107) (lf 1080980466318344232) (lf 2214830107) (lf 2214830107)) (node (lf 116561454579844) (lf 1080990361923141704) (lf 116561454579844) (lf 116561454579844)) (node (lf 1071986469458493610) (lf 7674593213570546450452) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3424615) (lf 130857454469230) (lf 3424615) (lf 3424615))) (node (node (lf 55528357437477) (lf 94564711579692) (lf 55528357437477) (lf 55528357437477)) (node (lf 5839151123) (lf 1008926170010091610) (lf 5839151123) (lf 5839151123)) (node (lf 1859795) (lf 1044942875756363798) (lf 1859795) (lf 1859795)) (lf 1008906378532012043))) (node (node (node (lf 1409392645) (lf 126450682920984) (lf 1409392645) (lf 1409392645)) (node (lf 62126769446953) (lf 136354072559706) (lf 62126769446953) (lf 62126769446953)) (node (lf 15101305051) (lf 1103489672254357546) (lf 15101305051) (lf 15101305051)) (node (lf 3244303) (lf 936849888569327652) (lf 3244303) (lf 3244303))) (node (node (lf 14161240211) (lf 1144000075715608604) (lf 14161240211) (lf 14161240211)) (node (lf 11732696719620923834398) (lf 1080969471202000960) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1892455) (lf 1044925282898968588) (lf 1892455) (lf 1892455)) (node (lf 3490121) (lf 882806693846089776) (lf 3490121) (lf 3490121))) (node (node (lf 121506840682645) (lf 1144042956669141032) (lf 121506840682645) (lf 121506840682645)) (node (lf 5973286983) (lf 128649974693964) (lf 5973286983) (lf 5973286983)) (node (lf 13503521126143666995246) (lf 7674728321559367811092) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3457393) (lf 1044953873959813188) (lf 3457393) (lf 3457393))) (node (node (lf 10847144912193109418018) (lf 12214517814) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 119311307530389) (lf 8855491120846208843872) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986667575) (lf 7969786158045244817434) (lf 7986667575) (lf 7986667575)) (lf 123151745466379))) (node (node (node (lf 4899282969) (lf 1144034160575987736) (lf 4899282969) (lf 4899282969)) (node (lf 1499315) (lf 139653412798566) (lf 1499315) (lf 1499315)) (node (lf 12913288357382577635358) (lf 134706147819630) (lf 12913288357382577635358) (lf 12913288357382577635358)) (node (lf 3244315) (lf 7969930278730879074340) (lf 3244315) (lf 3244315))) (node (node (lf 47832447000599) (lf 704552) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115288670369) (lf 9371954901322555981888) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143297191) (lf 936849886958714892) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375445) (lf 8191291214212866113584) (lf 3375445) (lf 3375445))) (node (node (lf 6375596055) (lf 819749695013699628) (lf 6375596055) (lf 6375596055)) (node (lf 42336231399437) (lf 1117024657037197388) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856716849) (lf 6125039690877872898070) (lf 62129856716849) (lf 62129856716849)) (node (lf 3219847) (lf 8191327260602071187536) (lf 3219847) (lf 3219847))) (node (node (lf 11611234467) (lf 126456722931776) (lf 11611234467) (lf 11611234467)) (node (lf 52232641372183) (lf 1103490769752735756) (lf 52232641372183) (lf 52232641372183)) (node (lf 1121531563521933528) (lf 7969732118148251156512) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 85764591550488))) (node (node (node (lf 11543879812) (lf 7822194192156302082076) (lf 11543879812) (lf 11543879812)) (node (lf 105015642742935) (lf 1080963973643829302) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025212065) (lf 134705745363024) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162411) (lf 891813892429758502) (lf 3162411) (lf 3162411))) (node (node (lf 2214797333) (lf 105559827677224) (lf 2214797333) (lf 2214797333)) (node (lf 14161633475) (lf 119852807929928) (lf 14161633475) (lf 14161633475)) (node (lf 61030076604459) (lf 6124994653782087483412) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490139) (lf 909835988728627270) (lf 3490139) (lf 3490139))) (node (node (lf 123158188531868) (lf 94564711465004) (lf 123158188531868) (lf 123158188531868)) (node (lf 1071978771065159878) (lf 1080983764853276758) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1085498367919390896) (lf 7969759134248457289750) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 12214255627)) (node (node (lf 11068262641749675245580) (lf 14227767372) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 53332287332377) (lf 1103512760522489876) (lf 53332287332377) (lf 53332287332377)) (node (lf 140203773386943) (lf 999900283084193824) (lf 140203773386943) (lf 140203773386943)) (lf 12885426200)))) (node (node (node (node (lf 1204357) (lf 5771952152) (lf 1204357) (lf 1204357)) (node (lf 3154468903) (lf 15033172054) (lf 3154468903) (lf 3154468903)) (node (lf 1558297154224209946) (lf 134705745002532) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227913) (lf 7969741127546529169444) (lf 3227913) (lf 3227913))) (node (node (lf 3422724115) (lf 8855301932278463594524) (lf 3422724115) (lf 3422724115)) (node (lf 12752142490) (lf 9372026953419035902006) (lf 12752142490) (lf 12752142490)) (node (lf 6913024035) (lf 8781316788803793485836) (lf 6913024035) (lf 6913024035)) (node (lf 3178821) (lf 1071984265803972646) (lf 3178821) (lf 3178821))) (node (node (lf 18143888187405) (lf 131948912230440) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630687899719) (lf 1144042956669141064) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906726061) (lf 7969786154746709934100) (lf 15906726061) (lf 15906726061)) (node (lf 3441003) (lf 1044949475510583358) (lf 3441003) (lf 3441003))) (node (node (lf 94569074278532) (lf 8855419034664868462636) (lf 94569074278532) (lf 94569074278532)) (node (lf 14295916691) (lf 9150621008329054142554) (lf 14295916691) (lf 14295916691)) (node (lf 2040053) (lf 7969903249436533407766) (lf 2040053) (lf 2040053)) (lf 981890277923356683))) (node (node (node (lf 4630814725) (lf 116554944118808) (lf 4630814725) (lf 4630814725)) (node (lf 91882494649641645491191824) (lf 128657893703776) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 15101304989) (lf 1103489672657010736) (lf 15101304989) (lf 15101304989)) (node (lf 3195157) (lf 7231979450987862016036) (lf 3195157) (lf 3195157))) (node (node (lf 10182728842672787832836) (lf 94563771711528) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 140200686117047) (lf 8265096213702441074752) (lf 140200686117047) (lf 140200686117047)) (node (lf 13208400242012121219110) (lf 7010528436916257636364) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3293515) (lf 1071957878195994672) (lf 3293515) (lf 3293515))) (node (node (lf 990879889489084564) (lf 11543314476) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12101460473106039095364) (lf 1035951066443415628) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 132507192090855) (lf 7674737328758622568468) (lf 132507192090855) (lf 132507192090855)) (node (lf 3359091) (lf 1044946177512521798) (lf 3359091) (lf 3359091))) (node (node (lf 126456052375714) (lf 126456051843126) (lf 126456052375714) (lf 126456052375714)) (node (lf 121510599237829) (lf 1144042956669141092) (lf 121510599237829) (lf 121510599237829)) (node (lf 17114783975) (lf 972878684917268506) (lf 17114783975) (lf 17114783975)) (lf 139646433148939))) (node (node (node (lf 1188989886728962064) (lf 1144037459110920216) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 1466515) (lf 139654083887216) (lf 1466515) (lf 1466515)) (node (lf 17114587355) (lf 1103492972534120516) (lf 17114587355) (lf 17114587355)) (node (lf 3440925) (lf 8781623046772594769956) (lf 3440925) (lf 3440925))) (node (node (lf 10256777044239291973655) (lf 15435874344) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 106115221553312) (lf 5771984968) (lf 106115221553312) (lf 106115221553312)) (node (lf 8781695141208057757862) (lf 1044942875085275148) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490133) (lf 882809992917844030) (lf 3490133) (lf 3490133))) (node (node (lf 35736342732825) (lf 9371765739143089799212) (lf 35736342732825) (lf 35736342732825)) (node (lf 1495237412451287052) (lf 1053958868151484500) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192107241) (lf 7969714098252183502870) (lf 132507192107241) (lf 132507192107241)) (node (lf 3408255) (lf 1071984268622544976) (lf 3408255) (lf 3408255))) (node (node (lf 128654404575394) (lf 139650862661696) (lf 128654404575394) (lf 128654404575394)) (node (lf 53332287348821) (lf 134705744805900) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007277) (lf 6494001599448057430048) (lf 2007277) (lf 2007277)) (lf 1080949679992307736))) (node (node (node (lf 385035) (lf 10469572636) (lf 385035) (lf 385035)) (node (lf 9076653869361651925142) (lf 8634031089679745056822) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709890961617) (lf 5534689831825006821388) (lf 123709890961617) (lf 123709890961617)) (node (lf 3440941) (lf 999900283486847014) (lf 3440941) (lf 3440941))) (node (node (lf 1269787) (lf 116553870278696) (lf 1269787) (lf 1269787)) (node (lf 55530505150531) (lf 136347495612488) (lf 55530505150531) (lf 55530505150531)) (node (lf 1630363545428901930) (lf 7453160227091591118868) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3408225) (lf 127556637884486) (lf 3408225) (lf 3408225))) (node (node (lf 2886000675) (lf 94563771973676) (lf 2886000675) (lf 2886000675)) (node (lf 62128917192781) (lf 1080987063388209238) (lf 62128917192781) (lf 62128917192781)) (node (lf 974931) (lf 891813891356016662) (lf 974931) (lf 974931)) (lf 14227767307)) (node (node (lf 95119232770189) (lf 819276) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526963769417) (lf 1103489670912180246) (lf 66526963769417) (lf 66526963769417)) (node (lf 140203706269886) (lf 7674728328156437577760) (lf 140203706269886) (lf 140203706269886)) (lf 704536)))) (node (node (node (node (lf 1597587) (lf 128649974579224) (lf 1597587) (lf 1597587)) (node (lf 7449468967) (lf 16107044950) (lf 7449468967) (lf 7449468967)) (node (lf 122610245066907) (lf 134702523793446) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178765) (lf 1044928583044513828) (lf 3178765) (lf 3178765))) (node (node (lf 10134659219) (lf 1144000075715411996) (lf 10134659219) (lf 10134659219)) (node (lf 532509) (lf 1008911876090298432) (lf 532509) (lf 532509)) (node (lf 15772442819) (lf 7674521151578461880332) (lf 15772442819) (lf 15772442819)) (node (lf 3162439) (lf 127555698245674) (lf 3162439) (lf 3162439))) (node (node (lf 10477894764999764770828) (lf 1117012562409111592) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1468229559387750471) (lf 1008922871206674508) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 62129856929895) (lf 891813891221798932) (lf 62129856929895) (lf 62129856929895)) (node (lf 3244399) (lf 1044943978355015748) (lf 3244399) (lf 3244399))) (node (node (lf 1368103) (lf 8855446056262632734764) (lf 1368103) (lf 1368103)) (node (lf 1744981) (lf 9372063002007264231514) (lf 1744981) (lf 1744981)) (node (lf 8121147495) (lf 8191327228716233981974) (lf 8121147495) (lf 8121147495)) (lf 128649974579211))) (node (node (node (lf 11074183301) (lf 119852807929880) (lf 11074183301) (lf 11074183301)) (node (lf 12886352044) (lf 15435874404) (lf 12886352044) (lf 12886352044)) (node (lf 53332690034775) (lf 134702926594110) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211543) (lf 8191237164420267802660) (lf 3211543) (lf 3211543))) (node (node (lf 85771907383428) (lf 1080958476085461032) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362592305) (lf 9150539929242110165056) (lf 4362592305) (lf 4362592305)) (node (lf 128108608643239) (lf 8191120057635816423436) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440973) (lf 7969876242132420296752) (lf 3440973) (lf 3440973))) (node (node (lf 2214846491) (lf 119858310889516) (lf 2214846491) (lf 2214846491)) (node (lf 12175328511995280900106) (lf 1144037459110920268) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16175194343) (lf 7969930269934786052116) (lf 16175194343) (lf 16175194343)) (node (lf 3252619) (lf 8191327255104513048646) (lf 3252619) (lf 3252619))) (node (node (lf 2751782949) (lf 139650191573046) (lf 2751782949) (lf 2751782949)) (node (lf 9003002018649834406084) (lf 9372026982006338224234) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 206716307161176) (lf 1044942876024799258) (lf 206716307161176) (lf 206716307161176)) (lf 1144034160575987723))) (node (node (node (lf 614411) (lf 1144046255204073496) (lf 614411) (lf 614411)) (node (lf 101717107957927) (lf 864791189785149494) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332690018337) (lf 1103512763743715396) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277089) (lf 828755801064947750) (lf 3277089) (lf 3277089))) (node (node (lf 12215050386) (lf 17046683688) (lf 12215050386) (lf 12215050386)) (node (lf 5033746499) (lf 131948912148552) (lf 5033746499) (lf 5033746499)) (node (lf 136905372803303) (lf 7969903243938975268876) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490135) (lf 127556101013566) (lf 3490135) (lf 3490135))) (node (node (lf 53330676293657) (lf 864785692227010604) (lf 53330676293657) (lf 53330676293657)) (node (lf 1827025) (lf 9150593983432754987092) (lf 1827025) (lf 1827025)) (node (lf 132507192074417) (lf 6493992586751244533782) (lf 132507192074417) (lf 132507192074417)) (lf 123151744958475)) (node (node (lf 26941055131661) (lf 14630469704) (lf 26941055131661) (lf 26941055131661)) (node (lf 53332287348809) (lf 1103478675661520916) (lf 53332287348809) (lf 53332287348809)) (node (lf 2089087) (lf 1044926383752790048) (lf 2089087) (lf 2089087)) (lf 123151745089560))) (node (node (node (lf 2214731789) (lf 119857237147676) (lf 2214731789) (lf 2214731789)) (node (lf 136902151184567) (lf 1035927976699150390) (lf 136902151184567) (lf 136902151184567)) (node (lf 1013431976714764496) (lf 6124985642184786214924) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3309873) (lf 1044939578295173158) (lf 3309873) (lf 3309873))) (node (node (lf 10404368998033136959498) (lf 126450682921000) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 55531042054213) (lf 1080983764853276744) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407546245291) (lf 8781325800401094754324) (lf 131407546245291) (lf 131407546245291)) (node (lf 3514795) (lf 972891881070067792) (lf 3514795) (lf 3514795))) (node (node (lf 15235063971) (lf 1080958476085723180) (lf 15235063971) (lf 15235063971)) (node (lf 12396716473473078755344) (lf 136347495727190) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1666396739890462770) (lf 999900282413105174) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 15435874315)) (node (node (lf 130304007577765) (lf 16643981388) (lf 130304007577765) (lf 130304007577765)) (node (lf 103971162662587912732344344) (lf 1103512760656707606) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3195139) (lf 1044943975939096608) (lf 3195139) (lf 3195139)) (lf 15435874328))))))
set_option maxRecDepth 524288 in
private def p33636 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18e2315c74d0c5517ee3a685fa8d631d3438e46958e9a1ac2349c6950d25192634a86488dfb1bfc37e46ef8dfe1bba36fc6ff0dbd1b5e37f86d68d871bfc36146af8dfe1aba388c7310e311c2e39887108d831cc436046ad8e621ab2383c7310e0d18263aa86088de71d5438946f18eaa1c2a347c68f0e4d1b9634786f28d9b1a3c366469d8d1e1a72151c6f105450936378824c8d331bc439246878e461b9232fc7230cbd17fe3a785fe8d031d3c34c46618e9e19822bfc73d0afd182639b857e85471a1c151424d8d02093200ac6090029181630280148c03180400a45ff8bfe00522fdc5fb0029173e2cb85ce878316641e043c78b320f1a1e1c59907850efe2cc83be878b16641e245d18b2e17422e9c5970ba53f0e2d98fc2a14b19740b050a381e6058a80ec49f004519c680e8670a14311cc0b44ff78a2e0822346c5390bed1a26378868c8ccf08740a482ad1fee199c39f86888d731a3c35c509f8c3e192e3a6864aa13b016404081e90062019284dc09301ca034a84cc021062118c61b484dc80f718c403d5097859e0a0284ac66300d118ee391863aa127153c1be42c385860582848c69f0c25182e02f860b2105423e32686a0a11b1ce43865017a02e01ea845c2171fed422635086b38e9e1aca80cc07b20320352495c92b125a14a4498508786620dea842c02700d1420e16f9081865a0c72317c62f00f541fe362837c8c5f18bc83ec61700a918d631a807aa0f703a406a4f8388c23e0a83cc6170d9118ae315807a833b06740d450778b9a0a1239cc7510e7215fa83ac569048941ce01f80bea04306fc0158050a00b185c33e464581d202140e082110c8919ae23083808c8b1914378866b034e003c00290048c8b186c3229020a02f405c0d642b18bc20ac2345c7230d1541c62b482408ceb1bc433a469b8e7e1a6a837c17b041141b604f8ff88d531a3c354506b825a3e52331c66300f541a601d81f720cf05ec0c9462d8c5a01ea805c07b201603ea7c1c07b07023e0c315506584c60b52807c179201d418e03e806500a6418630b8622a0bf0e3421f8414a0bb10fc5d3505b87160e8a0e4c05d0391416682581c50cda1d2282bc6410cb94156366868f0c51414e33a86f10c4d41460fe823e8c0f181c366504f9002283405a88868cdb1cc4336460f8c1e1b5a826cfa508cd412e2ce85c0a0931d5c374c7510dd1411e28e84d4a08b119c7d285c28e8b1d1c3a246338c6601ea821c6df0dfe1d72368c7510da141060b282d4a07f169c22285e68ea71d543a98fdc8c6f18dc3a786148cdf1d34337503d82ee12cc0d7503b8e7e199a81cc65d0c2f1cfc30b503781d2058281ac07b20320362819c47d02d918863a786209fe73fcc11a50319ede1c02800c57f20021c02817c05d02ee40940e5902d8cca40ae3a78670a02f405c333501382ca0b5a331c62b0e9a187a305c6a90c0f01ec30586348bfb198c33585fd0c0e184c35390128d4718bc03d460380f618ac31785fd0c06184c3519013a0260152814c73f0d45409e33586f10d4d40960bb81a8a0470b7c1e78320a043014400180d2a03f01941198621203b1d3c33d501ba03201ea80ad01500f5190639f8640a033190480bc73f0c5d40563188f8f01a519fe303867ea027001c18e50118a52251231ec74d0c793fc6028807b1fe2184a807c263036519463918650a01b1d34331464d8e9e193234fc74d0d3d402e326874f0c59402632c8162a00f022c0b0807b1fe21962334c09f01b5190e32187230cd1401606980510c7a1d3430950038e9e18da800c7550e6d3ffe303866a9ffb13cc7fdc7570e2b1d4438a4ff984ca036a0cec66b00f6181c3194195832a00640ce4ff782ee069a7fac2331fe701ec33c8ff18e9a18aa7f7c17903651cbe3ad85530c1b18343974fed887a120a7f5c59d0c2217927b9c59d1ee53fa629e85f29fcf0fdc1bc8fa8830b060c0c285949fcb0e947f1c6d70b86183e307874a8c2318443a94fe182b2119a7efc59f0b7d3f762ce85e68c2318443a085c287a316ac18b83d09fb716d42cb827f0ba53f0e2cb8fc29fb316742e14fd7845e154a7eac6d307493f4e2d485e68d071d543414fd188ca1b443a886f69f9f0e3420a4fcd87160e9239dc73b0afd1b4e3a386d29f9716c42f94fc985920b2c2b785710bb617342434fc78d9e1b9e3aa86e69f8b1b9c3aa87409f87137c2e74fc182ca121a7dfc4150afe1bac3a3873a9f7b0f447ddc6cf0db31d5436c4fb9852e0a647dbc25503ad3ed62ca801d003e128a7d9c18703ad3ec62d783e31f5f033c1e94fad8bc615447d5c7530eaa1ca27d4c5bf1f4f11947d2c7450e8e1be27d1c3d91f430e241d14f9f802e007c185417d82fa05ec14d4f9d85363e6e0bd81d69f330ad414b4f97886a05a27cac09f017d3e4e05f801d03313e463528f8f8e46190a263c4bd098e16527c6c17d02fe16527c5c36d0ad53e2622084688bab165c2ea4f878b2e16c42e94f85859e09127c1c74d0d893e0623d85dc9eff05a423785dc9efb168c1fd85c29ef70cec27b4f798b82129c7bbc7430e071d443814f75867610627b9c5c10bca3dc63a08f6f8eaa1d4a7b6c5a107d2170a7b5c0af02113da62d185c29ecf0e541cb80229ecb08b42aa4f63830206ea7b0c43f071a104a7aec3df06e63d727afc37506f22cf27aec317066d) (ReplayFast.packedGroup 6 0x1ff444180b5141148763a187030949486e2d88fcb0aae173a90cc53d242f16dc2f852158b6a13942e7521385fe484624684a4a41f10dc241520d8b720adc2fa520b85fa1292903c441240e15e42bb920989e63fec2f15207888245f48fc520587d6480e17f9140a4031cac2aa51ff891612941a991fd8d861c228fdc48d229b453427951f98882104a8fbc51f092613ca8fac2230aa547ce73683291cdd47c672f8e7109de39ea8f7c18b094d47b637f872ca3d7069473c51e9887a11a28f3c6d907a53fa62db8fe8a3cb063c256508d81660e926c5c1a52119327e1ba85509937362c64f834b1935362e1a6834f1b15478e2d985d0a3c33dbc2f251df860215fe2bf91dd8dae0e8a8edc0c50275476618083a2a3af14742f251d58bb608228e9c5330d3218ca8e8c18f239f123425351cd8676104a7ddc5af019e0f7405a83d31f760e928e5c33b09f147261c9842aa38f176c09c44bb897616528e2c1990415470e2208414a383009c02990610e3146fe0c081b4a37b00f403741878b2a061c14d51bb9ec20f8421f91b98dd21bdc23351b780ba083c31951b582f206d2844c2df064242241a151b3859e08fa8d8c2df09660c828d7c4b3063d381610e81510d45380e7028f4908c2380a702c45d08c638128d6c1f300dd46ae2d285e4a35334841988d1c8ea71d4c3a051a7891a3de28d2c38b0829468e7bb85c0a3431234255519f869a0d2c64450e9a21213d26a2c55319ff18343a44cf7a1d20c6a678ccf719e2039c0788da109de35ba678cd4501da33c42778cfe9a8b344c2778d44a33b32440768c76a337412420a51998502174a8cbc027069a019a8c8c1df2321465619a83311b19464e01f80c4a323019482981c8a31f051c04d80fa8c6f418403243a186660e840298637017146362ff8614a317010c0cc51898086008a8c3c49b0b761652338c20f046619c40e45185841e05d40ed81caa307029c071501b8282406c06b518189ea45fe15281c7052945f6377875d0dda1c4429084f322f715d42f1517985a604bc2ee5177856645d61278294a2e745ac22286cf22e33dbc2f1516f86be121a8b6c48b094d45ae1c483d7074945a63788700a2bf0e248af51678e06129a8b2c3d722c7111481f846722c31bf43ae515f87ae40fc1d2915d8da61d628adc4350bb9456621a83be8187032400b80c2a2af14842f2515587260efa8a9c4032285454628a85dca29f1464272514d894a452e37f8716a293145c2ee512980820c32189d12906ad0c26184801b0625451e0218312a28b1b041ab514388620e4c1e051418da21c0c2528579074544fe1808356a27b0e4c1e2513b8d7a1bda89cd12909ed44de36983a2a26b1c4427c5133887a3f72898c1d3053544be1ea847e89ef148427b512d8b0e1772895c16505a544a637986baa24f1b4422291258dee1192891c441082d3f5602d805f21f20e2c7ea86eaa2431d0c2e1511f88660414213511d82be11b288dc393084944662c58424a22f16042ee5115847a0b52889c1d30a1944460e98294a21f1b04376510d847a15ba885c05f00ba43ea884c7450e2d0d561bb8354a20f054c16a51058bda0a5a881d05f22031bac87fc7450b8543f615a85f2a1f7123427c50f98716106287bc6a720523ffc351800b035142d602f862a8327005c0c9508da11a12da6ddc161216a01926c3c03d00d9352e01f81989a8f351c0a38d869a8f352c6a3814f1b75352e0a6814902a2352a6c3c14b0292361a87ac31d212201527c8c3cf20463e4406c4723805e01fc87a87230c7a187a87ac11700c943ce24c850aa1e318cc877c689055943b621b813ca1d700b4194831d21d3424402950e7883e3daa872c14d04b6034a7c9c21702ee3e4a871c08300660d4403450e1859a05b286fc4770bb94076250901ca1bb00e40364d3d8b32177267bccf701ce03c46cb4cf799ee03b469e50db8872177286cc2ed05d61652805c05d0432402a86bc47d0709435612d80932116190c06950d3840201ba868c5410be1433e1c5841282fb05f40cc50cd88ea05b2865c02706620d44029906100cd432630e86cd0701431e0fe803b00dd431628a85390a1d430e2af8240a183159c2ee50bf83fe177285ec21b0d4542ee15d824f053542e616d831aa16f010c18550b58c42196a859c5150a2140e681c8162a163009c03e8f92a15f153427250ad86a2019a855c0d51f1e1812854c5630bb9429e010830ca137165c2ee505788be0f2c0b1905701a942561e780d8a01318ac804507f8c5641fa31dc63b0c09421e10185dca10b0b6c18e507b8a2e081a2f7c5ef05751b7e36f857ea0c71b9c209502f85c60c3280fc2e3061d3e4e032905303951d5609885dc85cf0ba417385948ea300ec101806e8e9f1bf4232474d842206f43a3c081006207a439d473f87160bec1d1473d807209ee096806c84e709cc2c6827a8e77016480f473780b24252398c089210d1c9e02c90628e4b00fc7c947238282426a38ec14120f519160a086448e3301648424713842e40ba07dc05b01f501a602c8068839701740e540fd80b603f207fc05b01fd019602c8064867f017c19f433d80be0cf21a0c05f0681019e02c80668687017c1a141cd80ba0732387c7470e751c163a3870e8dbb1d1c36e46858e8e1a1237fc7470e091af63a886bc8c031cfc30046398e7e)) (q (ReplayFast.packedGroup 6 0x4d26047907e8deb1b9c37a5347803606629a2cfc50b8144d624691350dd94d0e1b3856e9fc73f8c1d44fa59f4a17128a5d14b09f11d4e3a985c2a6830c5c25a44fb892614a427d46118a42184299fc44508cd4cf67ec933b8b7e4ce62d08a22a66f0bfc7d148f591ea2c4a99acf6f26554cce21385850bb93fae2908feaa663222414f89d2a65f28dc4438a0d14a628748af811922c94cb6446829f13ad2fae3a2904a97c72fac5f185e117dd4cae29191aaa653445c2fa53278e863f62992d14b094d4c8e2ce8f78a64321dc14f89c0a63f44843688715074615e427c531d939a4c6e14f8882a63321ec98bc29f13894c56443829f13a14c4e1f583d713b94c461b385f6a61f0a1c169530d8b6217d289bd1370e2d4c2e2ce85a3137d4c267ec8f69137d442688484f8a60f0fb41f78804a467022491952b380860c3282bc14520ad402e0a4900a8e77020439d51c58bae471294dc5a52535490e0449242a45f0b749175191810246428ffc2fd23fd428e04290a2a2e7169c8b94f91829e3e4286ac14d21a9182e044860a96230dc458852958a2e4aca034c03100d13d0694a8f40a40f148490340ff829603fa856c08321593eee1c48fbaa197020c865530584320722335c08d0cd540f610d903c8e4f009c39352f388664bca971c43125c54b1e02192c6a607029c06e4fb3854e3f4a38cc07d0e3114162828fb2a5db01b401e92eca60314040fd92fca5ff146428a92fd00e201bc978801b06914bf697c806ea5f70b941e252f98032075a97bc5db0be217dc2c58291084d49062599240a5eb15e420c52f3820a10a2978c5db25df0414213859305354bb600d8039227a0d223ddc37708c91ece02f87b31ec21eea975c58d05294ba611182d4a5cf1d142e052e582ca483a971c10525894b7e12782748627100c2e941efa5be1e0c0f792e30ee6017c02c85170efa1e043ba82fd0626442a971c76904561d92970d1011ec14b7e02f80590a2a1e043ba877d22161c6c36192e106ad19de361873283df1d9496f87810a2e07bc3b4877d0eea19dc0c786ff25c212b296fd2df0e2e1bfc3be8775091a1294970c2fd0ee507be02c805d0a2e1da43be818f03dd4b7e885877ca5bb0adc91452db831e45b296cc01d002e066296bc017003e0c3296ac179036d4b4e2aa8cff0b894b46043924088d7054c2355241a1ea49025b7c17716dd4b3e01f80c6a59b3bf478784ef1d3d4b2e18091a0a5930a844a54f39886a0f02588c32d1e712c3647a8b110a3e2c5a47ac5230a422c32438c29b03e23e72437c30105fe23d231bc0270c6d21b64368871060221ba963c1f120cd4b161c984268e6f020c39b52c38b2a0b9c960c49d004518462ce8610a57f0b741a5833ca54706040eb463780fa18dc0284e159c2a070495152bd898a06e27fcc0a71ff14aee430886b031e220a95cc23f0a32091295bc16702da08fc12292b5886e4a22959c1d3040d1a1629185e50eb21a14382825d0af612da958c18503694abe1ee83e307d22d7a90ec59f091648742e05237896648da956c5cd0811184630885e28843108408451b7839219d48db4dbb80fe36ea955c56909d11a4637e8690a553162c2c9827ca54f053c1e780d49e733c7c1988f3c9e333ce419a83331e313ce678d83311e714a962ee856504814a8e0df8e24a45700d491552a199fe1542322c25b0c8901a60f480688c0f1d242e2437f8c0e0dfa94fc173034d4a76091806ca537148c25a52998a460a9c8d544db89b60cda94bc5a10b853d0678f83331e814a56194832f1e5d4a4e63092918662315293fd27f065e0cb47a8528f82ee0672812c21720494a363a9904aa51707a47f952898a321772943c5b10b9d4a162a185f2a507041491e52819bd60cb46f45039a0724082743c3351d0d49fe79e83351e8149f62df927b8c121d0226dc6af0e95135e26d858909ad3e9e7d385c4a4f335d40748de6a4ef0ca477252758b8a183c7d152738b3a178a938c3ad080949be21885dca4db1d2c0a9926b8dfa119a934c24f04f143d6009800521e9499e2d885d0a4cb122c2525263847a0b5a930c32d06623b8292fc5b504fe1742875c5650bb935761e68d5c9ccb0b6c8754e159c2a070c732525d9ac603a46e74d09838203c4684525b9ada03a46ee46818d020c12321c64301d203bc67946439a02039c6a940d9835e190c06c4def81d237ba692cd7f01ce349292cce951e8612cc7ad5171a2e21bd292bc5b50ba149562f392538e9e1d72928c433020a04da927c0e901de33e2926c1f1047d492e15a82d4a49310cc2ee4e21838206fc710524783823ac2902d2052249491636c86f4a4871864352832d0636001c02952418bfa06a291fc58f0b26062291ec24f052d48ae041814b02221044856909f245548ee16d8327063548e60b99237843e06a291ac439077d48ce1bd907da0fa1b22918c01b00423d9c1e1522f86960cf4182869b0d6948b60c081f503ae1454120522b812a044407e52298b7217ca913c18503651ade19f852f0d321ada07fc41101fd46461079190a44b053c3194f7b85960a525c1c2f10b292dbe10b81ae950316842d1859b15022e0c5b78453057217d25c1c5a10b462a0415c85a10aee166c2d1859f17062a042f9851d0a86093c5c38295052e071c07b8b311eea3dec911c7110dd9488606e827ca43f) (ReplayFast.packedGroup 6 0xad497c54138a3248649ea5011823a14648ed90112813221c28c93dea80f071c8bb53cba7961c229e4c24f22ee0acc2da827f254609d2808c11d0a32476c19c90112816501418093e121f607940f093c8a7c30c049f05405854221e29f4c29d1385404608e851923b60d8c19c894312722534a04886b091a0c0412c9011280e50144a58fc307aa1f8405a83a90daa1c44279851d27d2135ca08c49d0365501608e85191286123428c894312720c04a02540f888a178a8edc5db23b64bc2a06c2a11109502e1508882a813146419c894312722534499848d06024044a038367229b0d8c28c84d7229a4a8c8bb54078602137c4a59405926e0fc49e6514d8a320d6c11f8570a02314644a1848d20224532a01c6f10e815006245859f1ef14ffe38a90faa683124c2949340a7fb063c46653fb849e16ec13c4423884616529fbc29d13a14fce14e8936a6af0a744a15011a022253298fc5b10be1047608e935727e64fdc98f93f990d60a7443a53f788664d529f9c11d27e64d5a9fac70724214fce98f92f88d7f27ec4a38a4114920c04031848b0d7e0d5a9f8c9f927df167c2e053d5928624e49e08944a6af4d5c97793d510f64f5408e93e2a7ab4d5c977811d27aa21ac19c888727db21e44418301091a4edc8fec4a503ca47f2977c43325dd4f5608e93d527bd2e0e1778b82a7d70f6c1f68b72a7cf124c29484f2a7ab4d5c1b1811d06724f549f3841d05320a6c1528591049e3ff69e8848d05424b244a689330b523ff49f4c51d0a524d7c4a253e7a7aa047484d92c8a7ab04749ea842f27cb4f4424692fd06020a844a6894107da4f329ead357023a0ce497c85dd0b0e0a549e8848d054a4bf418082a1129a167435f835706a6046c1b893d51ffb3ff42f253d58a3a15bc1668309180d1afe35f86ff09494f461508942a5fb0a8449c52f9853e4f528edd3d125f24bf48ed5357a6ae4f9408e93d125f24bf443d843323b704148ed53e5823a4d5c9f1c2a112754d5e08e81c706724d5c9d88887276221e44358883060243ec9f0c7170e361bfc36192cb03da0d5a9abc11d038e0ce49ab93df8542251a9abc2a112864d5c49c53dd853a251a9edc38707494f6611f932ea7ab0a8449a53d1803a075a9cec03b00d9047608e939d2136107414c829b049e4d6c9ea82baa73b4e749d893d526314e769d893d127b64f6490c939d11154f6e2179354a7b34f4498f9219053e4f5e4ea89cb139a270c4e783ed06024d347ef53d1a7a24ec49e9d3d526294f469d893d311164f441ed887ca7a74f5414f89d527a60f6c4e353d5847a4cba9e8c883111a4f4443c53d393ae27344e193d1891a4f3e18093cd894a3ddc7ec53cb8dae0ea29e4d2cb23fb47f41ab539d910621e49e08884a64f4504993536b90f20a7c4e15343885e1772997c35b26854ca61cd8107084d44de1b991fe823b44dc08e931f856a4ca42fa841d229716347cc411da26e4c7c08e8339038e283487d87170dfe12344f7920b13b504769d8914b110e294c4fd830126d6294484d842f146e4e7451b89fb14a6221c11e8339023a1bdc99782d502a6119c2228a1ca65f0a94997536b860216749b583db14394dae19c9121023b1af4368811ca29708f40e3833921f61c5c38d86ff0d86452c18092cb06ae062c030820ca297071c19c914b13b14c7e19c9137039e0d8c4fb8a09148e4c7c522909b085e28cc9e48a3f09be0d9c9b553c99482071c29484fb0b4a1c443ad85e3088a286298fca471482071c19c859d13c60fc417d931ea78f4c6498a931d21f61c5c9db86ff053e4f16908830113854f0e4fd8a4927830c0490e53bf85724d9e2dc85f4a6bf137c9b35137838e4ec419c9319226e426c217935ea77b0dcc1a9535fa62a4c7487d87170da64ef49af9320a77b4eec14f89c32772271a9ddc87910fa4ee61808fa0a26f0ce49d881c726324e0498a93b9053e270c4e69137138d4ee643c888310fa44de18090fb07120f6c89b53b790f2220c9abc30126ad04761d4811d06ad4ed61279186a767164c14b53b188664cce0829332a75f042485d52eba5d617d27e2cfc521f14eb62ce85a517694eae2d984dca7533d9c1df83c105ca02ec01153a7900e3df44df52fb804602fc97d53a587ee0fec40d4fe7887e3f9a5b4c44516d14e8e2ce90fea7431c5c37f9210a73f028405f51258dd244929cec3ef07ae21129cdc28b18194e663798728a72f16a415385e4a72b168c2e05135948a296489a8a3aa727007c00d80c4a72315d42df538f857216e42fc538d8dae1c229c5d10126c54e26442829f139d4da69b4887ea70f4dbc5f5cbeb0eb14e160538108a7070ad4988538191160a7c4ea537f85760a5a9bec0f726f70acc91e52e7a5ce1c5a89ad13526c54de63a185c4a6ef0a9407b8296a6eb1c549b9c72b0aa14dc61bc8550a6df169429185e2a6d7497c9b5536da2da154c0de84b6a6d706cc26b5369853e27229b3c5b309a52c3e2908529161d4d96290852914954d8e1c591f8a6c327244e289cb13aa275c9a2c38b23f216749a2535fa6264d761ec8a16a6b716c4868535982ce120a8a5c48d2296484a7e3c38b21f23f1c1d15357891a452c2525355a22e43425bac44b16e94d4e14b9351854a4a329a7c2ff269b45043a1534b88824a326c5c8d5144e291c51f89b50716124c2d285291b15))) (q (q (ReplayFast.packedGroup 6 0x44e089935b03c947769fb894683cb044c90c81e514824f0c52841e582264e0c9ad81e4915f0bfc90984fba3ba1c220f2c11d03ca0d6c0898349004222bc0eb84fa9eab0e245b844fba1a2163490c833927aa3d542ed847f05360f5407b829d139a272427d89c29eab22b471fc43726a922be089811d069243442c0858d03ca007c19c85190bba10dc084829b038e4f1a456d2f927f107960899219023a0d9c868935b0bee16342c0859b056a079227dc3011f8d10ee0f9829a83cb0d2400d802127ae079414e93d483cb0ce428c85dd087606640f2848d09f61c5c87d81c7041604ac14d44fb8e8a1bfc252830127e227fa0f2ca33148a289c50c83ed25c1044e08e836306920d9c17882e5115e4d7c0898a53145629045248a1d13ce2b7422583171e39044e08e811303ca22bc1a4835b06c60bc41b3935f0a3200840eb83390a32176c23f83d5115a38fc27d92e5280a502c9f082a127ce2212457c1130bb607941ad840908fd22b65008a47129a28c418088ac83cb04741a482f106ce0d8c19c81e526be22bc08e834905e20d9c1b181e526be0d6c19c8f549ffb27cc5128a29226e277a27dc93f09f6251271fd41b09f622964e7829d1289079608e8339114a0ce408e81130a324bfc1a482e5003600840cd81e51ff932ae0d984dc83cb4c440f28a3b13fe252c517913508820c040f08e3e83cb12349a293cf285e27d418093e121f607840f28caaa68b2504a17893ea623509c5224ffd867229645008a47147a2534518830107da22b61c583a327c21b5487d870703c24b2a38dc2a11299044e988835b0e36044c45693d925ca221a456d31106b622b42cb871b0bba10dc7fe5311823a1c6c456836306720d241b382f123b34d7c4574add86020bfc56e4fc986e63ca2457ca41146e27ec524913713cd22b608e81130e3622b45298a2b14a20d6c2ce838b110e290421b847f07aa170c3a186d123b227ea456c11d0e360ce4452ca53145629449a28a368e371c6c089811d06c60ce49b0931106b64f64972834906ce008400f82f126be075c08492bb1f720a6c7e4858d0ba60f54452848d094e1c2436b93ba914b22bc45288ad09f70e2c24985290b4a4f9c27d87170eae1c3c9f285e4a6c31c6c2cb8113023a0ce42ee834906b60d9c00f910d262210dc9db531186c60ce41a4835b06ce0bc49af8f55a5ee3d5498887012422484c18089d8a6231b9c37993109eab28cc4fb8a2713c628fc22083730a523d5297bca3d148e2804527913713d93f161648e2a8e371c6c9b08113023a0ce41a4835b003e006c03792f727a63f14445894b241e0a740b289d49f8b4fb421b847f018a0f5409d8fd901ee3f129f6d3ed10d54f4e43f92e528354bde44692e527fd1c6e38d9361022604741b1833906920d6c1b3801f05b20b9488693b7086e11fc1ea92f7148a28bc4ff838b28414bde22d854d27a64bda9dbd1db038e4eda9e9c38b0b3a3f643a186d10dd213ec1d2841321f20254225844d01f6193c32a90290d9a0c841458ef124c202241c052f7944e21fc2468437225e4f4a38dd361022604744468a47086e28c41c5833914020d6c89792f689f7124c1c586e90e2a1ce487c871b09f54e2e3ae9368939750744e553698a5216942f15361823a4da49c59360a857170c3a18703242625aaa12c30122814e2ea128339285629145178a3b226a12341c593630882071c37586ef22ee1d744de8fd30b520a949c5870ea85f0e2c246859d26c6110437586ed0dde1c3c388875d049243ec8bf8fdca85b12347ec87430e061c5425381e121f550ae2ce8339284e12349e793451282234ca14c18f1ef14f3e51289f307da4f3aa13ca27268a28caa12ca471462296451e838b07da508e500942186024fd69fa86d507454d869b4811d06724ffca0d9361283a4d14a0fc29d1295507614e8940a8372724a0cc29d127d504e85d8fb8a7ff253414e89d6a7cb0a949c5c24905294da69b4811d06724e2c52289ff145e28ec1c5930725ed4e2e9c58a3313ea28941c592f727bf0fd43fd538b8b3a0fb49d7848d27164f4e9e789f2a75f0fb42ce938b144d4da608e8339148e28c452c8a3d07160fb450092f786020e8c36a87070d821c44965835721f6062c03081c70415044e97b811327bd4bde089810b27a53ff61b3910d2629362e2c6937e8e37071c6c54115816a201a089c11d022a042c1b1833906920d6c1b3801f00360bc408480c7022644349bd8fb9054a3ff2089c10b0692006c03682e5003e0ce4089931c822b047438d81149b1703dc124829a8e37042c1b1834906b60d9c9978021003e0bc488681d7021245dc14d8299036609242c682cd09ba4f942428d8b07aa123497e830105424f344a64115823a4bdc08583390692007c00d82e500da031c089c113038e476a089c10b21f61c6c9b4829f0dde43e44e18113022a0c0464451db8212476a988d3e714524d8c51a52f782164c728edd3af05311afe64583cf1925047608e851923b61afc808c93b054221ea35fc11d0a320ce4808921925e24bdc35f8886a5ef0474808941326214bc6978836725ed4c4698882b526b6486428c833927aa4ffc14e89d4a7ff505c9ff829d27c221d487d81c725e14ffe43c93f125e21d0c0e393fea82f0a744e653d5a7aa252aa0ac1c721f5504e08e901105421464a09894b261a) (ReplayFast.packedGroup 6 0x4a82636c33b18d95156463829d1161514ea259442a8a3252414e89d2a89f50fc14b544d887a452a7f3c5a11fcd365e0678d96a8970feca24c3e107ee205aa23d43f0046511608093e6a88343fc0809440a887510c1f483fd15e1510e40c83e51081510606e941ca87f095412b802294bf168c2d08a5ea87b090416a514ba2965042a1dc0cf28730cec6cc5437856a0b4aa1ac2b5261d3d961bc8f64a867211419d8828a86305b409b542f8b6250427dcc2b51f71509e2d085a314f5507612782b90b724fc413e541386da17ca282c2950a0a1652a08c2b50be950262909272a7ef0cec9035125887e44947b04aff86ee0dcc57f4b1386ee0dcc589497186e625c28c0c4930a5246048d5513b86a644ec23253ed87f60fdc40f53778a463eb29adc58b075a173a9aac2b3049e4882994c0f71ee94bee6a2904aa5ef148c2a852ed89b20dac26a51d98b6a093c8d1c295052e4a8c0809220a29b02cc0a98136a26f03dc87fc24f05720a5a7fec24f05720a527e4c02304aa4b0a656c4451fc1326618b929a952b1bac36e8fb0910f1b74375471b8b3a168c54a41138226166438d92fb0e360d8c25a833906920d9c1788cad096a1c6c1b3835b110e443428c8a3714560d2400d802102263f2464c8a529f9327442ce8441262a10e49d483d523462002443c4b50e360d24178836706c60ce44438cada3b22942443c4b50e360d24520802103ae006c0cd806f128e28dc51589fb05ca0bbc08985bd23ba4e0c8bb8a530b3a110465685db078a0efc1ea8fd905421d044438f6f0bce0a949f64cad8b32177421c888711b2018c0c78cac99334d5421c931498db43fc97c471b822610c497184b50b3250242ee44b582261c6c25a843508060d6c23f44b599321c6c1a482e506b60d9c178836326be4d6c19c8c6d25ee12d47fe844103ca27e44f282fd1f912da62208b6899331c6c9ad811308621c6c2cc836306ce177464c84df26be135c8a694109933044c218871b25c605a42cc85dd0a324bb419c9377279210c499480dd25c631b497b84b5193221e4442913710ed32669fb894513f226dc50d87ff00c605640678c98a7ef079422282a1127912d64f08a35096a285a636ca47146628fc6368a18a7cb0a9c81f4c6d888a079238dc1130b321c6c63692fb886a0d6c24183490042007c00d82ef05ca4f9497d83c50242177428c81d727ce3ee485d858d21a131b6636871b06724fdc9df8a2f147626f4510843f071a3d8437586dd280b3ec440253f78e360d2417882ef00420d9c63683630226166419c8a2f1476296422081e5149a4ed46558a45137a16345108f610dda1bbc388875d21f645fc7e953ed9f7204849875359a83e27528ddc5bb093a16526c5c44b08822de2636c71b02260d241ad836700420bbc1728c6d243243442fb858d056a362c21a848326b20f1409093e70a324d526c5c3490036007c01085990672362c24691bb08724ea42ee83d50a3222947ef874313961c0c3748715094e43ec0f0893f27c73d8449e51bb8672042414d81c721f64e2438b874527dd362e19c87fd1466289c4e68a1902be46ea636c71b06920bbc00d801f00420d6c0898d8b27ca4fdc1a4802106ce0d6c88681d722ee0bc400f8363067204247dc93ed054a4f8c63693f9a81a25129f1c94d054222326c5c71b06920b94177802106b6044c2cc93e30e360d2400d8021022616646c593f78872102c9d451a382be41126c5c34905e20bbc00f802106ce0d8c19c8109265a468c9c493b51b1632aa9f8d2a305294f5e2c7858b27ad4fb69f3858d19554f9e0eb829aa7cb10d497292faa7c710d42419359078a04842ee851903ae504a9ecc37308c94f5e0d884dca6b310d49ac53d388962dca9e8d2d923b54bfe2c882948e37044c2cc843125c6177428c871b25934b2444544b58b4e123429493e7062e1c5c38284b48e37044c21893770b3217749c1851925c61c6c435888d11060ce49e993c28e374ddc08984310b3217749c1871b0542044c2cc84310bba14649e8848d25fd4f5617a912ea5ff24e49e192ff126d4f4e1ea942c8e37146438d53cf831e237a9e3cf770b7d4f0e2188393077e450c9ddc2e522514ede0c788d2a6ef4ddc08992e311594d661ad9358a6ef044c9b0c5990a3249ba9a2c43107264c46021803f07894be622086eb0eb2448c08ed3771fb9044e089811d141931b629493e71ff646aa08ec11d18da4d6c1a482f106ce0d8c9af8113067228145098a0b1406112c0f252e18b2e093c2da859498db31b49c18113023a0ce41ad836725c14b9e1c68984a5c344345028a11142616749f1887b25ca4be4503510d8a3244328d1c59d25ce4f9a897d1a324213b761f092e098db044c5088c6d1412044c90c8a0b09260474502833927de1d0c38a90fb09e6071c28e85f10b1a280c1c689ef27de1d0c3748f7501ee0a6a636c113141212340898a13023a31b41ad8a11140a0ce41a489ef05de44bc50593111dba112c5015311a76a176423f89db25ff0f5417e93cca25f4f9c38b93190e8a10dc8978fde98db044c508811d140a0ce45038c6d2432282c2cf92f99406276c1f292e098db044c503811d140a284c220833903ca282c08e8113140a284c220834913de0d6c1778edd049e461c636837313b53b7650989c5135a0aec15382831db907969f38ffb26d1)) (q (ReplayFast.packedGroup 6 0x4f245128941142e28e4a22844b0a4207847fd9204a88b285c51c95190896549aa1dc5a7071a112c8cd85e6967f0074a224b2b9656112c59f543988962caa902c9b3147a52ac51c513b8502499a7fdcffb2a2939360f289ca9acb10cca584a7987d64812357d13b13bd0f7e357870883cb07941ef8a79148e546c5b48a272792286452089b50ffa0e347d886db0dd247e419d89f694f307949e483df2a36116453c94ef1c9a4f24a968441143a251c4dc8801019e065446c818f1ac939369e494ef279254b42208e4d28d6044ca1c818f127a24e4499943b0fc150e64659525287139369e4952d088254a408981951c9a54bc19d89f0aa5f3594726833b1356033c3f9552da306037c00e825727cd53be5298a2314020e3419d94d729dd51aea3585212a5725240c788daa8d7546422085e30eae1d6438a86dd2a2a078449e893328d61f82a94c441279254640ca8d652a4e287c4dd80cf1005549e29085e32062473aa92c7db118a033c4675521a79e253253cc3df2a3611645189457145629e4516893f2a4228a49b487570e06548e96d88d0aa4324fc26f819511a2063c72c4a799462515c2908a790eb618349b889de94f352ac53c551b820a10cca89859307265226a5893e6a89b2874506915fa2ca45348af5419aa2a3fec2f4517ba2f613d20f2d4ed07be5064a26948927d2546c220829d23ba5184a28833b03ca3d844a286ef0dd23f0c3ae86f707aa547681f82c108cd52264eb89c323ba5184246833b0b4e0e347b086eb0dda1bbc38787110eba092427c917f207d5136a44941aa8330f7ca44951d289a5062a8fc5770829513614e944d128d50661ef9489283254764e4944d13a14c9639587570aa60afc2f44b6d891a154c0ee81e7264a5452543c0e71ae129e65438b6d14f214848ec82a50bd12a1e2d3903f0bc60a9429091d9150d546e14e894ca2e3169c290917108cd54662d385a9135d545e2208445107d545624684f4830f061c9f35489a912544e2198105223e54461b2842aaa1f25348af893ca9130e4ca44550d831e1f6aa85c3eb2a130bfc82d5507a3da1552902c3792409541624985ad0a3e540e0d284b6aa033f2c1b6930ca9ff221c1e953e3a44613ca8ffc02107390f7ea3883dea2770bfc1f5893f13e60dcc23286f70e061af496581ed06b12aeea5e91a487bf53b48ee8abb23fe518c89d93e905fa0dcc14e941b12760414219839325c60f7ca3051c9887204148e443df885610f41ef513b938a27244e1843907264b8c082837305fa10ac21e89c707bf0ce41ef913aa3ff47fca7f93e906e60bf419d83530d761b9c14e93e2a9ff4fcc8ffd1ff1381529619d8352a3ff165c4e289c308720dcc17e833b0bba47fc1a9851b139e1b047e192190df65292a76d3571399527e1c493f495770e7c55d941b29da4fa48ee949f27e553f617f89d8a9db53b44e8541586760c0482d8fc70daa03dc3889415053553ee2d891989577522422b911e93132aec14e8988952b0e3421f8a9520bd53e6180905b29ef4e342564d99947a26cc50b87fb019e112c6cc54b180320074a5854f586ea0d4a8a2d1450dd953ce09b813929e300e406254ef9446201c4df945b1f6153b64e0949f138553ae1c4857ea98b531457283e310294d769ae8af107ba2062a74cfb10fc1539e1bb89f0a9cb168488154e387e62782a52c3d52949538628e843d263d537e37586ed0e8a1c442e0857509e94b4e11792d2a9bb02ac06f54bba9761192a6dc97d053a2ab2a6cc5b70be5535e4438f60a9ab0feca6854c78aa61caca638728a9a708ac2a954d186ee533e11592d2a99b148497d54cb867243e2a64c74525f1531e38a8f6f230153161ef83f91065449e1f591271f45530e20385d4a983006400e80c492e30ddc4b854bf9fa2416aa5ec6eb0da6416aa5dc6fd0e6552260828433291152e61c6843f1f6152de2909396a96b4a8ca59c263052952c60629496a7171bbc9c554af83c60d5aa44c59307364f9c00c9488a95b08b411588eca95714842d485e2a9530bec7d154a78e921c2c25b54a5887a119231dc24b0c7602daa26d3ff27ee4fa2339c1750c0219cc0e446978bf61a5c18344198826513420c54a39ed226b2a4fc38b06760fac17d8373293d52860a28dbaa8d30ceca348f74a93f0e8c1a986c10da9527607d949b8ca21812a4cd10f06a5525e037813aa92b0e2c7ba549386ee52462908550a91f0e2c8e153df87da4f7a874d0e90b81523611592faa917095414a46858b521a12a3ed47d156d52260629430a90f167c52754859276520e14e89c4a90327ac51d83eb142151fe98383f713b551f61fb8a9aa8f740fc7e98a82a55f50fc14a4b5f96be4c1ca25883d255e2d625afcb5f27be51ea5afcb5316be0f94573547b960a0f645bc46459afa39d47598ded0c8a3b6a548c59d0b46167c548547981ba09caa3bc37706f22762a3aca53088228aa37ac33b0de951ce51783e1142951c62d882b528220db47e5546f86ca0d9c98f546d853a24caa2fca1d100226e4a2f946b871a3ec29f4d3e9127151a6209944d81ee5132a33d453147628841f18804a8cb168c2d089aea8c724dc14e89c08deb119437a8416a8c324f414e89c6a8bf28ac21f8a1ca8bb51743f883e313b951761fc83df0fed516ea2b8a3128b310fc5115457888a110450a52a186ea) (q (ReplayFast.packedGroup 6 0x126c96042f98b3a18ea08ec44b0239093612681e528cd093612682f9146d440e21e85f685f30be41268941142e168431d42f9849a0be2821d04307a531b65f5940896db0fec1f087e893ab04742e1424d93aa512c12646af8a422db2154c38b023b1d0c3a086e91ede047420a424d93aa1abc12682a9143a16842e18a1d081e1d0c3a086e90db2417c9be945e85530aa412686af13aa24f42d08611129a16fc88189388c23168430842a98d5e2754154859d2a4e31b4465510386765322880c59d1fbf511c2e142a9849a1abc4ea82a926f603dca20913514450aa612686af13aa519415489af137e1846a168f9885532754a32848d049a1abc3088fb11f320ad415480f7052a3fa488181c713e2286c19d91091fbd3ec65118807274e0e347d842a9855210e47bec5991583146c2ee4611881e10f421f945b0fee0ad47be85f7052a1d0c28e81c70e2a5452154c24d0d5e2754560859d0882549c30882a9118918469bd910111990aa622086110b3a50a44668765282a0aa42e15429891a50a2154c7430e821d2c38186e91ede1bf4909948f1fba119c232813f0552023483f54478e821d2c7b786fd1fba119c1528153261d50b607b9102849b275412683fb0fc2275412683fb27c30a743f7424d849a4772880c0f722011d4e2ce8752a78b271438193c4849b1abc4ea942d049a43fca2380f7226a24f2126c259091a103ca2d93ff0b3a51849f0838d021650ec81f80f70eae1d649f387390dba05c404e83d3049a194c8c75447853a54a2a16c6af13aa45349c553e1854a0a5c9e6c0f722694e2e49e8933087e0e347b487410db253a28a6d465053a54bc4e346078c0e129a3a7c9f32416277a357d14d13aa079435791fd28e64e2ca2d8a311456123449f89f3285a3f649e6874b06961d3a9c5ca2b127e0ad4a2082951362071c7b487430e061c54a8a851d0be616dca918a288d5f00549c5945b14561abc502538b93aa2b04082829727160a6a9d1d03f27461d629c5c105038e0794a3f82a508661674a2685c30e861d0438a8f6f21f63f7419c843d085145369c5914ca79f461c8dd9446a3cf479c3a0514da79e506c2ef89d5020a10cc14b82a527c224f449d83e122c64534a8753e1820a0a5c1528433053a51848af89c4a79f2b049c5d1fd283527569e781e5167e27549f0944122ee4dec95180f726aa16ec52c844114a22884526938b20bd4f869e781e5294651ec07b8a212876417c15286ed052a1c440e393e0a8f7110414b829b054a071ca3d87570e2a4f86528848d27c213e2a51c9d5279e0794a5180f7137a288454a8804a9473e6452c53cf8e1e07948fe8a2e9c9b0ae42dc8e4ca3fb0e4ca89513587c25392824d1a106761c0437384169eef0cec97c4ac18e1e00545608a53129a0fb49e78f7695830054509498d95820a744c6470fa84e079451d81e51296546c00a9049049e09242c981e514b2079452889bd091a16a489a8a2f0716110438786eb27c2104a89ac1e514a21234082843308560ce48fe89fea0932754a8d81e5002a359452881e5209245dc0e39135145d41260f28a5903ca26f451794a301ee41241528295038e44d69f09134a947110414b82a51fa61d5c36893072a1227aa6b2c1051aca4f9a4eac1e513aa252aa0bc5932a254126220948f20923f4a00ac0151466528c00a94171f7203dc08294ef28820fb4a968a8529ca29f2a96c5a3144e440c50c54ef802a2822a0bc01512860054a0b54a3802a509e0f28a44a83b41541bd53f1853a27224eac29d13a94f8619d89fea7bb14f490c835f0ad5181e3838606a20344048d253b783b654528fec30127c247f427c4b6d96da1cac3818715239e4e860f09514a36f4e84a8a4f779eee17128b5c43d0a3a17e255dc20f236d0346047854f042a3fca00ac015142e0344a20801505f20f6ca138a37128218ee9db94fe85f3079451d40d1940e00569ee941d01a20fb4a208fb9020a03dc15a9465002a287450a848d0716448437487150e721054124843d052a17dc125c1c70a3a13d200ac3ed220628ac4d8848d07120fb415a877b1ed21d0c36887150e7245ac1d182490496025c18082f906060a5400a81c70d720cf427c40d1a83a4f74a208fb9020a03dc0f2810b144228bc3c28a51137a4c1c1c4843f20be12342d794ef15764fc437582f906060344369870f0c7645aaa0ed3dd1f72041407b951b140a280c1c6843f0b420f8482f93f10dd6032c3a2941d2945546e0f28a10a7bb4f744e5527ba4f63da2a0fc5af0afd4f76a42951b283e54b41f693dd21fe03dc2e287430dd2518482f941aa7bb4f74a32952d053a24fc49e952f9dba0cec9f4552d87da041487f829d126624f47b483890e861b441d1830127d1507ea8d81e5283d54a649a89d1138e231c2d09527831e53faa8dd48513aa0fb44e889c713860e24a1049d583ca2752a7fc5bf1eef3ddc8e74fb19f621b643a054ef8b5e033ca77546b8b5e51aaa77c43f27e153ae17e921ca96316cc26f85d0a8d7033c9f84adf86020bfc56f52cba71a4b2aa22c31509a52b6e1808adaa7e353fc20a4adb85fe2b6a831d0630e0136662d794ea83cb07946cc8a32a3c347843944d9983ca366451b5205854a50ea7fdc44b0829393612793f125bd3666a8d81e51c9a51c422c8a3d144a3fec08993c913ea0ceca968d989ff7) (ReplayFast.packedGroup 6 0x26441c5848d137e2e7450046af886e161c2ee858d02ca2634357893a932f005421b857f0b0e2b024c8c59d24f915fe27683a31aca15fc1268991129a167449d8b4b285526461268d650d5e26144c8859d2a4e505446549919aca09343578a37130b28c42ce93a6908b2cfc00a8165086e45dc0eb8019018a01bc09e46af94261674a9388cc849b26142c0824c8aff13b46b2801502ca0e8c4cb89990afe21141c589908aff35944e48999002a05942bf8bc1137e1abc4dd4bc18b4628dc35785c30e861c0c90989e8946f0e2ca11457f945a15fc5184999933224ea4e4c01502ca0acca1e4999946e283a4cbc01509da05941d185bd056a51049874985802a059421b82b505aa430422a92e4908b265c4cc857f9fd6261415292e889db4774a4284ed049e09241d18845091a27249f48301053a24fc499838b0b4615fa4e4c9c9134e270c1c58b9d8b46477a5aac0cf1af913b68ee94851aca13b449f8b4ba82a24e2276c29d074613b49ff859d0b864f143a14ac58b720ae48d14ab585723fa2524d17f2a2928de3578a1293f716ec26a49858a4235147ec4611871a3eba1d1c015086e0e8c12485870b1a095c1278611130a17749ac8165131a28444ea89fa942b0c0451b49fb93fe29444de8a2f14b20c04246838b0b5215fa4eac165086e0414a79498d856a0b542ad85f2930b0e8c2c38015086e2b0241dd09f231d1b6e14085d08c23005421b909b0a360c2412782570b0e092430889d502ca53cc07b828f020a261416a883b21821b6c1c592e5091a263421e95191f7d27568ee8015086e426c28d83090c2221141278249091a5214a0d838b131a54642bf89b1860253f24c6ca01144626fc180941e908b164c00a8451223d184612782570b1a092400a84371f6e51bc30889fb143a28344dc8301071216bc2bf848b14923f0c7f489b1051e53ca308c593131a093c124848d108a18441c5942129fa4fd24d8c47321a1184650a89b10c223662422c48d13de280c4d6893b140a276c2d7833b071a0bf43048ea30e021aec42246db943a294c4dc88010db628aa4c8c8af126d2636229911e92a7063c4824845a95e468240fc70326e51ce62908fd687471ce440f88451aca254c5c48b4b17822e741c4830108960e8c36786e7082a03dc5aa495393fe505451746db88961b6a422c7391422207e4a993c916aa03dc082898510760e2c4c68add14a6207c82d86cf0dce10542258845009e24524c6d415140227c41c5844b13a920ee41d8a031426112c1c6898d082a1bac37f91a127fa24ea4c6c9ef05fa276a4c2ca05130a28aa4c4c5cd1c81261650a8611293d254e5aa80f7020a254c515898914a62614562829d132126161c5844b082a1bac369905b0602536a41dc83b16cd254e5aa81052836254c7ee8ab5053a26124a9cb5501ee26344a98fdda82a4fa24a9c953240a47624a9c44b071a271420a86ef0eba3ecc14e8952931b2634a0a8ab3053a260a5aac015086e522257ac5a72086178a36dc3890b5e033ca3583d301ee1b6c09b86d1211929de35986c6903f2bd45368fdd103d20ee5ab8a7716aa20ea7eec44b28d52d562258b15871a51aa520c5a708960e348cd85e2946f0bfc57049d5882a1bac369905b05fe2994a35881293a30bf48f246118602184239cc015167e10dc2768165056a0b5414a81d7003246b4062813c8c7711542fb44ed8c761ce44a384ed1276505445789668e731ce44e8838b071a2d5a4e8ca0d15ba0e8c14e86d511e21c1c8f247398e720e2c1c6829d15691ce6a419415053a22bc54c463b85f2506a308c2ff15b113c60b2943489db0e2c973430387160e345ac42f9802a10dc22992f325e24cca0f2c439078100560f28a3303ca290418180150b1a09242c982f903ca544c96093a5144e291c50c859d16d2170c1c687430e821ba438a87391ede3d8427884ed22f5005600a830323fa0be40f293a5144e28642d08611087e0e344ea8a46802b07944e882f9002a18ec5238b69144e16745048a19071227524e8c1e5002a04142198297054a291c504915f14311c3e153943a8c774fac1f08b5486070794a7642f9a84e079618181e5146d093615a85410be5079612681e50606510a126c24d03ca0c0c4a082f91479093612683030b1a4b044e541e583ca28ec181c1e50c760c0c9f6885d07f22c52181c63b049a093c0f28a51128e1c3c529830328ea0a7488089d08607093431d870f14a6079452883030872164c082842b06723f643a186bd13ce27ec17e93bc8e1f18ec12689470b1a0a7496089d0860718ec387830307da2832181c24d049e1c3c31d80150e360924085878114a628347ef8a2b28ea0e2c98487430e821b44374873922823dbc1d2948f091e12441818fdd012a0524a4e4fdf849a18ec387801514a6164c0828433223e10f412b94f324da3f627d8c9ed2416280231dc24d0b26544c31d848d049e0924a328fb1127e24f4499944b071a49ea7d8c24d0b264534a89858d2582516c127863b28ca07949f8944b1fbe3ec44df53f1a8ca51cc9d3d52711a14e2e1c5927ca29b4e9c31d824d049e453449f893d07c24e2a8a6d3a70c760934127914d27e14e9ea0b824ca6fb13cc91184168c7707941268249049e12342c995130c754b0615a9109a826504231dc9bd144216bc517843f071a1ce436d94048937))))) (q (q (q (ReplayFast.packedGroup 6 0x162413c509fa31a0152846c24f22214126381871522da40e6a8a818b038e081a813c519047a15b27f5c22305a13f7e24587570eb21d6c38187050c1a4db27eecfbf03a64bfa7dfc51722253ede0478aba9f63133c0da4f5581ca3d5266fc51519bd155e219855680d3020403441038866040a7d7c43122a93eb604f80dc9f3b021481c4d09837e34227bec4b32362409c0d64f5582822dc2788c331005a014a67bc051000a06a238ec0e924860cb47c7871d0022000c67b4e93885e3a4a76ac40918913b267cf89e69d571c0c2564ea98316071c1024ea380820c2a749c453090539860ad84669a47348c0738d7c9caf11047e94e4ba2ee0acc0f882d49c43162c2c680b09c3b16442c482769b6f193430a4da787ea0fc440b4d8b82ca43b25c9c13d027202848c94a599b1629645c94d9980460404a274d65a97a4d8a6a2c3fb163d33c6468833b1195339e46688c905f6232a66fc5370a192f065e08f10997b3b5c77485e11dd92fae0e1863697833cb42f08f3092a70d8c26b41038206254a5d5c2a51ee52e7601990ac832700740c94b8985ca008a5accb591a0a03a467d4b71812603525adc23d04192d6607380ef1aad2d4627781ca9697037413c42f38b2616441794b3f9d66070473a4aff86d615ba57bcedb1e0e1784785430386063d545ad4abf957e15ca562c5bb158a165256ec02900a51ade27786b6941b28347108e1295b309e4566c0ab0b292b161288ac4941b070c5064ac584a6008a560cac1102a0fec5734ac187ea0fb440c4abf86c215b2551c15f15270dcc2364a59888a2dc2529c5b50501294675a81c11cf1292621c8f67004602ec1e04a37946e2a8c55f83eb159928dea3e83f107da2a7a426d517109a112c4204a2ba6265312427c84f143b10fc4254a0d9c42398a4f3c0410189275658d837316a126e62da8274933310dc84d4997814602942ca49918a2e426a13ac25304e926362198424930b028409c49698b9a3b92491c923034a2eaa4a9c39b084d251e2e0904b290d23664fe837313d1221e1bc8aff15b121765f59272907b145c400c4370bb91fa62908fac8fcb29248ab424d857e3dca0cdc24d03360fcc1ee8af68e9f0a9c7b944ed87fa276a1d1c3f107fa20ca17cc2f912d20ff43f442f987ca0fa43f2424d96b220f41f38aea8337208c1ec8848830f061c1d18599002a10dc27685dd0a360be48bb81d7003209341278b3f25464d542cd858b0b861d0c3a087030e2a3dbc0cd871b9002279c02788d885f30be41269465110e170c3a187410e061b6438d848d13722174515471ba8ca1d3c38d89ab241626a238dc71b241627c430887f2910f294c24693c71f612176400861114391c6e3f8861113b913b600a8437074616640c385dd0a36093438d840309da29444a58a2113d627fc52c937b05fa0be407b8a2f089623740c790488e3700540b2885c89db061c00a8437074616642ee851b049a100c5288a21100a26f44ff8a5909da0be451744ed8b5e0e3419d844b0c22221c20941878e36093c27681868e37061c38d946323ba4cf43a18703091a3ec4905859d1272549c465471b958a13b2322c9c10ab3123490544eda3ba51942df87430e0612349f4920b28c5066e2468fb123024f3c4fc920b13c9061e1d18015086e13b40c385930b1a095412783c1017a46640cd82851c621c6c9d48efb0aae294419d8a2e8aaf04142154187a6b200540c384ed0ab20e8c2cc82f9167e037421b85dd0216191479c83c7141a162c1ca935b237a174c8cc83490aae15948ec81950522098c8ee8953130a26342778e611d3232f40df8cf103d218da322cfc30b32005417c8991167e10dc2ee8645024203742da91d91f3a4f9c14d85cf0ba60a941318021038e42a42ab856506920c8c23f843d1332265c46c818f128d266670b8e571c96393c6d38d631c4e391410884b3028e182a4cbd3ff114a14a4a0c4991802a217621b8383090d15662ac935885f30be400a464582424dfa1bfc54f06fd156600a84370a36426a17cc45125c5061e1d18599002a10dc2ee84ed132e061c17c85930b1a09541e085f303ae15644c8829885f3005421b85990bba061c90d8b3f052e0a5456280e325460be42c583c102420a1424390c10c890be600a84550be9061e2cc8015086e17740c3858d08aa26620c3c015086e166417c83c1030e04842f6d16f0901061e00a8437030e17b41c1847e85f3275400a843705722cfc07182f90b3253ec2ee858b072a0ed44cc83490bde283414882851afa3c2c77d8e9d09de2a4c5c480cf10b9283600a843727ce0064a4b49d5802a10dc15c8b3f01c60be42cc85dd077e0f1c2c58395069226648cc82851afa3bec773805f05ba2754090916e93ab042c7ce93e71b6e38c40b8918f013600dca4d499988fe15642f84997802a10dc7be83a293230484243498d9d263b547558ce7005605cc8c849859d923aa466f802b02ea46424a9ce1d1c9613bc72b484588aa11fa179c2f3287d1c6e4a989808aff0b8c19144f1891a13ca276c0150746100c9ac43a389da0e8c1278844874715fc1d184f1141a1c6c2df874315ba4502278c3a309da16f427880148c23112c30846af931a17722bfc48d002a13b40b283a3086e15fc12485870b1a095c12785dd132e26344ea86af130a25342ce938b285526164c2838b091a) (ReplayFast.packedGroup 6 0x308c6238089012217642c08c26985708f42cb828b17c20e846248c23188e022404885d90b02039c0778bf5180a029c6008c2782da059c239810b21a204ec0f98c2d2176402c61f4c23847a165caa04bf78ad231325f9cfb1099615aa5f8c5970446157c2738bf117e6184ca0c90211e220cb461084cb18a92fce2cb84e7095e160431e86950d622fcc5fb8c2b06c60da42658c2321a2309c610834b257e0cc456b844b15c530ae25785830b021534655825901a601e40a7814d0a661d4c5ff832d25212ffe2cb89ea97ef12bc62f8c2b1cca132c6334bf3a01a18f40df90e524724094629829118692fc62578bff17ee2fcc78884cb0c262fc480681bf24712f862cb828b17c10e862cb823d074255062b4954087430f54048801f002e176498383a1090d55260448335070241e402943a18b2e16641458167188e2f84085808901e20e84188c3111881545ea8b8848a60f4c1ca8bc5970b32545c1eb83e11421545e2cb951707b628ea82ad05506f9551e2cc820b238a42daaa2d1bf236a082aaa1c597047a55061458c4caa7f0a0c62651c58042006c8e2553d909e102462d553b86122f32427c03d109d54e62cc8308aa6f2f3462a83630e320d3462b541f8b32030c0b3828b180a03bc5f048ed80220c6a433ce33037e39e2431d41f198d1f761af9536822b045444647cf8fba1f3a3efc18b25291f763ee815f02b2218a3eec8ed02ae219a3e7c7df0fba056c3e750d581ce4352a9bc5150a7615aa8aed15d20b5134e2c7858b09a554d61bb846c874b0e241ed83a4a7c70cec9f184129bcb37940748d729a37039c68d473b804e1ceaa99d0df0ae5423e811908f01fd54c628c909aa78f16849e39210aa5f54bc0e792aeaa5f008c083944eaa5b074c036820a88bf16c421e85f5054a117c163552986024842a8dd51b18dd53ce196833129e5549e1968c10aa47165c27454e7a9ce287aa8fc5970b321022a79d4f318c9546e1968c6497f30cb46314bf397e62fe45fb80891cc94c1e2cb8599260e280a5fdc089010e30ea5f9cbfb0ad22fca0d5c173037e06aa983d307142d54664698a33031e250233bc67706b1545e2cc8a069b4f04149bd484981e2165c6d38848aa27443400a5099a1320662a87c7f507e21fc26d3c5991b4e20caa84c51d1f7d209e17e8826a12342448ec550782ca1202a81c1d322ed400680084a4a9e73174021884ea9df05cc0d4c2110351407e0448f10909f166480f484d909a213c42b54e98b7609f29bec33b26f9539628b84990a1916b62d69502a9b7145429c947d0ad5532673c8d8104b63b7a874c4930a3e43a2978c29321ce14128fbc51f25e247daa62c2232071436e2cc90da95b309e456c80dca97b0ad4168496992d23c9aa57d1412241527e2ca84dd030a527aa51c1cf0535390e1978e42a14f0064853549f84d606caa4ec263244d411e0cf9046a937150c96e548986623afaa43d50709594c9e17d93269cd30db41b290f29317262c0e081bf1c51262e70d81c31cd122d645a822f1315520e043820f00f551fe0bc8d4aa4df1664937547d86be4c7a821c44124e540fe1c485a7207e11141eb9042a8f710bc21b8108a5cf10e49734f9580823e52831c38b091a0c04252833b20c551d690983f1278d51ce02083be9f7b3e841c48fbca8d70e348e6442388460a6a66fc51703a60a6414a8591015a108428846618932337a0c8c6650cc20642a2fc0a1014a109aa26c4390789511e29b90f2a887176409b544180fa0152a1ac54b06da17d2a16c4411ede1b9ca8f85e2a857100c2e75427831e291267fccff0aa9508e4da818f1265507e0e08cb4a77b00ac9de54198056014aa0bc0f301d235f2a0ac0f301d235c28c8c0f3232150160dc81b504d206129fec01d017d4fc604d80d4a7db265c05f53eb886a34f29e7c09b01f94f262078108a78b0ba41865005a00a08ca916d22d0bb94ef60e1805087ff0f341ff53a985be0c729d3c02700a519c60ba81db0ce1229e02e820f03b63fd234ec69d0c51225628b89988fab229c3ea815f11294e963fd87f7088a201a9d1c2f305294e2e0c081b2a6eb16cc0dc4899801a004c0ce48918a464cac117872e8fa722440af815b0fa52246404815911211f663ec8acf1022056444c47d98fb222ac0ab88568fb3057c0ad87d8a6e71464103536d885e114c2135363887e119a307c60f252d134e29e84d2a6ab0f849d143a9816a0ea299ed511084d4cce219909aa65f148440f91cea61f0dd417e855123da12927f5cf731fd64bea984c521225e13c4978c34b0aa13fae1528feaa1e3054487852e79ece0efa968d32f0a76142a962c70b0eb5136e26d85bea4fb0d1c212527ba65640c48b6526d811e3fd281cc48d0e0e1c4481c84a6975714845d582d504464bea921d37509e548162598ef6a3cf08449685093811e424a302c2dd006e18128efc0fd1b6e014a8ecc2df063546c604a813f01f9428e22f814521450e8601483a0a12b053c84a51a38a7214328d0c4312589466e36886aaa32303a46b1518d9cea096c76d517f810e0152882c4991f7d37be2c6858b020a441488f438f81260e3c1e94d7f9bde35fa8bdc3390a15457e9448014855f1a2c1575155a3ce4a5a8a6c3291e55444e2dc8286a08b0fb482242a988820aa2880c55319ff33fc2e050ed9cde0f3c73b50ad8b22)) (q (ReplayFast.packedGroup 6 0x86c02e807b0c5618d47c786130d52311c18f84b318fe46d40dc8c7d04b200ac02a8ced18ee0f3c4769094863f017410d8c47011218cc7ff86350d520cb4301831f18ee33b463f8bf101c1311e04486350d520cb42578603063e31dc06e80e1188e4b6463e41cd84820764122836520a2323484186a1205641f4640821b09de073283ec365191a420c354861d065a02240f8938b18fa00ac1598055190e311c1108c77029a182a838cc8102e22d4610d8b50a0a312bc8288c7f03720914271827f19094146259903d86da325a81bc6cd06f5408619290b89fe707c48384fb1810e4ef276ac4cb03690c7e1e7831e9bdb00346408321095e46fa6a9c1f1048134ee12c81b299db46d40dc8c4718f9036616e833e801f053412d800b0d4640d481d800f035d002e004800b01b132ae2a7934898e331dc1378c86959b02a456645ef859217ba634c0e91861319e1e78c3098af131464a4c538a9a091a627c32d065e323c2388c909897017410c86a2988f06fc642826718fd3116173918898873214620c26718ed30060a7814b180231da61acc830386023c10a854f237e08d40ed8c8083bb07741c04183830606040bc820504160a5461a82cd257130d60c081790416176c0c1829b190206c4257801d027a04242078c35191e0d7c1ad8c93191a0d840718c9718ee13bc1e79088986b060400e8c7b03b232040d88171011a310464b821b186931060d892bd192930fe1648c84986b01740e4902b0c5a0504618c0e318ed30be7c28c848e3f0b3c64246b181120152223cc0f18fe023c35886c50e3e40a4196838103ba12bc8da41dd865a4204841831f03ba32342238c2d86ca324a615c245047e074c296c36502250a361318c8484870a342ef81f110e2090c27585470a9a14b464b4c2780ba4a3a611c35f1925303e047821f0382301e1969240980b0a4463c4c03842206743198ff302e205dc34c81d9190214bc14884eb051a4f9a16ccbc30bb9077616d8c89001a0b6410a854f011e18d4319907f0d1e19d40ee852f095e12cc63f92b318fa4614170d1bf1901077616f82db05c2004c04783570d761bcc27c81dd157530068c18c78898307f48de44bb898212ea5ffc54121a20d7c2b74bf986520cb47934ac195824f7c1fe83f710692fde1fa83fb16b92fd66f680ed1aa52fce7b48a8e97cb03b407880f319d92f1e6098c0f06a22f1a5e8c085206d01b600c806d04092f363f0886b016a24ea5e2c38d27c51c9e8cf8d2e8b0b161469d834f191d16161a8834b191910ee044907d0d6d035e07480d68623118c19583808163165c11e828b016109ee22a90d081630c440f9827b0162165c2cc823d0e4e2f145f08c2d01ba2fd42c2845b01ce00ac2a68383188e0224aa4843b18912f2e5fc8c6a887711cc5e5861308752f2e625814f0126017431e862b254e086c621836b189d2f160968bc48e4f1c9c2ec951f0bd91c9e18880b10b2e166411e94f117c21616a8b840d189110ee2cc8f1106123102188c23d17960c442c2823d03b21c9c08585970b320a2c061843b17c116162c2808906e20c4428c827b0316082c01585970b3208f40ec828b17962f3403286232052185c02a81bf183e55140c08bf3095e310c5ff831f07d23b525e6c5970216507a2c2c597047a0a2c5fb8c468877045c0b38c048623165c11e95430ad22f342cb8599047a0cd41458ed484f7165c2c28bd104f60dc418895430662157c21d84e68623161411e8bcb04f616145e881f1238a08f40ec854d18020c441a88597180d0c4604490550e3109ee2c28bd103e21464aa3831117a207c42c285970a9a550c27385690abe12bc21d8bd3186231c4194821b04f63182188c58506222f4c2b48bd6862308f4058831117a2300c0ec807d17ca4702601c5970b320a2c8c98be1188e03c48198c4897cb161411e8be51797165c1458bca97cb165c11e8be518060d3c603c28b1881300e2cb828b18892f962cb835b179b0a2c6234bc58072031a1d0c34b0d6e13bc36386b3067d0c4611e8311010a01f4601905117890c462cb8c2306220e84aa1855f09ce2f340fe8c0f1826213ca934bcd8b3210ec1848c0e887707640f8953918b230bc62f832d04363154a9b84cb06c6187c6108c570cde05dc5a843a1862202c42cc823d03b2161421d8c27180e2f341d087270216045c9678be4984f07c48e28c018b3242da5f8c25920792f5602080c697a308f421d43118622161611e81fd0877165c9cd4311847a308c188802d0162153421d8bd3178e0cc41d080530c3a1b34335858517a91ade1a5837c8b0b0d941be834b17a110ee0588597047a07642a6843b2a860cc419484e70abe304c6388c61095e07c4618821b04f70d8c13d8c688877165c9cd802d0b320e8402987270c2a042c08b8621259e438c5f443a18b3203bc8c98be08623165c1458c0484f70b741a786b68163165c11e828b0162005c188808500fa301413d8bca862302c405092d9181a00ac2ec85870b3208f40ec8311018610ec09c4311803e005c2cc854d01861cf40b6810b1796116c1c18065188e18a4366838106620c42058c5870b0a30040588c2b047a165c14592d9181a0e846118c470112024400f8017003a16641878bf1189930066158597047a0a2c5f080a7184e30046029443021a1f42613c23d0b2e0a2c60083a11892) (q (ReplayFast.packedGroup 6 0xaf4158400f8e3e31ea006c00501b9002e0a290b4800b002c649903d0016324c00680050356322c2688c7706be323c007871d18f5003e023800b1926004c641835f191e00142688c77048631fc00680770356322c259800f190e0b341968365047e09148d781bf191a15343538c7d0d3207c4069852e808f002c649835f191e06ac645824318fe003403b8c06802706ac645824318fe002c649835f181e323a002c00b192600340d58c8b09a231dc1e68c91048631fc0058c93000a05040a68c7b190e11cc1b68c9706be323c60790e11905001630084d118ee090c63f8013190a033c12c8047190e06ac645800b1926001463c80770d4618d431686170d1e40ac02b81a30342070464185ef0592325c14882bb1902177c0e4853303b2314a0d1c24318fe001463c8077184e2dba02bc1a5062e015a009c00b1926004c81e40478356322c2688c77048631fc03b809104b6004c64b88710d4618b480a861720760a3418b83192376090c63f80910346011c2ff428d89a231dc03b8091202a1a8c81d9029048631fc0d5828d1915004e1218c7f0016324c0d58c8b00ee12cc30086a3205240ec0d7801306be0c741968c8e8c03002c649805f2309090e0028c79015e007c00b801d178606cc0da8ac5097e3252006c08906be323a005c01d001631fc69d800b18fe00342688c77029e06ac64583cf000a31e403b8091048640d402e8b6e84870074121400d801631fc00e8601001a090e12184af03690036643864f0356322c04884d118ee180484a86470d52002c63f814f079e001463c80ad00ee007481a800d064212bc43881bb192e09dc2dc85e10f6d193e0d58c8b0122134463b8601212a191c3548641001631fc0a783cf00ee193c81a8c4b1bd9193e0028c79015e2f0ca0284af04851806005919f18fd002e2688c770016096c3278c86801706ac6458601192e12cc2688c77029e0f3c03b80910486002c81a464f8c9e320c300843d04b2321416490b7057518063278c8309a231dc0a781ab19160f3c0028c7900ee02443008871206a226412d8c7b190e0b340808166913318042688c77029e06ac64583cf00ee02440749018835b12cc0e081ac8c9f021c2688c77029e06ac64583cf00ee07040d684b3192e3254327887180be0d9c646464f89a231dc03b814f190a06ac64583cf0122406481a80e9233a096412d8c7b190e0b2c83b41ada1ee22641904005800a325c3008005192e134463b814700b606ac64580770c6a1aa41b3836d06c232346498c8f05be0f3c196831a800b06ac64581ad18fe12cc2688c77012200140448c8f06be0d6c649908f191900160d58c8b035a31fc25984d118ee051c02d80770c6618d47ff86a910e2193c64181c1246e004c0028321019e3fc2327c4d118ee06b463f8871190a096c64381ab1916051c03b805b0c661a6432784b305920aec2ef85330a9a0912602d083191921c60d58c8b09a231dc0a3807700b618d435486331ffe06b463f84b301224054146c28d202d193e0d58c8b035a31fc25984d118ee051c02d80770122096412186330c6a405480b8fff0d520a360d78013009e0c72121c1ab1916134463b80910112323c1af835b19263e4464641ad8c9e00740d6828d036506b626880f71c42007464a81ad0112021c6478c83036641d41298277059e021463d41ad992a12fc8cf81ab1916134407b8e2118ee051c02d80770122007c00b801d178640d41e68c910366094c56282771ece4ab20d5c4d118ee06ac0a78369192506ae2688c770356470463f8c8504b6321c0d684af04b201dc00f801717863014641835d0592323c15d80890bbe16dca1f8243037e325463e84bd0986165464b80af18f2016c31986990a6a13ac438424389a231dc0d5825b190e01dc0d684af04b232146028c8305920d7464780890576309c640829118f2016c0ce863302e61a641218c7c980b0dac03b8087035a12bc0e08c271902134463b81ab04b6321c64b928f1806016c602528f992e153c8e2c35d191d47068cf81aa96df0a4464041ad803e0c8a0d5c01f06460da464984d118ee053c1ae8c8f0112024403b8363191a017c81a83cb192240543198fff095e03a46428c7b192a132c2e68c7f081610245b781ad035611e41cb8c81038231f41e292c7190546ee02a8005034d467e00e8d3aa313194407f518586ca3232268c4d1190e321462bc26501c118060448361191d134605382a501520a5a266c4cd09a2165203bc601192e01dc62b80770c9f00740da460180ee00740d98221190e0a3403bcc7f043e325c1b38c8d06d6322c16f836d1926085c64082111906087464380770122007c00b943f052231e420880ff0c9e195435c834309d621c463e8173005618028bfc21f21cb0d8464b50bb8be2162428550b7a63e0a2283fc15101c209946434f1181ba31da170c0210645034e2778c80801309449eb91ba80071504122836d241900060a6808901d2000400186130c2e1a7c31e80d30012004483e8c9706d6322c8408c4b095e0b82001c08917863c4464482e700a60cb46458c9509960c8a000c14d0112000400380030056034c63e86470c8246d435484af2102322c2678c9720fb08843514ced990e053463b80e104c20a52623c1c122fd2fc604280f300a50c7e18f8151028a321c63d8c3f17864ada18fc32d0112) (ReplayFast.packedGroup 6 0xc62003c083069a104407e86550ca21ae4312833d000e019a006c00d1d36078c714400d83d2077c70f40058a96000e1b385108003011c645800106d200346494001801e323c0238c8b0002000c63f82110382021c0028c89005a0cc4317805f06c63232002c04719160b8c0078c8f008e322c000800318fe0704043836b06c6325c646854f00be0c8c25780051806321a02bc02d06621ac2007c04706ba322a002c001000631fc10881c1010e00140079016808f011c6478057000a037463b814f1845015e00280dd008e323c8728001000631fc63b8047191e084404381ad079e308a023c3150002000c63f81c10485004e0bc918a800700040438bc30006323c1ad8c8d00be011c645801305be070c64a836118fa321464b91b5201e3fbc133825f04d2085425784bf190e31dc2ca814d0d4640a418e9023065e0ca46498c911912313c2e69270808f000c8e240138006323c6118003191e00040028047065e0d846488c970026085416f805f010e0014351902900ae408c268832080af085404390b50cf2184c00284af236a31f49de807718f6015c6344077842a11f481982bd047215341c2404780be000c6478001010e0d8464b82150392180c31784af005646d463e40138356053c6184003992a00040018c8b002612bc2628c97042a153c0238077038631f46428447201e3fbc1338533190e31dc2f0814d030501de04381a1004a001c015908118fa1a9c0bc867f032e076411a40478a9e0cb404386130c3a1a7c36681dc8027000c6458001044646d463e802b0386068430d867f186a06040da40038996034a000cc83192a00040018c7f0996068a001c047190205dc10b8c850026323c0448c830002000c1b4836306d6324c6468c9700ee41fc0a78c7680ef13bc02e86350c661a3c33a852f16a215340ec8240808f011c64281bf18fa004c6478089190600046a9924d258e0da41b1836b0a9a0b3c1648c891926323464b8c7b190e0cc402f821f02863e0a023c013191e022464180010006321406b804706d20d8c1b58c7d1926323464b817300be48e410f8fff00ee067206bcc850026323c0448c830002000c640805d042e40947ff83690c66324c03bd07f244a31da023c013191e320c0008d53258e0d8c2a68c89191a00b4198843a8027320c1ae8000801f096412d8c308003322c0018c95001e00042ff9075048a325c647854d002632341b28c93063e30ac6404013865a022484190290d920e0435b845b19120c241db8439192205ac1888c7a80030004001801318fe1c7c63d808501ae323c03b8c9706da0d9c0238c93191a40a402f8e05187e321a03bc21f00ee06fc63e8c8503e20b246408ced063e060e30582e081af1c7c63d8085000a0d7c1ad917f192632340a2805f0d4640a48118f1080ef0224603404786c20d9c6028c8e8027000411e85db192a55142628c970026323c023938b1fde082a023c005070a51ec9bd4013992a0734649831f19024e2c617804718f500060018c952186090464b8569191e0cb4044854d047e00140098c7f032a31f464282cf059231ec643800102864e2c6348c812832185c6254013865a087c64282cf059231ec64381430c1632341b28c930cd6178436586990a65003e6458c951786003c9528c9505b2159495c81f503fe320463e81bf18fe32147c282c918f6321c03b81b9030606ca007c003191632545e1800f191e004c8618367191a420c354861d034200ac85f8c7c8027322c001800f191e022419685fd21ea2f0c64b923718fe004c646836519260c7c9168c808027322c001800f191e0cb404490f50bfa325c91b8c7f192a2f0c19c836f21d60732007c003192a0d842b4835f06b6325c1208c93191a07642b4800f18fe069c63e8ff3190213bc389400f85be41d415783210d421a948158f8f0d1609bc12c81ab002631dc06b800e84df06cc9c59070802706ac009826f0442321a157c0050bdd069e0ec923902e6199481584e916a2426c0fa8c8083430cb43584003800631fc64a82af0bfe325c2598c8b238a325415785ff192e000c63f84b319160d8c646805f043e00145e1808903424ae411f824506d207c42a68c9318fa17740df817300560e8464886010d463fc481d81a7256e09646348c7a8c03051463d847902d90e8619a845d21921ac20d0c089192a0abc2ff8c97000631fc2598c8b095e0d8c6468c8103420cc416e90af074117fe2af8244855f000c63f8c950bfe157c2b48c97191e087c2598c8b01120af41b18369191a324c02f8c3f190e17840a882af00f517fe25784e51929000e2578c950006323c2b484e4800712bc64a91bf1902000c64b81a319160c7c64990510aca17fcaa2823e8bff06e48df9176800706e42af90c30006551428b854a8bdf32141e78c4118cd13466218c668633085435142e1985a3232146c3252109090e6458c7f042202240028c0f192e0d9c1b68c8d1926017c16f832d001a18cc31586a31ffe184c814831b18ce09648dd400d829e003463b4181992e0db46498171011205e40c08c7d1902076c55d81c9980206ae0a7815118e1068e0698c94834315fc64440d385c23b5203bcc850432017402b808504b2099c0008c77191e406c1af835d0d7d015e0748c42808f3214000c25904ce098c134825f18ee0004643401384b215a41378245190e)))) (q (q (ReplayFast.packedGroup 6 0x21d638293308847108c45681d30b22140e15d8294884722b40e98517084640ac24c8705266214ec43a850e884722b40e9824f052a0a9499685031f7e108c28e90308a0722b40e9851709321c1499885030a76143a441c03b0331140e24c88ad03a6093c89885170a061f7c84d841d27a11f7e44293810e0a4cc445681d30a2e143c7df88830b22162414a87df10e63ff4443887583a6145c1a2952d002e476a3efc25906ca434415d4705910a22b40e98517206a164489888830e0a4e043ef851d0a1e50040c583452a5a005c08447dfa70222b42cf91010e5b5004394c2230fbd1c1643a88ad03a6221481a8591052a0a942448861045e40f42a9872d0e521c147b785ad235621cc7fe932ca07b22b40e985170a3a148c287946f265940d681588aca0633dcc9c0502b9f7e0d9c06944238b2e034c0e992e10b6a093c2118f6b226140961dd80c2839705dc10b81ca9b6f04346db8050a047145c25081d10a19406e0768e0ea02f074c7fb5015879632327ffc32d23cd285e51e844b142d3fce9e98ba69fcb110421f8af89fbf0d2c2794fc1856a0a527b8cf691ee24e5a752cf351d4a13bc7924fab831e25327d2cf0f240a39e20edc1db10050146014808501de01427d1c05d041e1a8a7cdc301279608e226ac58d0b2213527c8c3d91f46466c19b4f838916482a2fac5b908a617d22f3c5a50882179a7becf7d29c6281a7bec3f907de276a7aec3770aa93c6621e8c789e230fb47e64115822a284a76ac8cd141e22445054e9b803e006c0634e21810e19c26acc1670901222e402888b016a2842683cd0701ce35626a2c3f51a89387e519888302b627326f9d2d70789086610e82191cbd1f5e42a880f02b61f5a6f6c3670849036e05480da832f10fc1b98196973f29645cf42b182a20ac25b5c5a516d509be129826e9baf169ca074dc98b6a4dd25e8c14117a1371e02e94829b1314549684c35886a30d263fc58318fd360e0f982409aa701f49d34d3b847a4dca691c0272881043608691b099e714548d14b5b8a322d6a676c4312235331e09084d099831454a234c97843e3df2308c5a70c21066e1d1819a896b13ac25a4c9585c60bac1e24aef95de2c042228afa99270dac2854c91832a06640bd91d4991f02fc06180411f5d32360a393f0991700f4172830c8103020494542b184420ac2644c5071f35321e0759056990b05442f091d297f33c641978bf8990749847784c81886a100c23f4c7f8b1216442234c7d817a02ec24d4bb389160f6c5d94c7b86020fb4a574c7987f63e947f046f987ee4f6437b86f90e061d149c8920a8e271c4c1064c77a69a17121efc3df1eb92fae5f5855498e310cc8af4c69888a495234bc51921b516be2d783170916069425c441f8b26162ca08841f1f31125e24584970d2d319e826929698a7146411e871316b52ece5d98fa0821f417c0879362989f0e242d083ed0b8641143a187410e961b4436c86fd074a3e841e9838f08ca00d40a080e5016e023431c90a49897382c2e68dea88d7443488a837108d5310e0d88188988309fc8954c3f8a463f7c9b74c3588060f02618c40301ba027c0558f38985f537433483c0985b0384981937a985710dc8b74c27886e3f02611c0cf07ba33ea607c041180f078c1864c05816a3f92601c4372a0d30062ea8a5394a6173a39fc3f10e7d2fd624585ac96ab0fa45aa46e18ad20b5a324c6490dc12f0e18093b917674e342524b9187e24c9a438c871119106466f980e91b0500c60de817303d200c40c84b6fa8f2038a5b5c4930a5212da5a9c14502861d4a572c48b26de4b1494d481f8a42207c9084817a3c215421d1c81707ca0e8a40bc81707d20fd45724817902a0f6c40b483594564d74573883507ce2d4a57ac1d503112ba615a85431f9519d602083bb0ce9069e13f824f0566069c9bd4279a56209e256fcdd901d235aa520d3350e01254e20185d49133122c11c488783165002438c2a7112117e628e854f23d217e238fc72d0e0a16b234ec033060a1a74033471d891215d48eb850c8e2706540cc851920dd1b2e80e90b28d7f2b7c57482fd164917a62f48fab23e91ae60a081628d4f156c2ee468f8b6e11542a485f08cf3326c6c44675a7260c3a335c9e30cab2764327c30113b5182e4428a0b016a1ffa301d4ab20624842300c5212a2917fe29c92dc8bfb16dc2fa45ef807e00ec09d451181ee10f4208842d0ff113460508108888f4364191443b8a7e15aa20ac4412372105220bc3a1082e290451688871449105ea738a168743201c4df8a3d14462a54518436f94b22eca19ec4df27b90c7e18f81c3037e375a18fcdc90382371a18cc5a7281e2bd48b9875d01ca49aa188c51703a6082a178c3770aa10b86178834885b33a5c0df8e5c855f289c468893f25b628a213bc5390be509be9bd91770566029c8df827c84d314dc88242438a3208f42b942398602129211ad2a329d1078e00f801b017d076e50780b5111100360068cc7195e076c66041dd9af6039c69041cd88822dda0e4cb6b088a2e420d6cd2301da03c467941ab847a0b420d3c5b503474c0c13b419d867645f420b419786765264a3541838a2a4f142854181a82e2fd208ec38d023905ae9c5895281fb0f6c9dc40d78a2e5394103851d23e9034e28b81d30a2101de0a8862a808f030c321400f8116) (ReplayFast.packedGroup 6 0x9be4f5888f08be09bc7f0922d1bda47526f9cf6b021213446f94fe188be09bc9b089df04de117c44782b5222a054c28c93eb13c2319c4ee4ded8d2e166421c90e898cf0f84633488f93820a7c4474bc58a7215aa447c88f04de117c34b9462911f475c447445f93d21fc4917845f178a49c415a8fcb0a3a16c4a08843d13ba27841f18fe10df61834a3b8550978b09bc22f84030d1e453222fd22f24e20ad43f889e313d637b422f85b70bfa46342f9843d0e36147463c848d13c221144ee89df178a276222fd22f056a117c27091eb0b72483466f927ca3d723244f289a9050e06e48f5527da86a17ca938c45f10ed49ae7b383c0a4ab176c10647df8fbe17c291cd45f191d48be4e0845f23ad444e0708d8088bf117ca38826f08be48bc91c943722264b02926c13d007a434a91cc2b5087248e4090914b1f321634a0952398782162c960522f88be51c4917424b8b72092a917c45f245e48e4120924aa45f117c13784390b3217749269437249607d4917524d88be48e60b2840aa45f3ff41434dcf859654026a6d1911b9e03b46a65221831e278a667d01d0a2533366678ccd069a0d2c6644ccd9dc60d446664ccf999e3be41a78ee4a3370a1c809445f88be27027b6c2b92a01117e4f4919b1eda117c4ec51f5a786472222fc9e10fe2057c22f88c8a3373db413784031f0e436c910919b0a3647d4140519b887a09bc201919b21b6145c4f189d913ba277c38d838d091a4f8c28e94fb20630ae47e54f6d93823db49f94b098fe20fa44ee4af39612206c1f48af29edb27047b689e895af0fa456b4f6d84de278c7b689eb0fe227841fd815f0b8a1d2c37e953513b13db621c85990bba145c4f587f113ba276438d85a11eda123489787430e921c5430690310d1e2792910d31f06c23202699c03d0619208e122820688d34c0ca18426f88d251c42348d33245e208c15a8fe904de05a4a1b426f856a0a1c2dc824f22ee09bc8df9220a46f115c2fb522f88d234cc916c2b523fd486e42285b926f609bc0844823856a3fa44119217047a005427390bb06ca1a3290bc2b50a824b042fb858906be3624a8951ff8a8218ea20fc41f27061092699c19b1a65475643b8ded854224da639c40918e534ce2748309081219ac79748238812300c1af8822908b114c6f64823886e2112234c9db08d22702307c015115911a68eb88230b2e11a43078d33266614546384d338c1e208c4f193f30e6627644ef90630e3534ae0678d8c904711a45af89eb08d2278c4f084fb13b11cce29c8fbf03a61624399446988d2270239acd2b1a660f3c67a44698c1e11a439a91d6903b1c342d647358b62165c40087350d260f5490d82b923311cd62cb92b5053a25ba234c46913811cce86285f08d2710dc95a9151030d11a68eb860f13c611a4349882310264f0440e469393c627ac1fa89e50b3e44844ec4469886e48641af91d488bf0ddc11785550e6a1ccc34986fd2a6a117c234460f93b6270430791d6a3cf02d43f8460f93d2183c8f389e313b247fc98989e0a40b041487f51ff8aee27828f3d1e70c1d4676229919ca3eb0ae47fe84ff1f9547a61808812a3cf278c4ec93f3112a1c6c83189df08a651bc97951e1a03a3efa633c43f18cd475e14f8876a3ab1024422460f93ba278c0cd89d913d6183c9dc5119a23246125d9c3011765474e91785508aef0c048a086f70e561eeca7082f089f70c0463d85750aee13ec2525121a84a44828e2c3f52345470619c8cc0a3771834a628552a18b0d9486251b98a2a39a28d8c33b23f542ee28a85390ad60d7c85d506386020cec83194e123f546be00e91fea34750949bc4f258b6e4a126dfcf331e4a10446df519f83a64bfc06950958b3204148e492490a020a622abc5930aad2bae84a9142942b2bac50a8b089937326c93e8022a33b4bcc9d8850125dd466e2d884310806114c3ef9184a31b150c882518588a617c28bfd4250e5545f61808a9aa2e70d942854deda822162c15a85f7085e37b28b7d2ef223e073c64d515f8a86485a8a6c4e5250d44f60908166a0a705d40329053260944b616692b693f706c44fd511ba54216fa566cacd01b90c1616d8304a1ef3bcc73a84b31e1543ae21e8c028d0b069434250e9a2a20052872c3f5016a3e6a868c5a319fd43261118cfea17f10c489e50b7950e345a18fc0f3063d35466a880ed1bc542d60df8d689bbf374c0df8ddea167167c28f91008d230f8463342c78d220b1a857c07300a542960a28162a12b11cc928508fa31a35f2842c3bb13cd42062d985d29c6b38b470984b31c6941fe24594a6892f10d423f4495892a125a83bc517225a44c2838d40b1285415e1c98f6a96232c448a68f3ca0a316442c68593244e1362826c3391ec141168df92dea07b3d5c1b58f3c8953122c254503588720f1a818c51f1c233f7c2a84d95857209da512c66b14120bec4fb4a17a8b6285c5124ca38bb211fa56ac05900be328a4d2c9a504522b52679c05d00b2017c65c4c9d886a0f1a497c51f125d326e1cd83990045221e785854f1d6519e664d8679193a0d446ca48759c2237fc2598dde8fbf0d8423f44a98e0e1c2c25481bf0971092e15c8ffd049617ca382c59f21d1108e45681d3084621d424c87052662431429c946f0fbd21d621188ad03a63efc679854310e9108e45684232055)) (q (ReplayFast.packedGroup 6 0x498678183311dd5205e29088169907320c93092769def3c0c1968ef6a78b0da41b5931e96371bc43674b0f961e2c6a5a7c373169d4f0ea5d8554a48b4914a5c4c3f888a30fa58bc2ff29ee4cda47ac8f5162d3e461ba8f908e3f1c7c1784f9b89163e6a7c8c2fb062e3e429e0d4030b81461e1fe83e51085126e8c3849b15894ef62ce8806956f2aa41808ab6a73726b44d984fb13554b4638186d1094a15e41d3500786ee0bc4a9a87bb0aaa08540a2900687b70f6c890517d87e244822d6c4930a5216b28acc2fd22f919ce88584f121f6086c33950018a42327a276c48d20010f4e1c9951123410a1638d83d3050a1fb21e9c3d3050a0ff44d4428589da0a146bcce3f0fdd13b61e983fd16110f2e41483e510250a161e5828511dd0f2e1e983fd26420a161e985bd050a13b41e5950e91531fd41f687fa8797168c45487fd0b821d0c37483d5225e0bd481a91591f5e19a43fb83950ff20d243f9946b06760f2c6bc48a9a8921fea276c3d311520fd427648a987a610e42cc83fd25a10f4e38d88a907a6269ea3689a691534e6c45483d3277922a61e993c10b8a1d0c45481eaa7830f4c34b89b50b8a1d0c4d6942513554e6e1e989a6a6af055c44b4e3f853a1f824c9c2291325257e1bc89da8d1f08ac4af464589d236021e9c6450ffa0f4c32285bd051213a40708d81019e2862322ce3f0b4616fc3a4870b07a619143a1870326ae54140f585590d1e27e29abc5a30b7e1d0c38192d393fa15640f54e3f8b4616fc3a18703278523be9b187ee8c8b0f4c3228e3f03d6013c4778e3f8fb6200c3fd92d306ee1fca477c5a30b7e1d2c37e88d311b6057ca9a88ca8c8b0f4c32287ef009e07aa322c5a30b7e1d0c381864511dd1f2e14f88608cd7037c32143d38cd64c7433593c10f964d5c50485a30b7e1d0436c8a190a321ff41c480cf07a610f408992f3144e1844a5c8a471c7e28ca335d3c10cd6168c2df939b0e851f2e34b87caa787232c2ac88c8a6c70a7c3e8466b8b464f0c2df87430e0648449b1866aa7871a5c0c353c18b4616fc3a18703139a191632289c2926b231c0c78934a77b0a7c43953b986f225e29d3c51f05e14e6e38191d70ab24daa576c26f15d92d560708b54a7233d9c0e7923e91531c0c4da85591355225e44b815f11514e0e17583be89f70fb427d4c3f8b4a30fa4f3c3b513cd27ee24e89fa961709bc5854ad580b62b52136c26d01b504be09783b901854bc614892f08a230ce42884cab842a32aa003c14b000d4dd628b952ca6e70f949e35241843e4902302c05f0c094d8e2ac947513dd1f2e0c394ec8d1f1a3c3e551a7a34e1c6a3e5c9fd138626ac3e58a0090130ff4404535d85fa2c8a9a8cf1506523c4a9a6cf271d7e153c798534996be3c22413c2ff104d4cd62ca82e7076a3a8a404c3e51011020602c8080923703dc0829495123526160b28437130a362a998c51d28891f2e2908f708f931f2c88587c8a64f037c33483971e7117f615a85fca60b26cc1f689aca5ff02846474b8f81da35ca5b4cb69171d4bbe15388c4a0a3044c2144b758b0e414253fc59f14fd07260e4844116e947361c591cc97ef218415088b090a32fdc4284a7f8b42168c53f528ba516081a968d28903d54b1e2db92c0a5730cec4ef52ad850e44aa69ec4350a3234f2952c59d0bc94a864a482a111114a6e1b583690be14a6601d803f02794a5e1279180a52327f438d833b1459279e05289e6a51f1f540ab815b10a54a2e9ce8208a50b10fc5d64ff3a04e0d84121485190a20fb441b4b8f9fe62e3a93ec58f084949c601e813c846b4dec8bb9385046948be2cc8594a3d716641c98594a37716647b38ac4a347145429b856aa2e710e42c78c7d078145369818296a20f03a46bd41a3849e068a878c36909ad43ae1038883041143a6a3983c09f5316742208fa895f30ff457c50c9a41a0db496e4f8982f645da627c445189d223e981923c8347068c14b42ab849e0aac14b468d849e43fc15c82aba60609f2126c2a526a907ae15589e314b609344f481eb23aa00540c383d50f1107ae1378a5b0d1a1d2c37e87410db23dbc3a186bd0556278c126888f23aa167449b89a913b243244f0837719fe088c0f58355067247244ef8e571f120a9488350c98f120f543f889dd0c22277c971843d26a242524b5c44125c625aa447d1d521922b0444750c98f120f54447c9d92346276a443c8871dfd1e260b284370b3a223c24382a506e2432482042ab93d243a412682bd14b6278c137868d0e9218343c487411ede1d0c38a870303b21c6c2ce8521239e18048ab85530aa205d41558fb6a1d309bc52d868d0e92183412690eb14b6278c137868d21d22792875c1d3220a035c28e85531ee6088c152901705320b5401d929ca1d31d2430687430e06148c8b687290aa529be035830c94d7102c784478994de1e2453585531ee621742a88213011e43c2602c3f518092bae28b90da849b296c12689c113d2412c3a08f6f272e147415385a32532455c9f989e514e3441438d4a5b84de27b24a7caeb25c50936537826f14e2167452d829d129e29ac126910094d71474291852114d644145364fe181c235f2578caef0882112c5784c2b8a4246ea601c1651856300a447d0eb25191a362e0904b0b4629c2137c26f28e2223a22fc5390a2a09dc346858922e5) (q (ReplayFast.packedGroup 6 0x412c3a187531092193e0c7864e90d708ac7ae4849a0962a443a1478998f60c04a8c84ac8ea71d4c428894313ee00545198a0929a2290c660851506722d749d747539166250a1d2c3a50f12237c2de82870ea62fda3c4c8df01fb412c3a187030da22fdc21b88d5119a232ca1280fd060254a41ea92d10e361e24424886a874b0e94576894d26160fa42df874314021c0c4e88a5a95db0e945234987a6161702385c30105fa2bb2327c7030c9e12b21d2c3a50b7a1c2c1438753980644ac80983d50ea51c2e385859d0b7a41c40c794290e360a1c4c38e3298f30ca471649878b7a10d42cc915109d11c2e2de870b05f20a1c89590130ea70a943a9843d21b64b942b382408e17465402791d4874b412c3a18703130e0e948f2864f8c9e53f44f7464f93a2193a1d2c70b02ca412c3a186d10b3a27dc50489e307e20bec1d2905b144d261e82587431522261a5a9c30109592a4649d8a9112ce0fc49014a91972224da4c3d04b0e861b444c3897b12de52a44c7470ba0961d0c381859d1166250c38592fd202225168f491209167412c3a1870320e221b68f282a120220c0443c470ba57621b425642afa08a2d4c157859911be412c46a8bf70e9210e4306870b11ae232c4699401002a079c7ae886ba2a2236a385cded11650abe9a98b53208a2a4482587490e1616642de828724ea0abc4359429031e1c6c719915109c521ae4a289330b5a2fd438d852322a22522157d04b0e861c0c21c8431232a3e7482587430e0621ac1578c79128149d682587490e16166493a8a330ffa28fc4a189b513ee53542d68a43271f454438d5353948e3eaca008a4ea4eb10e48384f9da5b650326f8c3f727b12d4e5a988df16a616f41438a471f564d4a5a9d27508b616f41438bf70216059460184e71be20f540dc80e11c662d4c73c8b851f394d4e2738e32a4eb16f414384e70372219a1bfc21506fd22ce45f88bd0a4622ca8bdc28705a12d7608293b1249210f42c39352963f2c7c5ae5045861216f414381b90b7a139c775886719cd3f8e00e81089e732f3415092ba8237046c95d4d9587e249d257cc2b90345212e2dc8d94904b327ca7a851d22f50f4e218810707a50fa642583e907ca2092425caf91095310e2dc82b9208a3ff256bc51d271d24b621a937b20ae3ce4874939e923b3f8c38d490f84a2310a1e5c3cb07fa2b5a481c90f125a240c48e838b28d14f7ea3b94cea4a3283c9488a2d071610627f1ca0f1756284a1d2d25101663f8c1d282fb13b94f5e2de85211fd70a1c7f550b3937626dc859871aa7a328e476f8a34a74f232c46d871b274e235a9e5c3f713654dfe15a845ea6930a84440525b86ea51dc4f05241850e219a718ce3103863aca8f4d19507ea40428cac7e105421f428c3c9f507ee27628aac6e9145a287c948838d0831440e9ba803d06213fb61b88feca1cb46fca5950d5847e15ba845c1d705920a5282ec3f52241412687283f50aea448263cc44118f132b61f18cac9c1f219c707502d962209ba7f2cf410aba2fe2754c5a122a937763e78ddc831316540c48f668397422c81681ca97670d841af85f6918307d4820486990d2241403188c092131a9c91b48b3916622fc17888b88bdf17bca4b4907a71635b227cc48d0dd61bb437f8711239e3aa427c48f9920e243447c946b1211249619d924292032434492890112522ecc48a4edfa72a500ca82481d891a412440e446782a60b2c88184669ba7374c0748d669c1f3a7c6938d811cf2435476f4a1596c62852415d37500720c42409c82b1025068601581a084e709cc14b46cb80460d1c3654af38b7a461c5794de3891612da6eecde31c1e37746fe8df9010e0ca49204f5fa3064dfa33cc58501ce19e27adcc7f27a137d6246930e9bcb0bf46c74d739bea03bc6944d1b86d62eb61ae856a902b20548f4881a835b037c0d64b8f971e11f46f24b9f820a10cc1cc834708552e368b484a6839307245c64b63973e2d8c17d82ff16852e7e17e82ff164d20867af8820971f2e3c76d480da51e20325cad05d17292e66280829a893f127c2894b859be203a46c041c983922e6421f8b84971b07245d64a599eb60dbe52c836f173e10fc5c64b33887e2cca573cd1b1ae52b6e56d8ae696bb2d7417d8b34963f0bf417f8b1e9d0f10349a44ce5a7963a1a418c83119c93d467f28333066a3af2696d0c10709341e0df8e8c99fb49740df925a8e4f341c07780e919f916162c287271a592b865708333066a3caa6c7cdfb01d2363a66cd1951b352c16766832d1d892b8679783311ea1208658c8ae106ee2c12330c439061105ae29b8cc102d61982409c82110260ddc40c48559b3a0cc46c74273a60609ca418c335065a3362415c83110aa0dd441553d186c64f42586c0e71aed23d658688f490630dcc1bc8830a7a739d40768d6a999f0d841ad8ccea7a30dac28953cb866a0ccc74053c79cde0cb47394005800a143285bd01d0a19385e70b81bf0382389a70bce670386385a722ce4f065a3912769ce5503863b4a688cd11038242da688cd1101ce35b293bc30917f13f96a448ecc9d4338b41968e2e9d0f3a0c1988e8c99ef0cbc7434b079d120cb4746421d842e087c10e8ea095e3021c10882330cfa185c81d8cf695df2bc45778fe5160d2c3e014802700012c365868b0e9e9b3d6c75684ef1e99) (ReplayFast.packedGroup 6 0xad44228fb90212007400b801f03ae4aba3c4c28729791a065d78b87226a2e6a293c3e10f75136e188806b2056164480e8101226112469ba91031056005c85f902b0b22042489840fd8522471a002c005148e280407e84db0e350fd686d82a9856623048bb40fd855200145238a0101fa145c86d8a130602201c1fa8c76855300145238a0101fa22342488a3d100e0fec0ac85c50e921d2c37e953508da0aa452b83710e36146411e910d0a3a40e2248c005140203f4248871b148e136e52d8a2305fa4dca248c88d1402291c40390491426046e2cc811a8553001446f80fd0b7a540c94a81d326ea4c2c1438223047a006452b81b32202219c28e94e509c500160d780fd03b2412c3a187490e061c543068491000a0aa438d9211239e00dc26d839f0a4e27d44fe8c6d0a4211049b891d309e1149e82587430e06484438a848d0e92183429344dba0961d0c38191cf0e823dbc3a4860d0e2a16743c488cb13fa063463686010a42455ca6681511f6e1542154c005092203f40d782a915d6136a2c1d19f0a8b0d9c7ee4005892203f40d782a920961d0c3818165000a15142cc811b0e3615645d589e8800b03f40d782a902ca12444fe8bab000a1c6a2a2c16520961d0c38180050e3654a448e4005907a160c28b81d31f7e1514002449181fa06bc154849102160af434b868113de27d462789f08d0303f40d782a90d2e1244825874b0dfa1d2435687430d7a1c0c2ce864f09f60e944ed464f940e41743fd4491847a4104152928d087a0abe1c192e48553412c3a4860d0e861c5438181d9055e193c154871b239e124442487030e36484424687150a4f156433289e88923412c3a187150e061d2428c823d1a764d8481c81c70a3a43ec2b78371092227d44f991871f5112462ac92b88553193c15782a90922540c2934491a0961d24306859d13fa4a540e982230921149e82587411ede1d243069295220620ac11190bf0a4e3d744dd8a2d1cae410c152851d1fb9149e94a822303a6412c3a4860d0b3a28e488080d70a4d193e157904b0e9218343a187150e06076432786810e36473c43682b302d24452340d5030c9f0abc82587490c1a1d0c38a870303b216f4327871b2422473c340886d8f12212646589f513fa06346368601299a11241188aba8f1354a42479493140d1a0611e8d3b27162d7c673840d1c2d193e15484dba0961d24306859d252a074c11184db252a088c0e9904b0e9218342ce848f2202035c7ae85278a4628d2247ca3909f6283a157d04b0e861c54157848f0b32046c38d864f0a4d19962908e108c9f166408d871b086a0acc8bb85dd038e07d430090fb05aa0ce4948892d08e633b2293d04b0e861c0c9eb92d2891f0abc82587430e2a1c0c24791772a06071c38d86010a4d123e157904b0e861c0c247871b27ae149e4fe9529141d123e157904b0e9218342ce929503a6440c111848f09b727f4248c0d72202148c4fc448fa52a088c0e9904b0e9218342ce85bd050e123c06b910109c6148c4358eea891f283c82e8802855f08f428c904b0e924a5438d90390a3a0e0c2b742a9847a4a520d7c8d513c6013c3fe411b8a2e456a07ec0fd055e201c08d87070e9227b41fe933a8237237c500894d13a227b207ec0fd0b320e7c08d904b0e861c0c2ce82af04b20aa426d87890872193c465818f23ca474496d8f790e36123c248915113fa08aca46852720b233fc0d78331005a1a04332464f8f12412c3a586fd0c9e234c6d38ded11a2236c22087db07f61eea327c7890872193a3c4d04b0e861c0c2ce8bf726920a840c792db1ef22214127937b091216ec8f580f710fe44d443e44db855e046c07e84db11961fcc02789d889b710d42cc904b0e861c0c2ce87890fb616f44648f8305fa482c2ac83fd11ae122438d85bb22a2236c274837522364cc426d4789886a0aa4327c59920961d0c381859d031e474496d89d11ef21c6c24491510b7a27944f484e90b7608aca46904720b10e967c18970855322c43f0804f126d03f608d82af074a412c3a187030b3a212407e82a911961e2446642a9a0961d0c37487030b3a063c8f28f790af2193c18089f5049e369c15489f28c9f281c9bd8da701ee470c50240fd9092412c3a1864f01f921ae4fc830114150e965fb904b0e860e943a9c70310d90e962ce8939128a24ea157ca47023641c4825824f1b4e289c08e8a1882371d4c1d282af095e25bc08d88df20961d0c3a4874b0e061af435686fd1196234c4b888c882370e943a9896f0b32046c7d58957147a261c3a4930b14020a843069429111a21ac38d843922a2295a4abc9571306168c2e087431d560bf44b9411b874a1d4c4b785990b3a046ca14871b132a27d415088790872461c9ef915113f926564b7904b0e861c0c3a4860d13a2278443591d51bda27a208dc11b127125c61fb93d906e60bf42ac8441088a0d4c844833682370e943a9896f132a16f408d8ded050e13a41c289711e05046e4ca904b0e961bf43a186bd0e0646541fd91d506e62a4c17e84ad02360d624cad04b0e861c0ca8c84ad05fa25b24b7c8d5148e27dc82587490c1a25bc8388a3310d637b4521496fa0961d2c37e899b20e226546f8896e932b10f422092e313291d4e1d2875311aa232c46984fb11991d4e1d28753148e22ce5098a0109f628f23a9c3a5055e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24ce2018fda925b163c2c98ad8923b0bfc4f7491ba5960e9a487ca4124c90f7e17e83df1f05240e18683c2915f0e241ec88ae880b0e14184840512050fae1f585a5062e11147de490986e6449a481ca1516be3c9c410c82117622d3c58c4901849e0ae488848ff88b2296247cc5b915f1230628e90f28937093c24d48aba6ca1c6a454c003216d22260e8887e910b073ca45488185fe0bf4552487f8866040c64d45fd86ba0da49724235846a318a2fac5bd000a20b42fa82b522f607c47e0858d258117d62fa8005031620b49858f79091a1c6c2fe811b28a517f6002818b26163de4246871b0bea0f5401d85fd25b210dc0b28c27253206640bd8cce8f1300849a345f5800a17d443f85bd050e1e244fe89f5070a13a4a3b8f028f13062c3c481ea90ff001401d8165086e4a640cc817b02fe062c416930b29fe1c6c28b8003204517f698288a90b4617f2413c8271b3121f68438b92909341b47fc81368ea7253c0828b9f239202f4a1f8b988beb00ec3a9882d047a17d490b475380761d4c41bc59908724a244164753906e00140c588490ea622ca436d1cf0e3521262de882d047a466c01d4837905a146411e85bd000a20542738abe905b0654002482b9e2a12cc73f450383a6140a413c1d5255d206e97485528af3147488244a1959e0a7c45543478d3214d201dc4a1103627d44d585a310f212440c585c10e861d0438186e905423dbc8e789390e36145c41384991ef215e413481d301a6463488289fd0672280428e91f90e3a4bec4f982a504460d1c80b803b2a5d209e2508491031626ac2d185c10e861c0c8b689f8903712844d585a310f212440c58f790af2123438d881b13de30143f9481b90f2046c97e4705857a0a7c21144a18e0a12440c584a114b61e2617e84ad0e0e1d242e085c50b464f2a250c49103165004a328f790b8212343a1871b0e0612b418084a110d6284c8c690108e0b12440c587050ea716748d347058b3a12440c5904b28023de43a187490e821224381860d1ede12b418082fd0e0a1d4c0f584910a2a49bc3c488158a6e44140ca4789946a28a49fc950920851d4e82587490c1a40445058a0704d23efc4368a0e8e0b124425084892022282c28b82691f7e074c507851d0aa6088c94544a18236065212ac25509411246248931b0e091a36346859120551c1600289cd092300149b58705053e21f424891d68e0b00144e3849126410f6e2d083da8923001445682fd26e6365498a849126310e9e18083a68d1b4dd48988017021251ec8158451068a49f2340c4991589193e3009399292518ee21e915e8bfb35141fd864e8bf3122c64c4549905a20dc17d881a8a4f209c40a44f38782136e8748c07077d12862508af4893b07047ff448f893a243a233c2211909117e15e928e883f16e434644198b4e31a21f0c4312472450a11ac32918b5043ea02827c800b00148648005056a001420f8549000a16f4087823507c245ec20c841f08be4ab428e8223286a0db42cd914b25d6440407b81c703ea1a0486d94df24a1117e2a4943506ce0db42c5898c883f001408783e10b7a45ec91b85f7087a17cc2db859b0b1a106411a82951f32071c0fa90db0b821d0c374841f1206240447c8705123623fa20fc0050be6166c11a85bd021e0f8431d917b0b1a0a540fa90db0b821d243068743246e16dc20c82230e3642cc8aa848f27a23d744fb441987c2136c08743e1846a00142de82b5048245ea11ac0050b7a08d428c823d0a822ffc81385b709cd08d611a810f002a4dfc0024235800a043c22a82ae821f0014864845f046a001420c810f11b6234c46288cb06ee168c15a8cff0b82212411187490e960b5430686fd02a64e9c20f82f0821f117c0028235056a212420c84670e36123c08783e1136626aca3283770b8244bc67f87430e921d2c11187150c1a1bf416a91f705e2054c4db841f8b6e17e21f0c5a31dbe44bc1f092c713f10f869ca874b0dfa1d2430687430e2a3b7c24682b51c2214742f985f70b6e10f49e885271435043e51c89bb1112168c2e087430e961ba437e8a1f07c2043c5168431083e3c64401448f891e4e6c15a85a31dbe44bc43585b7282617f2247c48f13f9119e5218a33136a27dc1bb85a3272a33fc3a4874b0446183437e82f1056a52f428e82d514320f8423344198ea6117c11a80050b7a0ad43c488451092088c415851d28ca1c6c880848d143e28b4948838d09e6488c20c4753800a08d422f87529093074c66f92ea90570ad431d47538b7a290c4da89f70b464e543a186e9056a1e2442282231432289c880838d0a3a10647ee833b0e35117e002845f046917d62a083832219117e15a85411766443211ac00520e2117c11a920d25ba16e48bb937b25e2166443f85f50fb6232c8e288cc8beb1d4c8f49378846b001422f82b70bea4b7490d85430469117e002882b08be2122436c51d05e121265fb884925420a84115887910e621b44404849856a24cc4a489411272168c9ca83770e921d2c67f860d0dfa088c17894bd05aa14745b6846688bf20ac838800517ee0ad422f85bd0e363ee407b8fe914fe22144249429128224f489a893e910b50a443fc941127213ec49d482b97ee16f400282b5245a20ac79281b909c64902436c37721a121262cc82b5086224248bd4235856e093c11a921a9057) (ReplayFast.packedGroup 6 0x11fc2ed83a7090a10dc2c289d8890b11fc2ed857309090e9e18483a68b0b157c18492d9032a4a2c967906906ce16121d3c36b1fc90e2e522853b031611fc2178497145e27fc50889eb0e6a0e2c1d3891b0daa1c6c38385371f06293239ac49708fe10dc445453b8e6a291424b847f0e6a2854217851d145e27fc8d8853b0e351cd623f85db090a1cd42b9c5730b9e17542da90968e6b21544ee855f194611fc1b588551f86125c184842f086e23fc061894b124e339c43288f723ce1cd24a5c1b90b6a2632493cac71c2d23fe0708fdb264121561b5849724ed0f461f383d08e4311149298dd68d03096406787210b9a1a04410c57f06460d7400f80df19b11c86340857f06460d7400f80df10a91a060708d930b9a3642298c9cf0ffe057c51a45098b3e41fc9f7450780324ff2202c05d21790ac667b8b0684fb103c22c4273802a064e202917704e6141c28495030326065428a854d03aa4dec15981a709d60af412c8d8906c60d941ad800525ca0dbc13e86810562396c72985311ba91a066e68e3b1c7214c62308a3a8563088429887210d160ab415881431ba114c611085310a5e17842578e47036a12cc70c427da366049460685dc84e7064c29d917703aa064c66081b5056609cc28a850b0b1225820c9c1932a0620b20c9c27d2a06069c0c984e309a3065460b836f929623720c9c1930bba0acc13e917703aa06d413989610b72162c9bd81932a06069c27f850106de13440b4943c89a31344228842489a3065427184d111ba252c72e8d0b1be628121b7c2b3034e369c576819509c626cc22c836f11fe3a5472c8a4d2a5654842598ae484e70acc127827284fb540c416827c898b02f47b3427d85664dec4938681093216ec8bb81d5049e069c4109385021213447b5827d002e007c2ca91bb0bae222c87984c517d92086159950310422bb612090409043526c0d386811041249e340949b032645dca81937b0566069c28083670482177416a8599198e0d940ca8005124e4104a4088dd129627fc5088a2f29f229124a5d4271295249e0ca859911162f6c5f19521124d1a066d38405aa0610120c9d5030326369c202c1a7032a124496441938326540c2ed85d91002436c0d38195000a10120c9d50304824deca8181090bb23dac00b801f0d0245dc0ea81b50326069c271898b17ed268e20d8458924f249ca1389a2839f073c00a4acd8a3a3dca565c5d30b661392564c18b0009258612790e5055520c628a81d3047a34ec875817f20551f8e0e391748fbf1264660836326bd1a3e196889689f3391419a8e42833b059c21c819d078e100c0b6419d9592137c12284f9072a067418644f986ba0da4640816c833b2b241d6804305ea10e426f83930b1e162c1c385990d1e40ac102813b038e0a4407b93030ba60a0495484c51f961c6c3ef84f91432291c4fb819d144d13e68db8521146213e450047df93fa28b452184f9867613e47ba468f89be518c257868f29f63e1c56687df0fc61f5471f8aed160a20c40188b07098a098c7e547e3a8c62c3c72287e315da1f6a3efc7df07091f8e02787e28d1f2b2ca76945527fe514409d893501ee12b438086e7161e08ac3478ffb12c12c3e712832f1c4d2b2ea2a804f1c7d2b262c5942b02d92a260e991da94930a042da828a912f2c3c029410f8b1216440878e1c837b017c3514173842206f494f403182e600c40de81a88fab24d44e6445f8faa117c0ac8ac8906f225c0ac9357159505ae26f816a83631a5c0d88a8916ba16642de8195000a0a2c30791dd0d2639341ea93ff206a16749ea41b1817602f45448b5d0b3206c41da849a83632a245ae85bd16da20dc21c83bf072a02f42cc828b125a06c45244b6d8b322a245ae80bd01760ebc24d4b6998fa51325aec5f50509063e0c788c89513166421c91508bcf3dbc2f3491f972e2a240d2891e8fd71fac5b48b8096b32b841ae8f40969f44c42c880d296870bf464f91ed09590c661eb844507120c6253bcb0b14ee4afa58cd0a723152c2e1a5873091db1a5495f4605a3121812407c63d0d3e0f3c47692a68bdf421c2f747eb96d22e523f1c80f0fd61f8a563cac71c2a070c0e08d5c95f303c468480ed19dd2bd65f28b588fd708bc11487ea901f08ac114880e958f38541e690b51abd264e3e98840863f0c7c70b491783fe091a481c0df29ba005c00f890291d7344c0738d6e916f1a3c45b88eb045a245a347c9930d1e2b1a576c0f1066a03b467c4ae38ac251f256cce171bb91c2e1378b0b0e162b8a471c8e3019e24424c9c22f13251f7e866847b0fbd2b3e68180e71aa92aee2da85d2956b332c1948cc8929b2534191497f92fe0dcc1ba899e92ff4ee44bf4a9398f238aa129c2531f692a462dc82b725bd2966219933c925b162c496463186da18c2520c57f24c128160ed81150a46182a4fac35d06d643524d9c9b3177927460f19230937311047e88fcc93672ee45d293ad16862dfc5da8377088a4dda189c5b506252656232916126dd22861b18c9282af055c450498d836a46bc95849878aca138a0cec44b0339260e55a8c4292e314549f54415871610520c7c18f126d25be17e882489534cdc25486d492af12fc856494faa1a1f824a6c1e319291cbe39791aa928b2e0c1a4482188b20dbc1c2882128ce102c7a74941937251e249fd3032679)) (q (ReplayFast.packedGroup 6 0x35aa048c0731ce60eec736800706621fc2039c0731cda0d6c1ae835f06c239dc676809123e62bbc98f840a812339dc7378e75064e0f244ee4081a86620fa03cc00708b2213473b4073877a01e2034c32f079a42446a940078102273c6ec80071ce611f40b489cf1bb2001c739847d070a042c0348cb1004e01f40038e73139e37642a68e7906c215a473d8e63042a01cc03286270cfe08dc15e903280e707640f480d880d301cc4e78dd900d204c40038e7300f3307c03bc385215239e2039c9cf1bb201a40968d0d000e39cc23e80f11ce901a60038e73139e37640b4847d1cea4f4c07880771a19001e0348091000e273c6ec816908f239d486e8a2e80d3024400380710122273c6ec8167013601cc03c82bd183e001c0348e6f03b2177484382011cc6283480281a0813702440038071183e001c04482bd210e177470981fb0402026a048c069000e0dc44e78dd9025a04c468693c701ce35ac048816d018239dc09880c101c20374548810315dd030606e80e101562a4449f84588137398c50688a71cbd024600389cf1bb204b468680f11cea02240918da9026201a47378c1f08e639dc2ee814b012239b401e875121a601bc0d08e6303f6185c7d18e5e8123001c4e78dd9024636a40968d0d01e239d42398e770296116c014806906e24f1c04a805b1cde024404d8e71082229da04dc9cf1bb2001c0988c1f0bba02240968d0d024636a404a810b260217bc72f8a0d201644b4735409185b6022402a862f2466427c30e834b21ea1b34738838106ce149473d4069800e273c6ec80690e7a343203bc03920d501a60348e6d01ce35ac9818da9183e0384496833106c6277473883691cee10b413784111602111453b4069800e273c6ec8c1f0e7a343407380771ad5018e2638e78800f02449e980691cda018c0488d6b1962273c6ec8c1f01ce3434020912d0182059c0b6913d021611cc6d48e770136001c73882e5289d030660f89cf1bb201a47368063012235ac0738d0d225a0eec02080c122560322060c063139e37640488d6b183e039c686912d1cd60534658808302d2042c09091791b52026c0608e77000e402c7388e5f0a0207d400a40c1810601641b683651cf639c41108663232d024603180691cda273c6ec8fad01c203749818d0d015203c473a80910812102c21a80c104e20a5a060c275059a04ec0b3409181ba007c00b80e112824384618830e80c7018c040ce7527a603c44a5406380d239b41b88c1f010235ac03193c700ef39e41718ae50646038449684c680c7018c0858cb1004e398c03b8e13141a427483086b080ef01a473680771ce20b949594077939e3764031810b1962009c7318083069a465c04880770c4615342a78a51205239ec1b584e51cde12bc841408180d239b4073891a80c701a47368e6306e2018c2a6854f1cf639e41b593c7010203046b580e7204a3432060c9cf1bb205a40608d0d090a30c427440c1813e4212031c0691cda018c040ce7527a603c47ca8d0c80c7273c6ec8c1f00c6013c50689e902d211e4944819480c7273c6ec90a11cee398c658805906e2018c9e3836b1cf6085406080d10102076406cc1951c2503060a58a3480c7009c04186b110ca186c30e867f0d9a0df41c0845b00c605bc15e823a8123020c82a806680ef009c35886150c42020c033923302160242034c331196201a44e78dd906a2307c896807703b2438c31486cd0e62116c0b68169139e37640ec90e30c3e39ac60f80c1043208840fa8e7b0bba45e41b68367024a343473b8e71245636a2060ce6b01060164315814d029235ac6d480a716dd01de1a8808300ee042c5ce86290d9a0df42a6824080ef273c6ec8c1f225a39ac1a880c10d8a0364120808300b20dc460f81df1cf608843158077029a052473b8d6b1b5211449c241df86da1a9c23c800081b3273c0b48dd881831cc4048c45b02d101a66588e6300d21a6c7318cb1012201a61a886230d6a1b2438c8069212607640ef8e131cf6397c0bd8c8903ae39c427580d88123398c1a8803300b240a430b8d23141a070c5878d0d007e02440608e6f1f5a35ac1828cab06d639ea182c0cd13b9030668689cf1bb20b6c18e830520420c1c2d5839f091603047d69167024235ac3868da9028e32ac6f140919a1a024404f80a11ad636a40a38cab1cf60dac73782db063a408418385ab092a2e346f14b0f81ce2c3c6b54b6d898e0c8a587d2d901b91a761a8869c939f054c4e74b0786ba39ca582d06121c52b9605480dc95bf0d44a0e8b9c958f050c0a08e6b04da35aa51dc3651ce128d60a788f6834328340d08e12945f03c46864421884236a24e7cadf01de252a4d9c2911cbd26361b18e7092973eb4686491b8cea343247fc13f028223de6d493031ad522265f685dc90fb152c7874855820a41da41bc5cd1d8920362e688351c2d1f5e28b820d20f601ac4444735906e1f5a22fc45f10191b2e1bc91248b0b0db41b2850e820f041c3654573a2ba395a29dc165086e2d6c94c8c52892f021480443a790fa06521c5ce8d03823b32000c47f086e0e2c248939d074e14ec2b98497000216146988d3f06a2276224bc47f086e125c0614585871616f424b819a8ae7125c18443a7892e0e9a29dc49708fe10dc242438b88fe10dc24b83a70716121643b91e713b50e2e29d838b092e) (ReplayFast.packedGroup 6 0x17c00380852031025e1e78032801701bc04f8e71001e051402f8007183e025c6d48e790016103c9c28099092e116c1c286612151002e0058e79012e36a4042806f013e39c4007814500be001c1ae8e6f01460c5c04c84970c66116c2228699070a15342ae85331cf5028e04b8da90132027c73882df1cf20214037800f028a017c0038497037a18b431a845b20521acc37283210686113c29480c7070902661b08e7b0442086c4d98e6a812f02140168d0d005201bc04f8e71001e051402f8007082236dc08686510c96189403d865902c20af41128e6320ea08fc05181d900ca32c2005c06f013e39c40078145005a34340038029010a014c30986190d3e1a54005865f02c60d841ae8e7b1cde0b7c8ec93a9087e14ac1a1406f805a343408581171b0e32c2007ce7706be003c73a8e77013e39c40168d0d000e39cc017846319620db473d802900ce0cd45f895491cda184c2a7803d0cde398c03791ad218e076472f8e1302ea2d42007ce7706d2003c0d093c6801f39dc1af8007005a343473b8029010a014c30b80b7005e32c401e80971ad6050400740979cee02dc0178cb1007a27741b48e6f013e39c416f8007005a3434014808500a6184c34f831d0b56185c1ea805f183e003c09f8ac7028636a473580a723060db41388e7b05ce12c401181710bf6025c04c86df071d003e04f8e7100be003c731836d1cf61014068d1ad1cbd00be0168d0d022e00ba05bc35f013e39c41b48e6f05be39b408880b70d8e034418e805f1ce6023435b814911fe18b20a4c52501910446736809f1ce2001c22d847100ce39ca068c09f1ce21a8481486c9016e116c2388e73011a0d2c1bd40b7813e39c405b835f1ce502de35992bf081e09bc22c409f86b639cc05b8007022239b480f86170112027c65880d11ad6037498180171b52016c0a486a306ce39ec20282151cbe46b473140d183d2001c0888e6d203e184c31e92a701a1027e088809f06b64c0c6b583651cee00b46868093022239b40038e73016e0c940efd2a7079e191c35490b8822300b46868007191632c41b18e6f06b639cc0178083022236a49e388970c264c0c6b5880f01a1031e2ae8e7a805f00b468681df005d02de1b18e6e805f02dc7398083005a34340178007018e39c48cb86230c7202e41cf8308818f39cc041802d1a1a00bc030800706c639bc063868e816f39cc0168d0d005e001c7368b9d0c4618e405b81e9805a34340efc093012a23da04fc02d1a1a36a408880071cda432c04f4149829603461b28e76818f185480180b681830d741af90ec813f0d6c739409b81160b0a039c34d061600f46584067a03e41e4585403386ba39ba016c02d1cde2c1c04d80671cd900b604d8e6d005a39d4019807308b6001c193809f073e10d41df80a5018235ac1e683ff0dc61a7c31e880f23b2323473b84211ce10306039809f086a026c01683bf014a037204fcfad1ad600cc0168e75013639b4193807308b6001c1e690b90d4a3e3c3438c8d080236a424880a1259d026e0488e6f005a39d4197802d0066361c65880911cde010473a80071aa6184c30c863d0d0e026c1cf80c7013e02846b58da9079a323204dc02d1cea01cc22d800707fe026a048c041205d00b60608e73006600b40338e6d1cf20eec0488bd481830d74016c02d1ce64f1c0338e6d0776019c7368089006601cc22d80071b0e3a8c65882e51aa639c430e834d206d00b60168e6d00664092016c07308fa37642388e77010a39bc0038329005a014c309880f0135019e019807308b6001c060901f20f21cc2019c07308b6001c0858033196204b40938dd91b5204fc0338e6d01a239cc04681630cba185c80f40d180ce39b40198cb1025a37640938da9027e01cc085845b000e00b404281630cba185c06a805280cf00cc658812d1bb2049c6d4813f0072042c0398067205e39bc22d8007183e02140b1865d0cbe185c0688e1328323ec41978e631cea434c86f40d1a37a13040fb8e631b8e397a033c033196204b46ec81271b5204fc039845b000e042c739808d02c6197430b8c1f00ce506470987511001019e0198cb1025a0524039403380e6042c22d80671bb200cc739814900fa001c6a980d10c3239dc32f90a48067019c6ec80331cda01040ef86751ce9077e0858007205e39bc1978d530c32197c85181a186be39da0a4d20f06d24f1a033c10b00e604846d4809b000e051c0a4847508fa39dc73a90150c7e19349e7841100cd05260818e7300fa001c30f8613232e354c7388363278d036673d82151cc500ce03e8073006639d47d68d6b05ea042c22d8007219639cc23e8dd90d72197430b8d5301ab0d748f940338066026a033c35b1ce100ce019810b00e6116c00380d5079a39bc0a481211bb21ae432d862101b2019a0a4cda90066042c06c883b00cd040e325918e81ab00cc08580d50d4a189491d80671cde03661a7898c81ab042c039845b000e3e3c32f8c8d0d7236a40908dd880231a7c31e831b00220352068c08d000e354c30a8621232e28ea007c00f01930db473d40c186a2437465840a3a18e219a039c073080e39d403988348123029405182e3183e2db2039c00700e639cc0488e75066a20640608e6f00e639cc04880c91ce903060488e7500e639cc19580c113b9032622e83691ced03061e6809b9f5a))) (q (q (ReplayFast.packedGroup 6 0x16b43ff814b100640043f8414b8ffa1c6c8e787090dfa05243fd8fc307aa1fc49d293d88293137c2d9942b0fe21fd458b87f6828b20142fa80050b3a064c0c591a6814f1ff40a280a7100905163ed87fd034e05143f641478a2e1c6a0a2c14505fa1fc20a2c2b51f96147409f87ff0a7a2ba440187f11bea1c6a09fcbf522d2499208cc5290b5a4b149cb411784c2037a088ccaf037e32d2000c47b08de00042b7410da6d24b145b54103a846231207fd521148d03661b78c0c81ab253c3fe40d1a57654640ad87d481930dbc71940c7820a148430084f1038e0ce42ab829a81830f8c2229170817f02d44d640b9948627a40518a0f07e217143a1942513f9028e52180b90bea028c51c89fd10060fec2e287430e921d2c38186bd0d5a1bf44f48df1074a10f49068a56817327f40518a3913a6200c1fd85c50e961bf455189e8816f44bc38d40a3814627a41fe88028147028c5168393148602dc4dd8b5d0bea00ec4e98f690e823dbc8ce8a571f6610f488f40b7948617143a18703014628b44fe80b70912122c52585bb049e47aa05bd20b13d1028e0518a5714863f6405b824f023a287a05bca5713762d742fa89d328a23dc428e82bb1fb9028e54084350146290c053d0c90be9028e2e1874314861c544e98599053a25248a4871b16ba027e246824a813b064c2fa40998072028409380be812f069400340938e3650a43ed408d900a3dcc3a782a5211a1fb2044c0770a3a150c38d87f1091a4c3c3f940778fee4c7c21e87fd0fe21fd499b86d50e0e01dc040d213053e1c6c3e888951c7d01de3f887f50ff6101c53c8fc3100501d603a82850e3601dc3fe85bd051638cc4a7848d0a324f74403904b0e861c543a08f6f00f214742ce912f0fb6063404082a5251a10f425a8efd259a0a446dc85110c0a0e1c04e8608810316ec0d14079a54a13d415287e280ef01d438d818b0ffa0654246851926464f744034075902a16f414587fd1c6609a44a74073845e1f6a037c59f278212da005c00b125501a6035820880cf070475b406388662152029cfad01ba02ac1e14051845a08ac4634035806a0654274828b1c6500d6a2887d5006a08bca2a4035848e13a41458eb4806710dc248402f93162034506402d958a489a008c24105ad003e7488f5709663cf2005c5230a4224a2003c00b1cda003c04f8e71000e0d741b48e731cee0cc480f806713ba184c21f88ec8017003c008836b0afe307c0f4800b15ca038449680628017003c1b48e7706ba39cc0448e7b095e00b46868029013e39c402f80071ad6053c017800b1cc6153c10a84671fe239ac5068291008605f2017c14f011239ec04f8e7100be00b468680071cbe47c4202821b0c2e48943168add0d321acc29a852f08960dd41a0400b801e0da473b8d6b029e022473d809f1ce2017c00586130c2e192c83e8e6b052203fc6d4400b801e0da473b8d6b029e0224257802d1a1a00a40058dd9013e39c402f800715ba00bc735822108ce15341ba82411b06076439b8cb0805f0b34122921927f60aea008c02f002239cc04f8e71001e0dac003803306d20b8c1a68073196233b401e8183010100ce0088e73000e27740178375108d00be003882880230d74007c011001e002c6ec8c2d02cd00460058dd9001e027c738802d1a1a001c0858029005e03740f49303015603846d4801108e611f473b8e73278e052c208808923bd00460058dd9002205b2017ce75001e00b460f80e1125a2aec0f2819a80232a4452c8078801f35ac737809f1ce200b4686800700520044007802f23b1003e008802d1a1a00a40078d6b0126027c7388e6f05be017c00393c706c239ec1af8e77029e4a9c855863f0c8e05c435986a9067e0c8427591f10a564064043807d1cc632c40f981d68023003c6b58e6f079e39dc008835f278d00460168d0d0052027c7388e6f05be001c1af8e730112014c309861d0d3e1a5436693a9067e0df428f80c8801f00b46868d6b012639bc003800f1ce6004473691f303be0682017c6a50d523e3c30e90af16e100466b5800f1ce639bc0088cb1013e39c4003802f00d239d2017c07d005a3434049809f1ce2002c6ec805f000e11f41c2835f018239dc0a7901900a239e2008cd6b001e39cc737800b1bb200b46868007183e361c09181311b52051c0178e630052021c0088e7508fa01da008c32f079a014c0088612805f361c01e90d30ea9003e04f8e71001637641a6834b196239b401e8d87253a042c6d4808906e200b46868007278e00a402981030c25002e007800b1ce61184046809f1ce2051402f802d1a1a001c0178119201100be017803306d639ec10a80351cc500ce00593c70c2e002c739808d005a34340038adc805f002c0178cb1006639b40078e7308c202340a280070cba058c0858d86806b002c0178cb1006639b401e821b01a100ce005800f1ce6118404f8e71000e019a005c00b06ba47cc019802d1a1a002c7368035001e051404f8e71000e02140de861700a500ce00580d5001639b4019800700ea39941b08e7b0a4a39e44f480518ad2157406c400b801e05140168d0d000e01bc0058d6b0126025c7aa863f0c823e3c801865d0c32026403a8c870d72058473a845b057a00a402880b9044a0e7c731840d20ea530a04cc00f001635ac04b802d1a1a024c04f8e71028a) (ReplayFast.packedGroup 6 0x7a41eb8073019e3f82044c4010ba602cc2cd90811fb626bc4db88c5135226d418b8089080a26b2044c5d30b163f6c61a83c301124b5c0d6440585fe12a2200cf871fb626fa138cfdb1f8608f41388e1687ff0f8c20c43fd949250aa1f5ccf10e350f7e2908eec879b2bcc38d83cd0b7a2d742dc88f925820a2a1e6c3cd225e16741f443cd96120bf41e543c989860da498f43bd8e4e01ca1c7c12101850e060d28a7286fb52b445c437ba036356a1a7ca0d0b9a262a1a1c12302cd0d0638191cf03161242000c47900010cfe11794cc866f233405a88608657487c193c2fd123906060c0807280db06cc7f7806c864b11141eb951c8643231c46b827f062e1a04462409b8286026a18ec5a11db90c6e2b38244862b0bec484430f8b4251d208bc0a9022d0c2e28a8bc4860f02e452a430584be439216fc1c115e10b6e15983f515d90b0e2c3850284eb248c5464271a5aa3d8c69d423b876e0c2211bc2a522f5089630686c10e0e482c17e84891049086e0738d9c843352dc9cb82098af21c6a0fbc1a50502001a0f4c8d313c20796027807283bf499c43e41d78572093c28290e721fd06f64d28930834708ac11688f283431c9c1328d72831b350c1988d3483070754247400b9256002c497417d9a42173469f41759c365014719416b834a058e0dc800682c3148c97d415ba2a6100c97f41498c8601ca053c0a71d26114c217835b06c2446206bcc6506523172053c84508a6029c1b392f302cd029e8c2858b26da21140828166812737fc1948dfa811b151c8f04079a9ae52e203bd04d0a1501d67c382cb261901ce03087fd00e601d4401407380c21ff4039880500f2029c03b94db011a024a03cc7fd00c201cc40280a700ea200c26f81630ffd018603c87f5100e1fcc3fe80610ffe1fdc3f89337271a3e0a03cc0790fe5020629b87de80f31fc440380810ff61ff403080730ffe20142d2848b1f061c043fb80790de20c5c49984b90fda06943ed40818fe2201c04087fc8127035c049880681af1ff438d87f30b2e1fd483180a70ff21fbc63893628127024c3fa87f70ff61fc420380d7100a01cc3fe40d79f861ffc1f582ff0ff9024e3fe88030bbe4e943fa87fb14f21fc2046c7ef1bda4d8a044c7fb01031fcc03087ff07be1fda03cc0810ffe1ff403b88070fee169c3f985970fe201e47c187f50e0210d437885f926824e3c40140818ffa01dc030880680f31fcc3f794a90daa1c1c0404077814e01da030c0610fe501d60398805014e01dc03988050b621fec06b91990ff615343f783d511de042c03a87f310261fc43fb80790f7610f421f92e30ff101e617e86f70df61c0c35e860d095a0d647b28bea80eb0f543fd8073100a1fd42bb87f280e701cc03c8b5c80e70234039880300ea1ccc40340758b7a027403a40738112201c03989010119022604e85bd011101ce2de85f5050a01cc3f940798b7a1c6c03c848d0126201c5649322812716f4864807880e701cc403808980ea024a039c8050fde02243ff81610b3e1fec1bb807319fd022640280890fea0f6c3fb4089900a1fbc04487f908624d8c71f810521fe2154142408981121fec1bb88050fde056c0a491051c7d056e28e85430e36123449240898b321fbc03c8435229238fa03bc1610ffe1fcc3f787f100ee100c0ad4077811201dc29e880282b70bf43f794fb1f86200c3ed8375045e521c06a918d02b505863f887f30fde3e0c38387030e921cac0b581610b2e4f8440187e1256a4d8a0b5d3ef1009058e3f887f305fa1fbc90e88051c7e165c3f787f10fe63e0c381872b02c2200c38486d705fa14649b19333256a436c3fc87f5106a416a0b0c37500e61552053c0a70fe5056e38d848d0fe640c428e930f0fe1035e22d80d70e361fbc4808e3e81af13ac38d848d0572035c0d38fcb261a1fbc28e843d26c60ae4127871b240a0a5c3fc80f726fa1fca06bc80501ae1ffc0a4851d05723fa440187fb0e363ff40e395150e2a1cac17887f280f320145ae8079100e052e14588f882932d7415c94d880f320143f780d70ffe1c6c2468b5d0b3a412c05b87430e821c547b780790a42200c3f882ff0fea06c49b140d7900a035c9f787490c1a1d0c38a871b091a167c7bc818b016e35e40a491f70fe5052640187f309220c0434b87f481af201438d848d16ba4fbc3a187150292201c96e851d01ad052640293ef0e861c5438d848d16ba14a406bd40709e9024e402859d0fc2024c402808d9c7e02743f740758fde1fcc04680750ffd02360e994e50a3a023203ac80529d61fc2030c06100ea200a030c7f10fb601843fe40758ffa1fc406b8149100a16cc26f8fc300ea0f541b8837323461fec38d942b091a1fd45e187f682931ff417e859d172202dc3fa8269036205160ca849080eb1ff43f882fd00ea20142cb85b31f861744140824f028a3cac85392d7061231141db814b1ca1051603a88050b6617441408fc30b2e1ff40a2814908ee052e94480d4828b0f543f787fd0fe20bf414f90330fa237b43fa8309284a37ec35582c505820cdc7618f13062a158413184d681af1ff40a281a709be05ac0a58ff301a9018617e8375103e1c6c0ad818b01aa0c440e980610cee035a0adc37505fa2d0ca43851d045644143f0414b8ffa029c4038145034e1fb43ed871b239e1c0438186f10e56)) (q (ReplayFast.packedGroup 6 0x1cc0438d4c82b703340969035017a4b9c0418fdb0372095404180cd025a48d481a80bd25ce3f6c0dc923f00da073a096cfdb025a02240418fdb0802038402582d5059e249c171912902b50b567ed8089080201b41908fc3019a47d416a85c922e64b5c21c8597073e164c8748fc905c6137428e90db0106012c070892721a6471c07b82c92a0207a41d0841728ba1c821cfd33505ce34cc09e432185aa020c0668fdb08020384025857f124e436c2b284e485bb546406a83e319f90b567ed804b00da033404185cf0b6610e42cb90a705aa06dc0b58d2d13150b567ed80890096020c2e785b301c2429c03981b713160b3c6ef845d13ca080e0d289a88107033421c8597032a1e2458c9235206a1314a3f90db210e05ec0ff80cd0872165c8a48faf069233cc91a86970b16173c0ec806d009613941c28203040a11640418f5103823392102c26f07922fe2101d2c100da285a041c0cd206a3f6c04480e1073e012c1018205010603e674781c11d9d020e08580f90106438c16581210d3a187c6a382dd0c563b2c1088e8a840b32cc0e08cc484073a140e08ec081f3020c56f869d05ba380a066cfdb00da03340398725120605a457a40cd80e6080c07c80cd07c23f6c16a83c329ba081216acfdb0cd203341f080f9040b01b42008fdb03d2285c1f18d9f019e21cc0ac80751c19080e7ed812d181e240c025808902b71084039412da14e06ca08bc3e300e5040ea8c80d502b24aea07cd42f019b165c06685db00da10c47bf845901f2492a060c0c11ac503e603680cd0862022422c82c92a01033603680cd09e6164c1c98f9908b1033687390e9273e0f02036cc03019a01b40ad84351be501b66018089019a10d4036848105964ecc279406d819a10d47ed808901f2426c1678c0308024c9c025859709e6162c2c783650b9e0da4036819506da249c9c581b90a263f0c28d406d859e4a24272836d09ba4e2c03640f9819a03d621a85ec819b300c7ed80e108023f6c1848073019a121405f832b07ce34aa066cfdb080201cc06180cd1352308c4ed40cd809e012a043c04f244224da03ac401011201cc0f483e300960b3c03a8a171da50216a6e81170b29012e2008073010e04b4042807308023f6c2cb82d5009619a40f18205019a0ecc8a48349118a0fac6cb40cd80960814059820300e610047ed80cd118a033c46881e902b252e432480f4819b04b4042843509e5012e081812d22860b540ec8203010a02240398401057a03340678af505960b3c6c28d710eca234410988c900960c8407c8ff48643033c6a48a9503d2415c61a42d5810a2fda102c085025a0f4c6474203810a2182096c073010a0cdc06184011fb6032c46280cf01c233ea081cfdb01c1032e039840107ba2332042c07308020214043c3e7119102164658085011210047e18073057a0c8446440859fb603840658087021602247ed82bd1aae02141648d710116040c1018d63025a11bc0fd86711add080e15e8fdb0112032c1648d7103b2042c7f78d6d08de0844101847a825b32846b8818b0e9a241c10241038196236c0818371032a358c04282a500e61004096951906be0d841ff931f01fd04b604384370bd9021604382d5010a0902081c1951ac6309c6cd83772a3102160658073010e0b540968d63020607646ab8d8502160214237820103ea32848298d6e88df021c0398af50196436c9c98ea308e904b696c81ff15ea436c8c941038056009c6b181fd194103367ed88c481973f6ca9240c1819e032c081925c810f022403984011fb6165c15e82cb059e0384237812d019e033404380c10262048c84d81fb053103062008fdb011201cc0b282bd0b2e0b2c16780e1025a238c0678153041a2d6c28b88db11ce03046e788e8810f1d9c0ec810b0b2e11dc24a848f19aa021c1098ff4892b2a1c68b8eb9024251fc6a58daf1cce05ec3338e98891f1cec10882131fde39f2096c1d9021636146b88213025a358c23b847b8e76328223bc2030ea904b6109810b00e61d1c650812d0eaa07ec71088ea88df03840858073032a11bc6b18d851ae2084c3a38ca1026204b48de83c708eb339c6c6446f819e2312200c401119d119e9c58f7a88bb46440e1845d1c2e118e1678cfc88bb03b40798d4f059e35a2210caf5059e1082229cc91041902fe3f680bf10e511460ca823d09c9113e8a78194885b06944d7442195f2385a20ccaf500e510060f289dc82d749fc2bf8ae0827f071c7e040fd841a03f410240899fb6420409f808902d626ba044c13f011242047ed8419118a23242008072883304fc8408fdb00e606e404b8405809e26a20b5c16b119d1006067831707ce20846c886691a710f5e96c919283e30b440f88294862b0c8c01081ba835b165c944851924c6000611e8000827f42044f281e511ad02260449081027e182c840808913ca04fc5058f87149e06b460181e9062a27e20d6c0892102286a09fc5d30166162c7ed813e8113174c059858b1fb6022409fc3c325ae06b40394089827e02247ed90810372001c0d288cc827f04fc7c3808911be06948408fdb02c504fe04485d3027e0f5c6e4809687af300c43080b500e504fe1cf80890ba616248408fdb07ae07a4467840113ba286417f8a191456069409f851d0a521c6c28a850d06123d8c7414401959617521ebc0891fb6) (q (ReplayFast.packedGroup 6 0x16c02f805d28de36ac0fd90db0eaa090a1a3d13104ae0232121c05b00be0174a378dab1b4607cc6d682c50f261e5c3ca90630f35021e095805b00be021c28c869726661e1c12187a50f461e4c3d0912308821bb437787110eba442c7d987a70f16093c89842438efa016c02f805904861ee450390f906024512121c77b00b6017c02c912308821bb437786c10e221d741ab910b06021e543d68fb32262093c3c64087810e090c3e383470f55090e095808706a601ac0f482432262145c0e9859104ae22a2121c05f04861e8490387a686a7016c02f87c30f3a1f343de912308821bb437787110eba3ecc3c8824f22621f22043c433025601ac043836522dd021e215839b0732021a069d01d01a50d1e02d805f00b21f343df87b706aa443c82f43378f0e090c19b879c8487017c02c835504861aec37387b2866f016c3de87910e1e1ed2190c59700be01743cc87c10f861f1c27b87110eb652dc3c781050b6a093c4a2431d80be1ea43d587a7240e04143d0412b825607be2cb81ef0bb90b761ad920e85ab153c46d4273996633ac2598cda80f301e43c2811f00f21e1401783d504e607bc0398761213602d42178fd50ef509ce03c8785005e100c3bb411f83de266203cc273023e1e143bd802f07aa016c02f80730ef21dcc1c6843f20be01e4375876f0dba09fc1e8877f29621b2c3c14273823e1f143dc87af005e0f5402d81a705aa1e3c2d89411087a09ca16ac7c7034e1e3c3d7802f07aa016c2258273962a1d7a08fc78500e600bc1ea859700b6016413981ef249207a43b08159016a047c32b86d307521dcc17d877484e71ddc0f7926e84e30cdc039424380be016402e913906a9055601d8b5d03ce166421c9149048605542fa803b03ce09c44b1895512da168c17e85c1243a1d244ce860d0362267c4bf8555045e0df2138c24302aa17d40f389a70bea168c13886f904de25644b982a7251909c621e803b16ba17d4138827312d625ca139c5c10e861d243a587030d7a1ab437e83a527fd09c613782fd243a457c452424382aa17d401d8b5d03ce10e42cc824312ce256c4a889790b460fdc2e0874b0dfa45443f3897f2239090e01d81e7087216648a48b5c844b090c49c41e783ce2d742fa81550b7a28dc1388273154a257452e8a9b22b2145c2d18373243a170c55c87430e921af4112835323822af2139c5f509f62a644408c7684e317d42de8a37156e31dc5034255a26a09547b041e796ba00ec2fa81e902ba079c4f8806313e644d418e825581ee0ce45a741e7a8ca17043a08f6f16ba13ec50189ad27ca284c8c6873303cd085681182148487018c4f9421588661f5c94c887e83cf2d742de8a7f060e0ddc27d8cff0e5a282a0aac21502aa0a8444681e71bda09540aa8243128d09560f481e702aa06c412185c50b820fec9de42438e9218340f4821502aa07645008a571eba08b400a809d13ad085612182150542027482587430e0607641384243842a17d40ec8272842b09540aa81e723fa16f450b928d054a08541218297049e0a22121c1d903ce07a48fe80f728c244d4a0d421582aa079c8fe8a1708b216f4a29840b1e0d079e10a81e702aa0a840ec8243111a412c3a18703032609c695d886c8487079c0ec8273042b07640ae41e78b7a05542fa81d9053a28dc9ff948528c616749a785be82bb272ca4284fb27d1055613881e928a617143a586fd0e92183412185df054207642de829d0c1e1dc427593e909f627142cc843922a20c1c17890071eba54d410a815502ba079c3199401068d0ac62a8916b08c909c6121825583b222b2121c1e90486512c2e242438b7a17d4121830725ba14743a187490e061c5430694d30aa60954a4d82712802235a138c5f525ba14742de8243060e1d2430681e70aa5095638d93b710d9090e2fa81e925ba14742ff871b091a512c2e286070e861c549d0420597d22f7c2a78bee83a3290c50c8a091f2227da0e7c29f0ec105fe9278ace82eb13e40df82b082b72ea40d28a8a825b41bc10640cda702022601d931c8007145c0cc817f03a2000a043c023287e528a042d3110331000e001850c810706fc71e4075910a0052036d06505ad00be04185b30b9e00bc25f8fdb01124e2c066859700e6021457a82cb291606ca025c179110500be0398fdb005e4b6406f80cd00da01d441a8086805f3f6c070808900ea012c036802f059e1064066c12d019a01ca096c075010616cc2e78fdb0b2e12fc4cb80c5003206ca066c08900ea0f5c7ed866900da20d40258463005d021e025808915ea0b3c68840838106139404340c1879e3632043c08300ea01b40258401106a0c241c28ae113c627a47978adb0e1630fc435408380ea0c2403a806d00963f6c07088350372020c96c8195232608f4688807281073f6c044840100da020c070835d037201d441a804b04e2249c16782dd018201ca041cfdb01c201b403a883500963f6c0398083010e4b5496c845123263442043c073080201b403a883500963f6c13880871ac6033c202408380e6012c7ed85970b9e2b84121858b135227940ca8087034a05d203ac06d0112020c0968faf019a0b2ca80845900e90336066812d246a162c2e783951f5e020c7ed843901c201b4025859702b63f0c1c28205039e45241a48459070a07a450b945d1e9e3d24a3b9290839f) (ReplayFast.packedGroup 6 0x1c48c685bd09c254fa0a9c15300e20d52121c07704f5085610a814b80e216f40a54215807601c498e4077842a0d5c121807100ee0d56a7693e907b65182178c29d1271090e03b85b1048508562d885b903a201dc5108a450e3622bc4f541d180e20a120a9c071290901de2d88a11141201dc2dc8071050a00ec21b85812292521203bc5b906fe079c038828506aa16dc2cd85df00ee15342e187490e96183437e81e9147e28644e689f705e23d743dd953503a21474111822d087a10fc0a98e1f004e08544a140778b720dfc0f3835500ee01c451389cd1bde4c6a03bc5b900e20a142d8859b0b861d0c3748a3300ee145418340778b1202e450c853900ed0d5e2c4858d06ad0e6602f943686ff0d542d8837f1421090e52285b111ba16e42db8a4d144226f412189ea86ff16c451085b7149a27fc522848b17850df600a92c886af44442f58fbe86ab16c45af405fa8e20ad41aa920d00be50421aad0c928e20ad41b685f300bf017c8bd41ef83de2c42064c1950191086e10d8d4286a73d2c7ac84111b890d2615a8bb280bf0b3c02f4071856a01c488442e180e621e405a89ee859b4214335421386be3e2a0dec08f02a205820b9c08f0379058687781bc80df148c2ef848b04b20b84037938702c250047b9874902e6183481d92f7011e0b3204dc1430426026c32f807a866f15741af85f0864f20b4190819509224814177874329da1c0c10884ad23ca232407f88cd1722232a190c943127624f41ed8938863b10dc99042ef8b8216842e283cd05c2167c50d949b12025182170d04b26721702001c00306fd0b7e001900885a3000c65542cd8006381203dc00300f509d6001862c837b000c31941a3837a068c4b2822f118509cea0a8d5084ab51dc46c42438b5e2c6c99b4211864e19520fec441089629ea0f9cfe909be52c40ef8263227507c60f288d083df173464141dfa43214f426f90f0839f00bc8cc414f86c251f2098c8371d8d04ae201802e825300bc140407d805e53ea013c26f1461002e001925f005e478c0ec82bd01c236040e781b9000e002c8508f0d004e053c1668a511d6a05a4108926d08fa3c0a013c02723c6497c0dc81cf01c20b4439e81fd03e6383a005c0270252478c92f81b9039e499c2cb8ff3026211dc8a488670016077a013d25f01c2478c0dc81cf057a07647f9802f19a2009c16694c900fa100c0b280c3017e349a03ecff3039e478c92f81b90252530c095851721b605a2013c07d004e001c5288eb511b60844119867d0cf6185c3108c470e320dd486b8f02839f497c07081ab970a01ca095d2670a96077c7d288f506ba2902094c12923c6497c0dc85d10b1a03840398b85059a532447281f110cd04a68f1925f0372001c0ec82bd14a23ad4472891305be033c889410783f2419a079d38b052901c62dc85b1050e017e02f80a70b6e16e40dc800705a216c40798129020e49bc03881ab025501c60388195000a29341b781a510d232a2095c5b10b6e138c743410781e616dc2dc81b905a216c408341298b6e16e42d885812492041e0708987299103ce2dc85b1137a16e4079405f8b6e16e40dc85b100be03848ff84e3299226f4079c5f51369017e2db85b90372001c16882230b62166c079843d0bee147402f8107035604a40959101151504ae0959101175104ae04b910111b504a608385b90b6e06e407982d3035616e42db85b1000e017c2fa815301c2138ca648a8518ce29f2083c5b90b6e16c40dc800701e6017c168843d0bee430c1208539079a29aa02fca4d123e09d421f805e81e716c409488dd0b6e16e42d881b9000e04a4169815301e6041c0d289bc825316e42db82d302a603cc34881e8820f16c42db8a4d03d2319c51440f38372286c003842d119d017e541809712310176078807280b7074c083913080b303cc1bd400382520a74001805b0e8617042d0876d00be0164480800300b61d0c02e405f8006016c3a193950edd0176825878680b7017402d86e900b204a4001805f03d2073c031877904aa1dea02fc11b00b1016e3ba877d0d7a04ac374805b00b204a414e829f0ed6018c3b1405984861d0c35e877d03de1e9c02f80590f3e0bf41ab41ef8efa000c88587170e8a07ba02ec05d0251090e0f78002826b097ca5a4129826a000c3b8809d000604a40f7c3cd0b8904d60018129026a16843d841358b82000a094c7710e861c543be910b025104ae02f8059227d04a6001809d0f01016e02d805f0eee43e43bd411f818616649f64079a1fe106c9df400380f21dc40e7878500f2047c00140878b6a2582001c0030ee2017614e8768800704a4a3781290006021c02c805d06ca04ac09a8cbf010e016402e835b02da32ec652846103d104d6148816d026904ae043812b02520d941b180590006165c2a282e106920bbc1b3816d0f0e4b8409a81ef052625142d9877f1ec6285c13941ef80b201746618cbf0bc232da094c08700b2000c02f805d19722b541488cd32a0205b409e8ca70f0e04a44d18ce08253017c02c85e119c60d8466e846105821e62001c003010e2b5409481ee800704ac043816d28de000c170834905de4b84121813908724e4a121c12b025254c419083370639000e188803f000504ae0438433020a05b409c40878256021c1a982430ef90d4e035845722dd090e03583470b2e))))) (q (q (q (ReplayFast.packedGroup 6 0x4361988c5c801b296c4ee800d021a276a006c15313520034101842f086e277c43b844b1f7601ca0a9c1530412003415e831d04050436006843504050036086800d21b607aa086c1e904de27b44ed820b021a07dc0ac815313be110410b91d70432020424c8fbf03a609548468ff713d2147415285e8843307dc4ef89e30e3620d410889d90676359210bc1590412054a105c15902a64fcc104c1a7138107de0fb810b03d74c840f5815883ef00340a98597249221da0acc9e300e6054c137800d13da07a44d4815913ba426c86d843110ee277c9228cac82b307dc4d481e900e604341378153041252c48f1820b10ee1214061815902d23402105c1f7001a054c84d802f07aa1984108838503ce25a2104c9ed0b52276c0a9802f07aa00342cb82092492277c4ec82110882416c6b286cf06720cec7b7871b1182178a104c153005e173424280c30612084469a4203801a426c0a941f79382296c0f488c913520a9c15e810d001a054ca31932113c607dc4f48fc3266637b41ea89df13b608442b941f784321d6c3068c2b04123f5a086c9e503ee1c6c464810d13c5063e2a58e96821b296c294810d02a6069c4d4820b001a2074101823d13d104369908a5b03ee043408cc5290e3504360fb810d02a60034999871b13be054c4f1800d0b2e20046f689d9042246c2086c10d095e09bc10581f714b6054c4f4854b11ea232408c827f031d04660a9800d13320e140f38f04821b054c0068999023207dc08689e914b6085c121824913b2054c01783d504de07dc25788f513d2296c1508afd160611045898994854327a424982a115f61c7c46442a1a7ee07a2124caa1153a2a7c9fb8a98848721c452d4217801a4ccc0a9411983ee04344f48a5b001a054c2cb8a6d14ca266453493f72492299a086ca5b001a054c2cb9333021a299c08c8441100229a208cc153001a4ccc0868a6714b6085c29489e309161694904833b14c9043652d82170a52054c10588c913c6003499981a5103a0464086823d153a26642208a9e842f1c6c0fbc26f13da082c0fb82a50b0507de0fb89e926561d5c38185230416278c8b687290e5d07de105883103ed027e11e802f0b2e027a0fbc21703ee270210bc8c9042e082c25789c102a600bc11e8d3b237e0d3a10bc15313c6082c0068597048607a44ec91d721b649244ed89df113211043808f6f042e3ecc4d4424382a6082c2cb883d23ad085e188825523ad07de4648217057a096425792d503ed085e0c5815313c60af4105800d13524c848b688952666423438081e913be0a942f3420b9192278ca31820b13b624dc0a9802f07aa00342cb9221054221dc92489df29f22762105c00d21b647520c7c9c10a46224411782a5211a093ca63871a801b063c4f4800d138214649f9418f8a9a00340a989c114b6518c28b871b13c614840c787170e2a1bfc39593252422524421e821106e232040f3418f94b60034a3185170e3614844f184f12642031c95c89d8828f0ff44a9400d801a051c464800d02a600bc38d89370a2a48844f489e3032a296c150822b10ee063c152820b042b0c2410889891c55082e4ec8153005e0f54201909503d2496ca2b93c2831f296c4f189d902a600bc0c7840300e607a492d83ff13b9063e18482111c463f1471b400d89d607ac0a985db041627a4a9889e3119206540c7821509be52c40398217059e262c951800d1a16039c0708d66801b1cf40068936842f176ca988195048508560a9802f03d6082c4f488c90bb654c40ca89e3031e08542e68073042e090e0708dd2842f054c01785cd11920b3c0dc898a842b38cc0dc85651419082e52d89e303d626a424685210b52082c15285e5102e1d5c381871513b23f7c908420b82a600bc1ea820b0afa09244ec82952842071c4ed864f080607a2105c5a90bb6054c4ec8215041610f43f4834b0c0508562468521005e47ec92182110806496a105c9d906720cec4ef842519da0e1c10884ec840713ac2a685df095e152c29084e50372080c74b41eb834e054e4f5820b02a6145428b81eb0326518a0a9c9eb0486054c17787411ede1d0c381821514b6085c10581d313c6054c13dd08d04aa0a94188871d23dd054e105821514b6177c4f582c302a50956035824f226240ac080901c842b27ac105821528c5090e105821513d5085e4f5820b2642085604e89e284171c6c4f58a5b0416278c5ae82ef06821d0a105c9eb13c62d7417787411ede1d0c38a871b049e46044f28703242216743a4860d13b2084498481b113d1079e12a81e8835b148438b87590fc9054e4f18155100200ea04fc1ad0b9a54ca013c02702a6074417787430e2a01c404f4153804e01c42de81530199027e98a809f2639054e48088ac804f009c0388153011a16f401a408d83a213ac08580710b7a076428b81d3231a023410591b509c60a0c74f8cd1000e085c0bbc177216102360358347020202320a9c02703a21ccc038815303ce53b2013c2151096009a10ac02700e216f44808034804f054c560802700e216f41458982804f054c17782b90e961bf43a4860d00ee009c5038a0f12be0ac2013c1530b7a0bbc3a1920521fe03dc7fe81c705721d2c37e87490c1a1c5437480770bbe07a4183871b05620ddc1bc8027234a27dc21e8ad72a29054e0a582150486054c21b81d12292) (ReplayFast.packedGroup 6 0x24b2129c01304a50bc600992b085cf004c8a442d1802620f2161c013268506260098188857f004c22342b18026131a150c01322590a3600986ae8517004c3494279802609e2144c01322a109ee00984cc8013004c0044275802612ea137c013293d09a6009949c84bb004c944424980264ed2121c01321bd08d600992c28467004c95b418580260612112c013244d086600990d8842f004c860420f8026421a105c0132151082600982e6840f004c7c641f780263e020d7c0130b2903367d680dd072e0f12051c0130bb900c601881af011a0034066801302aa00ec142883d134e168c178917d290900c60d7803127d200c4046820703ee412c3a086d9035e00ec14281d9079626ac03989f10c220892018c00d011a081c0fb904b0e861c0c3a086830e92183435e859d035e033401d8155086e0bf490e920b095a12242bd8013050a4544051882506ea145c67f8359134e0afc018825c840f004c04681af019a0554006803b050a029c41e8089053a51844d38e3f27d20be41c680cf05fa4874754863b114907de04681af001a0fa42e287430e921af430680130076055421b828527fe45442818a010146145c2c8896e83d71d4c93740cd811a00340d781eb1012270c17e8a5f0b7e1d0c38180cc83d7004c046803b035e055441e8284819b24d4256408d835e023456181af011a2984066880b0b7a0a242058b54819b06bca768013035e0234530802b0b7a4ad456180e10512202c0678644811b26d414e81f7035e07ac066800d005637b404691fd1336263c4d08fe70111081629c85f083ef004c0d7802b050a20f4a7641eb835e53b40d7931d136a4c2c0d7828503d60a9c52341eb8b821d047b78a1900c6291c044844b1fa503360d7800d0b7a009c1428a09019a53b41f8806303ee02243a186d103d507de7ec8bf283e3004c95a41af8bea06ba0f5c73f13ed07960f2800c83c337b41c241a9990600320cdc3230afe4e0a0bdc51703a609ea0bcc255062105ce1fc800c82e30b0499f4153854a2b32086c2ad0d1205ca06cc0131001035e310827481630dd4006408983e2003202bc49103160bbc3a18703028a4c74a0091cf271209a498a40558112124415c8fe9236a107a015c2590111004e02b802b00aa004c05885d715fd01561ae802b801a00ac21e85970b320c2406b805506620ca45b18c6108e23e9c58f4055801a166418480d70056165c02a8471081900ae2cc800d2a3e00ac18480d7846a0ccc1978c5480570d7401540578b2e16640cd402b8056004c05885d70ade0dac00685970b3210245e5405598aa0cb462c402b8bb20f5423f930680530cd400640138162165c06c859702a6015c086801301ae00ac01484e918dd00a60588bfb0bae065487581710032076496c88db095e17642cc817b02f20af40d48055005203145ee8889040a12742618be68353184c30d900d0cfe06a4119820f183505e60bd85970bae02c40ca90eb02e2006496c84af02f2184c80681a90516001a0bdc59709d253ca0bcc59900aa00a40628be082a7004c2cb8153016205e206cc4e91879015e06b80b101b205ec0cc804300ae30ec61b819f8662003202bc0570026165c0a9c1c102a5015e06c906901ae05ec0cc8043032a0764086801311b6067c2cc805719ce316202bc4af0a9e015c62e8c2118be12742618c5480af12bc02b86130c2a1a7c310828d21c62f5c5ec84c3179d067e0588c3b179230dc582805682f3548c61e402b8b2e004c015815389d230a2015c10d0b2e004c0a988db02f200ac25780d729de40343098c4703d613a463781f700ae213c62e4179895e004c06b8c09182612742a78c11182e130c60c415382a6070c0e08c0882a702c460581bf1839043600980d70162165c2718c3d18de30a40e088db0a9e054c63a401381ae02c42cb85d7033e004c27191bf187a31bc0f0810d182e081c0e1836f117e22f445d854f0a11043605885d702f204320f0c1d9032a07820f5c0d70b2e13a4a8d40138b2e004c06b84e90415004e10480d70996133c6378c750a9e236c0e18c4d182e53cc009804b201e07ac62e8bd718a22ff41a8814d05a1082ea8d800c841302c461e84cb0162035c61d8c3904070cb400641f7982e02c42cb85d7041a07dc01a40d781ae036605885970b3213a461e8c17038654e46738c5c81af036406b41ed81ce01ca0f5c0b10bae05e4133938b021b43ac0ca40d7801a548c1ae80d681b3010c2cc9098816302c4101810c816304340f5836301b2165c2cc84e909ce02c4660819503da0c241048bc706420dba104c0d9001a165c2cc8975130225ec4be830f12ed07ae006859903d608241849292841307ac00685970b320cb410441eb840600342cb859918ca0cbc63940d983b2065406c410d8b2e16640cd8c7281b303640f5810d001a16640f68bd3066254ea0f6c59709ce16640f68c130416132c4278c2518b206fc673420b801a165c2cc8c6104130cbc2048c6a83db00342cb8599065a0cc419a81ed0812318a0f6c5970b3254f2086c00d18de2f5ca8d884f021907ae0ec81ea83c330cc0f08c1681b3076406c81eb840608fc41681ea81b3547c0ec85d90b2e166406c91b3090e2d7c0f68c1481b303642cc83a31891080e2cb92aa83ef20b41b740d98b2e065406c41eb8b2e13420acd20b0019054e006836b2a35)) (q (ReplayFast.packedGroup 6 0x156400640579dee003201bc0c500ae1244575803680af001417787430e06062c256803b85fa0032002c0370076015c21c809d00d200dc1c980890b2601bc01d85f505de1d0c3818071000a062c8e78b2f023a2d3204ec03b0bea3e24002406f813a00ea034c0850009015e248818b007617d417787430e06049a02ad0bf011100ee01d8055050a0bbc12787430e8a1c5402b848d018e092c500405b96d206ba02bc71b00ab27c40628517006e4fac0628517006e0554480824f211a44c4152926f21b603dc044943b226a128201dc037018a015c02a805b00761244177818b0e861c0c8e780691a7a01bc5598aa7155a2aa4126908c80df00dc062805700b600ec248818b05de1d0c38191cf00d234f49b0809d26f6022459793cd167101a6557809d1691016e02b8037018a016c5578b310bea0fd46d3937b16764f34044405b806e1a5c062405580ae00dc0388055155d015e02b82bd006e02e402ac0c50d2e015202bca01006e0314034805b079a412c3a586fd00ae2cc459d8171016d015e15e828520961d047b787430e2a177c01b852d021e4a34037843d252e33b402b81b10391043e01b82bd050a14b412783cd20961d2c37e87411ede1d0c38a86e90e060a9491e829501ee071c08791cf252e54540c585e1092206c40828a1b1f9e0222087cb2f1672417c22280891cc2472444d406f965e4d5459c405b806e0314037908d054a4a347b9851d2046046c05b805b01124d2ca1c405b849e47f402d9345092102de5989355167501be062815500d334f405c4037806e00ec5ae80c505a2055201bc0c505de1d0c381803700de01a45a9818b02f21242034c06f006e01a4062851705de1d047b787430dd21c0c127908d03a644c415280f71ee61c7428e850f067243e4044806323de1242034c06f0222009c0628517021e00dc17787430dd202dc127913101ee0a7c44f806300d2532c044406f82220bbc013803700de1d14127871b01722804063c59d035901be17787430e0608e42ba806e816f009c01b8ab3238a2042037c301016d00de01b8111164a009c594806f164216741778745018a093c0d68b23211a054c88240378222283c088814302ba00dc044871b004e0bbc3a18715018e284a01bc11102860574127802705de1d0c38a86e90e0603140ec817b030e2d9c24692110676472c01b82f7038e19cc14d83912651061e17787490c1a1d0c0eb871a82f704440a1815d049e0bbc3a18703004e473c5b3811d16ad057612780c505de1d0c37487030a2e0274898817900c603dc034818b01120ce497a84a682870bbc3a187030922062c98c8127813a21b2088c0c5022207c4087931902220bbc3a18703024e062c08780c516a607c49b5411185de1d0c38181270316043c0a18b5305de1d0c38187411ede03149b5811102f621b20a1c10f05de1d0c38181270316473c06287411ede4c64088817b0e35049e062849103e20314248810f05de1d141278179022207a438d812709f6050c7bb808882874a0c15293551405049e3a586fd0e823dbc4f789c3064a27c2088c0271165043e00680050316027417787431d560bfc38191cf26ba3aaa07ec4250111031641680c481a7468404440c58b7a22b40698437018a0aa45ae40c5818a521417787430e0603f48ee952927d103f606988ad086e16f415440d382ba03160698031001a22b4a3083e5030e07ac04480c501b23ff415c841f254613fc91440d3915a518406980d7a3fa0222069c9cb02aa031489b9134818b4ffc8259461023a093c018407f8b1e043a036c00d06d20d7c641406b8b62137ca5881df1fd24864134836909a5019617d800c804b01b40178165086e00340958309031a11c4012806504fe03842e6806b21360d740fd82dd05e60a6c09383bc80db10dc0128065001a0594143807f208201b442485ed04ba083c274800513160ef40398a45120a19d46f2407f804a080406c4065886e404c10080a2804b05944c2853b004a0374032812b09d20a1c0d540658a760b6a012cd8b130a031400c80d3004a06cc1598c40804b03f467384370bfa059400683090622009454981bf000d009607e8ce7086e362c069802f0bfa05944c2800d0612063406280250622076408585cd0126262c0888361059201fc16c935100ca08840a180d681fb10dc0b2898501a600bc06e8d8b0bfa0034184818d08e20314012831103b2042c15e834b0b9a0d3c07e9040869f024c15e82c926a2050c66b8d8f1b750d2e6f38ab51dd249e4a5040d3886e05941888005061214ec09c807309d228546c780d323050d1e1ec800c85530a2401a40d3886e0aa405140698202074c069824500d1000628c8000866312fc26481ae865715a4122802f09d106360c681ee86433ba477184111b6106361b183210906176c907840300fa0cc4191836b21e606342e684df018646a408a904f06560f7c0ed418d8642120c2ed920f080601f42b580c3031a0454827832b03b6148479a4331803e0bac17692e101be0c8490784031d360cc41de407d88aa01f2198c5cd029101f61988f6d00f905d60ba800c868300bc456433597f20032198d31f001a100c1b0836b061207ba196c00d06430da40f7431d841244a20ebc7150e06123433292108027004c0eb402d802600b2188c013074d043e009810e861f004c24d42f98026) (q (ReplayFast.packedGroup 6 0x69c05f85a903b6487c0a1813f00f6413a09fc521091a30ac09f875b0e06455c39582a51035050e046807d022a176c28b904f0a42123409f87010e063dbc39594ab1fda154209fc2110949017e06e83bc800302cc0b28437026e000409f930300e6190c012805f050d04fe0b28d8b086e049c21b8c0302ca04dc98185cd0779000605982af06be309c1ea80251b1646f4145832d0001049e16b80a30402004208ece0b040637fa08dc12b0065044678084111b69043e03b80fc821b009c03b83c080b301641bd80e91b4104260958146801b0ca40064105865e0032026c04d001903ee199800c809f013c00640d187e60032064c3e70019031618b800c8173103c1ce4089884e022205bc4290111029e2158088813f0d14044409d883a022204dc4570111024e0828088811f10cc04440778862022202fc193139100de04f80328007023c001402d805a0bc201ac2a711c1004e01b803500ee004c2d88ded080e073a01bc035057215047e54031801a06540b78ea101a24a02009c031115a00c4009937f056a3ee41cc805f2496157c2b280a30be617dc20d858d1fc6422a018c733006216c40194031a582004c0188035066e00349e2825d012600da04ac3b10412128c91740938476466201ac013006a139a042cde90b9a37f2037c0930019004e03780130a3215042b5407982d60032009c01300ee01bc2d8830b0171004e0098079010a176c02f828c810b0a042e880c480f301dc037830b0c1e084ca08401380ee01bc18580150b720ae49df8013245101be1a4807900de146455f8ae3006501e61ad90ba80df01dc307406b832a003433a864301aa3a82034c207010900de0f78334806b3fa415a853d006a00dc28c856d00c7137c0194035a432115c01a403780d601e201ad219006a14542b2800d0b6e14f403b836921e2134c0c2806903e6022438d803700c501a67f482b7036500de00082fd03d2065c037403581124864006843d00ee0cf40008e690e36025490887010e121b9c36186d7006e542c01a8373294900d62db8077006a01a204ac001001a16dc03b82fd013600d66f692c1006901de03e806300fa032403b8095013a0ad413b4095819201dc03e8001014e022438d848d0676025405b85f1087a104c37586ff02b102de03e80a701121c6c19d80010a3a14f427880fb016d0326053808900fa0004064851d0a7a14e405b871b067613c407dc7170dfe3e0c00640c980fa4fac28c807921fa4fac28a800d00fa16dc05b858d014e022438d8001091a3e0c38086f3027e472a04ec7330a72212c4b88077040a43140ea91b903764a6c05b8195013a0a0c71a404986e6003201ac049053e00d2063c5190586036454492d90d1901c628c8712806701cc006804f006500de038946b006d00060008a44818b000406440b980020df205bc00114990276000836e8137000450a409580020c0a046c001111501e6000935880e300045bc406f80022882034c001164d018e00089fe80930004558403780022cf201ac001113900ce00088dc806316e415c93671fd2093c14b825d21ce01e41298108804f0e4c0444005849e06ba000c00100de00140138439051201c42de806900690016037810b0066000401b80050b7a0034273803105de064c3a4866d013a076428b806303a605e412a818b202e088c0e2804d009209140f884eb0b0a1fac7568f9319d1022e045809a80df00140468001000a064c98e4033800a02341278095006616f441680348067025400085150066065406c8490806716ec24c81af19820d941028339070e0bbc3a186e9000a01bc8f5803280df16ec24c81af19820d941028515070e0bbc0028851064e01ba019c03301110256000807b893240aa037c74b0dfa1d047b787430dd2001404487eb08260ce466090f30a3a49cc5d38b450f762eea019c7eb082500ae5ac800c8003000404a8144800301bc38d85bd00020c1c82587411ede167404a80370b7a5024a66852122ae0cfc118822702a201ec15682591fd600aa000c0b7012a001412e803300624c7412e80011c9502de0028a33016e412c3a586fd000a01cc6568a18816f025405b904b0e961bf400280b9251a2174152851d079a228c2358171112502e60028445114502de82587411ede167401b80b70062096405c9409299a455c19f84490462089c0b0407b8d1601ea05bc0051465025601b8005012a02dc15e806f0b3a412c3a487410c1a3dbc0188259018a4dec6d380f70112031c07d8ba328125334a489157089a089c08640fba85a148452140c7800a2e8489a8b7c818b00944e4406f800a01bc52340b780de00145238037012a02dc05c833f0e3502de2ce8095050a0bbc3a08f6f0e92183412c8005006e2b4456994cd2922455ca0482270379025604a843704ba0276002882d29d90256085806f000a00540ec8519013a02dc14282bd01461a5c11e8433011203145478bb7168a2d942d183ed0b861d0c36886e91e224734a4a8095088603ec1518652818b0a142de8237269502de037809d05de093c3a08f6f018a02dc044928308660414152913320a103160028a46816f1d14002811d25f22cb419d8b7c813b01bc0028ba720961d0c36880150a322cd405186970866281c044873f001901be0a581d080d32404018403791aa0016018803705de1d0c38180050e36) (ReplayFast.packedGroup 6 0x3c0f1832303520ee4105818e825b0d6c0664103806604ac00781690066040c01783b924be03841de412382461c9c409412382fe048a081c03324be003c09c810301e60d8c1b480cd029e049c05083c4820700cc095800f02d20d74037838504ba0654081812c829f00cc017812b001e05a41d783bc827319a4a6e83c481e7061c074cf2b00d3003479e400f806606b4079800f005e06ac92f80e1021604ac15e8069189636745e880e90cb619348c78dc3012609f4091c0951ea501a6019812b00d206ac92f800f035a03840cf8d8f1e5637b440940f38066053c019802f0272172c0d58069253640b2007c03328e200cc09c81ab24be0b2c01785cb00d2003c0918b7500b6163c07984d8824700cc007812b024609f40d5806906c605541ae812682ab00cc01781390b9606ac92f8069087204841e2858f0b26119c97641519e4210446de400f806604ac091827d087206ac034800f06c60d741918c950242049e6df819f02a1003e019812b024606f4007412380d2049c02a400f806604e416581ab24be01a4095827d02aa05ac86d8ded0372003c2a584fd0a2e13fc0ca8299274604840918044801f003c0c3c19f04063c7a09cc033035a10e403481ab0ba2162c1e280bd222e478c095818705a60b5c86981390522002c0d48f5b0029061e01981ad087201a40d585d10b160f14933802f0256049c13e8186835b00cc09581bc831f00cc0958384825304a4190418783520d8c0908187031d05560aa819f04063c720aacf29001a3cea034c0330872426c019802f025606c41c28439075a06b42e58069037606ac92f80e1044a262c03988db02aa0716a3b80b111f906f60d88384837700cc0d6802f077610e4167924c836300cc0958dec835b00cc0d591e30afe04ac0f08056835700cc0958ded006600442724197943629ec5bb8b7b0d0a244204ac095143a215a04ac44b01290606408822f10bd05ee42d844110a505c6531822f152d052e18d824282873b6c08280fb1db215fc76b412d9c9200347204129801a05c208fd3c927cd037e0618d04812b1104420401b806600bc00d8c0080e30f8c21f8e0c8087391c0828e548073052c6a6401b803600cc21c83408037006c019802f087210d40b7802b0766014c20c401b806600e41d8801b0872037c017843502f500e601983b1214e00e42e48b191f86025201cc01b005600e4019802f25ae0c3c1404039806648540948032805700cc1df85db078648d400d802f0056437401c8245025a352c1064039806600e486e802f00e215a45294039806643742ed802f0baa41d4229402b8066050c01983c3246a00ac2d9833503c60c8a015c33500560ac415f402b8786006c91a8591023d006e01990e9086a006c0178043078600fc01c802b24aa065c1914043806643a421a802f007a010c92a8181070a15a46004181806643a4021803d24aa00bc0c081979f8609120c0c04321d2065c00b8019086a10e40c08094834f3cec0828f4e812b00cc01785d30502093c21c910301290606019802f0b6a17240c041978066050e2e785b300f100ae020803f00720cd492a83850ad200aa06fc033061a4b5c06f85b5028609842e94193806600bc0b78ad883130d8c0664127804e01dc09080d306ca029a087cee7001a3bca066c027021d01b60328fa08023137c0958385005e17340958011024e01b40c480cd087205a2066c1a906c605a40668193031f0ebc0908111021d06260958188824f0044095812702d104ee0ca81dd01aa38ba093c02f076e0eec09585cd00220eb4093813b2606064c0c4c4df03cd05e61018b0d1a3d049e645803d024651c4053830d04fa0b8c0bc4011805e00441d683b70776173409584df0b660b4c0c792d7024e06245a582cd00e506262c8826d051e09bc321836d102602241b38110824f0da41b182b101ba043c147864310260442008c02f0b9a06a41b182d300220ee41d782b1051e0da40cb4011805e17342d984df025606a426584bd00220b4c16b81a7078a426c093859303fe07d40228188834f0d8c25e84cb00ee0eac158826d051e190c40986310221065e0c6815c83270774039418f866209ac112418d8222061e0cf83208303037c0bdc16f030105e6088820302e33bd46d984111ddd05ae50d844b250905860cf82031dc100de01b8d1c82bb029c1b2808881b7036c7af4115867604520acced7001a3b620aac6750435054e89483be82a3370c7a984111e8d03b66bd80ed1dfd052e0b99518828f382470084111b490516772800d1de1050e10489d0827f146c06c411ba766022208ac065219e443ca52411182223be205fc093011e02da050c0a1279102366be81051aed01ee2938548806f003468f40018002046c046802f006e01ec79c8195027d01ee08d8001011a00bc23c807d022a09744c881db243e413c108881f01620b8201bc07b017e146401b413fa43e085404640bf832a000408d8f39243e02340178271061204fc05f8e2a827f173472080bf809e149a03dc11b0002023413881db034e01ec5e6822b01c2023490f8f39032a0c2405f813f1b96358471580e50a4d04fe01785cd059238a205fc02f05a617346e985271c8101ee000811b011a069c05f827103b601f408a802f00f6182c50281a50d0a0a941698583037217340c7407b82360004046807d022a)))) (q (q (ReplayFast.packedGroup 6 0x132041c0db0112091403481cf1d920cd426583d7010501a606d806901de083a041c04f00f6020a026c04d11bd083e19a814127260c8a077c0db011209140778591063903be04480db13ce03ba034c08901b601a419182ed05d603be08180ce80d302240b9806901dd030e06180db0cea0224061817302ba083c795804f00f5083e061815d19ce030c04481731e55030e06d820f011209140618141066a09fc067420f811206ec061820f019e09dc13fc24f063909de1b4833481873b2419a80c30bb60da423f40c381b2030a11ece810106070411e8ebc84df09540a0426d8f9606320d1c0fb1b3505c607d8d0702e106060c081ac8107020c7404181936201940d14171811239440b98e4e82a305447944001800206020a5c00102e1031e000814a80630004018407d8002031a019c07d006509ae00088228213042401942698002117a043c0870065098600088b6826304c40194255879200ca126d4b10065092e0008342848f000489d803280a30004028419d806600040ce424580022922040c081006509060008530847f000418d423d8002245a11cc00113e908de1898032846700044c94231a4ae00ca115cabb0065089e0008468844b4f14019422380025142110cf6d0065087e000913c843700042114217a98600ca10ac0010e69084e0008d58841f3204019420d986a00ca103c0010f9d0816a158032840300043ec41ff80021f4a0fdcf87006507d6000823e83e700cc00086da82db00040b641f1a8de00ca0f7d35b006507ae98f803283bf4eac01941dd80024e220edc0010465075e943803283ab3f0c01941d18baa00ca0e7c5cf006507362e580328393172401941bd8b6a00ca0ddc5b3006506c600089c6835b00044e241ab8002270a0d1c0011555066e000824482cf00040b3416f800205ba0c7c00113a5063600088c6831300044e6417f8002275a0bec00111e105e6000824682e7173401941698ba600ca0aec403006505560e68b8a82572e042208b7281b700cc6a1817d01b6041469b40db81b604ac2bf415381a201ca095c0330002350c04485cd09be132c687812b003604341b483c9048a350423f8d150382237c2258441122104ae18480db8066350c0be80fb1a5d01360aa807302e600040aa80db02a604ac0268073138a057c22d816d1c0d013600089c5009a0f5414e893b049e0a5c84689ef01ee024c38d84410de904ae0aa815301b604ac000807307de116c09d815f223a381c37b816f0dd205a2095c073025605540a9807307de036c22d815f223a1bdc374815d02d3093c14b80f702d105760198001011217340b78e0a80eb209c03a40db800202240ae85df04ca036a0b4d48f012505760ae815508b601cc000816d02fd0576039800102aa05a415283ff02e6030c05989c7140644744dc86f7011e05e436893db02b9061e0008ed5138905a60aa807302e601cc0598155030e26e40b4418782a605e491e412b800204aa0bcc093018505ae00092ef118d05966ed81c11bc105560008033011207a4039813b02ca15340f288cd01a223540aa89b110c2207c38d8895048e22c41168ecd0b9a3b420b2c07302ca05a602788cc82cb000403980d102aa059402788db03e251520b2c04f10c10556019810b016a030c0be8d4282a7000414080888237024c08d414580020aea026c04d10f5044600d802702a60432078c0c50a4640f2077c6751e5503b60009454811301cc04481dd01da03bc1b18675028903be01980ef1bd602240ee80ed025e03c42018473071e044405b40f1800203bc0b68dea8113000401980ef1bd64c0c7d680dd1a4202ac0788eff0112100c0b78439286102260778deb080e11cc23c808902220d8c7cf814481df03bc8838fad1a41045e08b8a3d070a059413e8154822f28f408b8a2282cb05947a7945902a90596a3b89d482ab000406b932c825b0d7c096408580660f5403785cd010a00346f3414f86d2062207fc001032a03fc0d182471c4d050600d819a82770004095807282730004456412b809e231a067c0010501015e0e78032809b000498b402f9c560bd4012819f06ba38ba012ce2d001a38aa007c5a50b4e286a005c04d033e379c6ba8eed1dd2050410f846105bd000600583090066015c13f800b004a030c0178407000201cc0f288cf001e231406780e119e9015e019800b004a030c0178407000201cc02b8d1d009e003a012c033001600bc203802502ca10dc0959013213604e49078369035219d49264139842e0902095c033001600bc203816500e6173413f80e100ae363c073c2111449015e005830880ab082c1c240118ad20e12007cce7001700cc005827f005e038402a85cd0776003c09581690779002e019805701ce0044272800a81cf00cc0178055076e0972008c0330022478a02bc03300aa00bc02b83b702560e141058033005e065402a83bb24be349c71980d501ce444a02bc03300ae004409c813b09c9015e019805523c615fc02b413b8066015401794b10afe0eec070813b02f201ca09cc03324be004402a802f0b6a0eb417881030b224b5c5a54103a5c200ca02ac033027201540818011005e1734007812b029e09f40aa81a906c60c8c00f93c903190556019812b001e05a4019802f0206173409586e10709053e019802f0206171c9604139806600bc08185cd0022) (ReplayFast.packedGroup 6 0x6a42b18242803f00d4005401d8006005c12681bd003d005e00b803101660214001800b0462139401080dd006e066c00e8025005900de4ab8002805b000c11b808d061206a402390d7006d00960468003046e06548a3804b03b206a486b864300f60102010c003046201ac272401d803a000a00fc24f057d005e018808500164b640458003046e02347cf92d90462139400b801f016606f425f84cb005a06a401280ab21ae066c01080378c8601ea018c00b000608dc01b83d70006021411884e50062132c045c19b141900c6046800b010a00dc33a81a9004a031c0188020806f000c11b8036811326c403289f6810b002c46a8003046e233413688cf086e0e2404689b107aa03b417393f50e3501ae26584bd003b040c17c800280170074126800a80cf06c411981ff02ad011e01080248083000c12c8d751a3a33243918de6806300340e18eb08043070c757401d80060104010801d011a101c1db820b04610076046802106ba101c00e930306be034c1ad8128803b007400181bd049e09e200ec01d000606d417c401d800601041188021011a101c0de801d04a22d2c0c283ab04150086001808d080e06f4018801d004209441918b4b03520eb41784031800606f40da9269000601040da82f9011a101c0de930301ba007c05482530646145489890db0061010600184e5046100fe79b8f4308223702017c127016d000e07080028033023c12e4007818611b2001c007049a000c005c38503ce0222003c0410006011c00380ed021602340ec869704ba0c24673800b025e04cc93c86371991002e6ba81ed1a39001e0018041008e06e4003802f032a1e2496c85190d2e0974959800b00322bfc0d4401994a2023c959801300060dc41ae835b0aba05140338019233e366401f806b06be0494094406b8c8621640bd882f022a20e2005d2b30216002c2b48216801702240d4836906d605b48c98643001500be0018041008e06e40468a0d10ce15942b4802f0cc2097411c816d00d500be0dc8007037e00ba023c3850112058c023808501d251dc1c08b36810b236c5a381a514e9011e02480b102b6236a020c041011a011c001816f0116141c0f183bb0e4a06dc1918085005e001c0df82068117000c0b7814880830234023800302de093405e808b0c860eec39292790336283410380410109022e126808a817b02f428381b2817b0934001816f0c86022e1c288130111011e0018407011900de18480371a3a01061ae819f0111000e039808d02ba000c0b380468007000c01ac08d02ba0c22001c08d006a02240d48363008211cc05f808b03520d8c1b581db011a11cc044845b033e35d475783211dda05341258ccd0005022e0198145033e3b5a020c369241d00d606c8035011a042c019847d047e0d74020814502b101060468085009e01040458eb0808300340458eae806b010401a8088808302f404680730066237c238847d171e35fc2f08361032100d605e803311be02340ae803529824e4c6cc804102c20da41b58ce7197900d605e808d00e600cc46f84370c862b9c2398d25006a112c08d4035806a06c205ec033028902be11688da811b035405e808903a202bc2b48383011902be06a84e503a1025e1bb8a0080cf001c03384b3248d023604b81fb01b607540b480bd0b1606f4044835d015e06e418490a725ae001c0a2801b21d20d7c07181991712050c07e808d141a096c08288df03fa3bd206dc0d5070a036a074c1c5070a022204bc09701ab06ec0b44097812e074407480d50aba036a074c1d10ad2036e05e808881ab02f4044835d021e05a40de80d503f606e418490f7003630bc0a2908f11c9035659f92d51c61025e0fd80971e0e0db40cd8f0b06be221c46d80db1d3a03a41b28efb01aa13bc5df40e9812e3c1c0cd836d1e160d7c44388db06ca22ac06a80dba37e2cfa06ac5130b1205a204bc097143607ec0f48445149d025e784809701aa001c0fd819b1d6605a40de80db11be06940a540db82d206f404b81fb0a96066c75980db01d203bc07580a281df06c40fe8441054e065a075c1b10a96023c38240e9888a07a206dc43d03f6176c28b84fd02d203fc130858b089603f206ac22b2579025e04b90f702d206f40dc4097887a08ac0fd8315033605141ae888715ee236c04b8a9681874c4c4d89141058a480205ec0bd040615fc0148ef2817b00a40cf8ee6815f041407d8ee0815b02bc05681ae80eb05d407640198042006403a40a5814a03ec006813080870654009809501aa010a052cebb020a3afa038c1bb039d01a60d3802904063cfa029c43f089628f2026c0db011209140618069009a033c07481cf00a60ed4038824f04e901c604480db00d201340678245018603a403880528123097c1984071863a02442c8825f03bd014e0448245039e006c19a83bf04ee132c1b180a5004e05b402987252792051c0a88171040d014e0448245039e0cd426584c300360efc13b80cf00a607540cd816d004e09bc05e92e721b6045c077818b020e0654a728071071608f407c8165034603ac04a407180e6236c46a932f124205f448a815f00e103be9c88183002903a6044804d019e01a412280db02e60eec1d780e9049e0d8c0d78369019a31f40508126809b030c203804c8107097c13d404d80d2022412280db039e3b2419a808304aa)) (q (ReplayFast.packedGroup 6 0x6ec0e783bb003a0d8c1b48127029d00560028439003604dc05d80148037040400ac015049e008200ac009002206ec0e78439000a009c02d83bb24e208d2004c00900220422004c005004e00440178035001200dc00d82bf044a0d741b1857f06460dac1b48257049e049c0a2831527920a4c020810b289a127c04c801503b200e40298023004a0554095803b016237da01cce951d5a3d34674821d02ed009602982c10361006e004802f000a004400d801d0776009413e8065012a1c9c0238ae52299006e01a8384801300bc01380110036075c87483c100f209f400481e1273d00d66f680350022346c2ed894c806b01fc6f68013005e0014008801b04760032004c01b028200bc0138011077e4eec004402f805e03341b180d301ae0014008812d013e07c400e811d00f214b41dd82152606019c10082690e4e204c078402f81ae00140088369025a026c1b6811d00ce080413480c500563d12002c00502ba05b2002c02f087200040138004805f00040138f97005e00161df83c10afe0012017c15d02dd009e008858b0b2607bc1028027000205bc15f81e10039009e008858b040a009c0f78025006a00bc1ae800c805f00d401380110b160814012827d039e0eac1cb81ef003a0d8c9e4802e806b009c008858b040a009413e81cf07560ebc6f681e1044e048a012c01100f9002e1af800a80230044010824f006205041588001072e037420c803500620504010824f05620e5c06e81d5033600041ae805709960dac0598725009a0094409403580620504000835d00ae075401f80b303ce0132008c021044200c400d8011007200fc01a801d077e0784013807b090100d6010824f006a0c7201fc021049e00c400d8035078e04f41048d328073004486d80210062006c000804b089e139412e820b00e900460b38021049e0044016914c802301540088c0f00390046034805506be020c1cb83b520ae41cc1c2802100e20044127803100360974021855d0072064c01f8296810700c400d84da80d300c407a40558062006c1e08397021a008411080dd02ce2bd42f6809504fa0154034407f84ba04e203ec221048d01be01883bb0e4d003613e806f00ce014c7a1800d1e6501ee00d85ed04f901c603b802700620efc06682e5022101967a982031e85015e21a815d090d01160af82c7223900ae0158045006a00c402b402b80e6013c076851d008a046428b806500e2408c0ec8031005214a4257802b018a032403d804f036a3a240e581d31d4d01ee63f88a08057286428e81191f7e1474022811900ca145c01581d30a1d00ae2c8858f00e200c42ef8339005644c412e80f7013a01f400d8f7d1f8e280a015c2f5007626c40158b1c80e3145c01885df049e44c412e81d300e203dc03e801b0a1e20cc41a8339013a210c4d88fc680e3145c127908d2262074c05182a501ee143ca1d809c80cb147408c90230a2e074c0cd90ea80c3145c0e9826a808b14a438d802100e212bc28e851500c200fc8df804500fe1432030c0710fba147403285150ada008403081bd039e49642f0882b054207d403d8515048615aa03dc4070d2e081c43a4061809e177c03040718a46177c030806b809e236a032c5151759018e11080208047008c5954003810e000a02ec135000501660d0800280970c14001404798ae000a022c267000500fe1318002806f073400140358392000a018c173000500b61328002803f06f40104005876a006c00093bb09e60484053800506be05b40fb80090ac61392004c353020a00fa002c003000201e40e483b522520ba40d7824f00ad00060018001000a44a44f38249019d001600180050002429c0b9801f00360f0401b926a8003000c0028173003e006c0008009066900a60018259019d007e00f800100520174026401f8006039c002817300020c2419a84cb00c600c4741801f006a070475f401f800600140318f848013000c000800502e60da423f816c8003000c002800102e6006c031835f06ba0e141b080cf042600248b981df012213140ce83c7005a46f2000c003000a018c0b9835d06560c24052804706b60e14019836106be0dc40b38001003e0b4402288db1216237c40f890c808b06b41178a0e8003000c067803300c605cc02281530006013c0e080011d06098c5e040458006033c12c803300e6237c0688f1b17823c8c798826304ca3a0c0228c96808f339c0c0822f0d7e2d040328b60808b0d1c78d80c11e590016038800508fa05b2002c00502d9008e2208b32800b000c03881bb08e611e4023836302120014184802f04964c0c07b81f300660f54127825d0146086428b836b02ce066c4fd821f0202024c01180b9008a040c041818b03f2122415582a500b2012c504871b04223a9202cc8df00e650ec33c88fa8097218c044823d20b63f1c36a834d0e0e12ac4fb4005800a011c1b5816703ea15c409f400580e206ec023836308f211cc0f9810909320c2401780ad049e001410c80b9017e059a023c10906120072020cf13033e3c5a01ec0f7082a024a00fc1ad003e22d201bc03d033900d618488db19ce4d32018c4c306c20072016c20d193a0e54537819c802f005c0d54025863e09cc16a80588043033c001401f845202ba00ec003066a05cc079401786ee063a005c36103d5000e001808d001608c400b801d003e) (q (ReplayFast.packedGroup 5 0x79446681e92626004c46f88d51362006422094bf0092232a000c8db0002237c46a8005119a21bc002803303d223349898005006607a4466818d22821bdca3b800680030014004800d116223340c688db0062235400180011362003c00582c5061237e2007c0050195000e46b800f054a000c0b5400f800a2334437890e80170014466800b0aa645fc465400d853a0632005c02b11ae14742908a70801301cc010800b054a002400080028013002c15280090166223c393400b805200140048063001607a40068a57141e0fbc50f903f01ca458a006c00500c6002c0f4800d142605fc46f83ef045e025c022400d801600340f4800f07fe06c4022822f119d003e0028377002e27c44f7815f22c9003601081bd0021002e005804f01d9002e006800b009e233a006c063009e237a005c005001202cc00589ad001a061a005c009016a002c38d82d10435002e2d380090166002c8ab85e513764d94006c00100b1002e1ee87570eb61b44306806d119627f439c81aa80130054006800b00d6018c010801f049e012c00d8009001e0aac15f871b1156152c1528f450406205a00dc0050042093c00a800d00d6002c0f4801b211a44c403082a5031600740c3927b07de090401e81dc803b235451f88910311006e00281e9002a0034455801b119a0c64467401b800a003400a88ab03d2006c50583191435006e035871b00c600342a5801511560084025824f298e070474b401580c6291c002800d00c6293c50980d11f362802006c063001601ac02780050042093c46f88cd001a0a9414a908d038e1c6c29088d5136246da006c005119a008446a89b1001a00b4002800100b23b246c7401187aa073a005c00b044500360028f131d9234a2005c179009e001445888cd11aa01444d88ec31d923462004c24f00c244c417392d928f50016013800b00120f14008800525ae017a004c00d002200240dd81cf076e007403b836900120d8c00881bb039e0edc00a800d00160814002801b024e07ac981812280370024008800d0376073c1db836b003900560068011001200542ed843a802b003400580110012009c1e2825d25ae429c00d80150a7e15c200ac00901020054008855b0046135c26a811f029d008e02e81b280370044004843b001b0d7400480110376081401181cf0036004c040823b06be044c0668015000a0032011c011001206ec00581cf000a009c1e292d701ba01bc039401b802200240dd82050709002e0088015001206ec0e7800b0776006c00e80a10259006e005801506c60da405080cc8017005400880090376073c1dd8205000a006c1ae812d0016003200dc0090022) (ReplayFast.packedGroup 2 0xa0794065807303ca000446a8003051609b2001c00503ca001c018813b03d2057c005800302de09c406f400183ca0002003c00903ca001c467826d000a079446688d5068e0a2a005c1e501d9001e0f280ed03ca00241368003800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33636 : (runProg 6 (evenMask 217) (s33636,get4 s33636 0) p33636).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h52 h64 h68 h76 h84 h90 h93 h100 h102 h103 h107 h114 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u39 := (R u103 Z1977 103)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s33636 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4795 u26 26) u76 76) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1118,(R (R (R Z5372 u26 26) u90 90) u102 102),Z1118,Z1118⟩,⟨Z2267,(R Z6254 u28 28),Z2267,Z2267⟩,⟨Z3321,Z7474,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4945 u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5478 u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2503 u128 128),Z6889,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3560,Z7607,Z3560,Z3560⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z5144 u84 84) u102 102),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1729,(R Z5686 u100 100),Z1729,Z1729⟩,⟨Z2755,(R Z7072 u28 28),Z2755,Z2755⟩,⟨Z3775,(R Z7760 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u65 Z849 65),(R Z5266 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2055 u39 39),(R (R Z5806 u107 107) u114 114),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u121 Z2949 121),(R (R Z7255 u28 28) u52 52),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4299 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4846 u76 76) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1149 7),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2336,Z6418,Z2336,Z2336⟩,⟨Z3373,(R Z7512 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z418 65),(R Z5022 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5594 u100 100),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u121 Z2551 121),Z6913,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3644,Z7659,Z3644,Z3644⟩⟩,⟨⟨Z679,(R Z5174 u84 84),Z679,Z679⟩,⟨(R (R Z1791 u3 3) u39 39),(R Z5712 u102 102),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨Z2827,(R Z7132 u28 28),Z2827,Z2827⟩,⟨Z3822,Z7803,Z3822,Z3822⟩⟩,⟨⟨Z919,(R Z5300 u114 114),Z919,Z919⟩,⟨Z2151,(R Z5839 u114 114),Z2151,Z2151⟩,⟨(R u57 Z3021 57),Z7289,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4523 u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4869 u76 76) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z5404 u26 26) u90 90) u114 114),(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨Z2404,(R Z6538 u28 28),Z2404,Z2404⟩,⟨Z3425,(R Z7544 u52 52),Z3425,Z3425⟩⟩,⟨⟨(R Z488 u76 76),(R Z5071 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u30 Z1609 30),Z5616,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2644,(R Z6980 u52 52),Z2644,Z2644⟩,⟨Z3675,Z7709,Z3675,Z3675⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5201 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1895 u39 39),(R (R Z5740 u102 102) u114 114),(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨(R u103 Z2859 103),Z7164,(R u103 Z2859 103),(R u103 Z2859 103)⟩,⟨Z3858,(R Z7828 u52 52),Z3858,Z3858⟩⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5340 u26 26) u90 90) u100 100),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2185,Z5871,Z2185,Z2185⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7381 u52 52),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,Z4659⟩⟩,⟨⟨⟨Z247,(R (R (R Z4905 u26 26) u84 84) u90 90),Z247,Z247⟩,⟨Z1370,(R Z5437 u114 114),Z1370,Z1370⟩,⟨Z2463,Z6634,Z2463,Z2463⟩,⟨Z3489,Z7574,Z3489,Z3489⟩⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R Z5093 u84 84) u107 107),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107)⟩,⟨(R u1 Z1675 1),(R (R Z5661 u100 100) u102 102),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2713 u100 100) u114 114),Z7024,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨Z3724,(R Z7741 u28 28),Z3724,Z3724⟩⟩,⟨⟨Z779,Z5239,Z779,Z779⟩,⟨(R u103 (R u71 Z2013 71) 103),(R Z5776 u114 114),(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨Z2914,(R Z7205 u28 28),Z2914,Z2914⟩,(R (R Z4059 u26 26) u90 90)⟩,⟨⟨(R u30 Z1081 30),(R (R (R Z5356 u26 26) u90 90) u100 100),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2248,(R Z6130 u28 28),Z2248,Z2248⟩,⟨Z3231,Z7439,Z3231,Z3231⟩,(R (R (R Z4768 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4829 u76 76) u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1126 u94 94),(R (R (R Z5376 u26 26) u90 90) u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6350,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3327,Z7480,Z3327,Z3327⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R Z4949 u26 26) u90 90),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5486,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2507,Z6893,Z2507,Z2507⟩,⟨Z3609,Z7614,Z3609,Z3609⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5149 u84 84),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R Z5696 u100 100) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨Z2764,Z7084,Z2764,Z2764⟩,⟨Z3782,(R (R Z7764 u28 28) u52 52),Z3782,Z3782⟩⟩,⟨⟨Z859,Z5273,Z859,Z859⟩,⟨(R u57 Z2086 57),(R Z5812 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2955 121),Z7266,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4323 u100 100)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4850 u76 76) u102 102) u107 107),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1193,(R (R Z5392 u26 26) u90 90),Z1193,Z1193⟩,⟨(R Z2345 u125 125),(R Z6442 u52 52),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3380,(R Z7520 u52 52),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z427 65),Z5039,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1571,(R Z5601 u102 102),Z1571,Z1571⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6949 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3651,Z7674,Z3651,Z3651⟩⟩,⟨⟨Z685,(R Z5183 u84 84),Z685,Z685⟩,⟨(R u4 Z1822 4),(R Z5716 u102 102),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2836,(R Z7143 u52 52),Z2836,Z2836⟩,⟨Z3826,Z7809,Z3826,Z3826⟩⟩,⟨⟨(R Z940 u3 3),(R (R (R Z5315 u26 26) u90 90) u100 100),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5844,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3031 57),(R Z7322 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4543 u102 102)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4874 u76 76) u107 107),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1235,(R (R Z5408 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2411,(R Z6554 u28 28),Z2411,Z2411⟩,⟨Z3439,(R Z7550 u52 52),Z3439,Z3439⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1637,Z5633,Z1637,Z1637⟩,⟨Z2648,(R Z6993 u28 28),Z2648,Z2648⟩,⟨Z3691,Z7719,Z3691,Z3691⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5205 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1922 u69 69) u102 102),(R Z5747 u102 102),(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,⟨(R u103 Z2868 103),Z7184,(R u103 Z2868 103),(R u103 Z2868 103)⟩,⟨Z3862,Z7837,Z3862,Z3862⟩⟩,⟨⟨(R Z1044 u29 29),(R (R Z5344 u26 26) u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2194,Z6058,Z2194,Z2194⟩,⟨Z3106,Z7400,Z3106,Z3106⟩,(R Z4683 u114 114)⟩⟩,⟨⟨⟨Z270,(R Z4919 u84 84),Z270,Z270⟩,⟨Z1376,(R Z5447 u100 100),Z1376,Z1376⟩,⟨(R (R Z2478 u46 46) u64 64),Z6654,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3503,(R Z7586 u52 52),Z3503,Z3503⟩⟩,⟨⟨(R u4 Z551 4),(R Z5101 u84 84),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u65 Z1695 65),(R Z5669 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u114 114),(R Z7034 u52 52),(R (R (R Z2718 u84 84) u100 100) u114 114),(R (R (R Z2718 u84 84) u100 100) u114 114)⟩,⟨Z3735,(R Z7745 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R (R Z5249 u100 100) u107 107),(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨(R u103 (R u71 Z2021 71) 103),(R (R Z5790 u107 107) u114 114),(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨Z2923,Z7216,Z2923,Z2923⟩,(R (R Z4191 u26 26) u90 90)⟩,⟨⟨Z1088,(R (R (R Z5360 u26 26) u90 90) u100 100),Z1088,Z1088⟩,⟨Z2252,Z6150,Z2252,Z2252⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7446 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,(R (R Z4775 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4837 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1135 7),(R (R Z5380 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2310,Z6374,Z2310,Z2310⟩,⟨Z3341,(R Z7488 u52 52),Z3341,Z3341⟩⟩,⟨⟨Z387,(R Z4982 u107 107),Z387,Z387⟩,⟨(R u93 Z1487 93),Z5502,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u57 Z2516 57),Z6897,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3618,(R Z7625 u52 52),Z3618,Z3618⟩⟩,⟨⟨Z657,(R (R Z5158 u84 84) u107 107),Z657,Z657⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5701 u100 100),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R Z2770 u125 125),Z7103,(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3789,Z7772,Z3789,Z3789⟩⟩,⟨⟨(R Z885 u26 26),(R Z5281 u107 107),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u57 Z2102 57),Z5818,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2962 121),Z7274,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4359⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4856 u76 76) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1201,(R (R Z5396 u26 26) u90 90),Z1201,Z1201⟩,⟨(R u126 Z2380 126),Z6474,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3386,(R Z7527 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z436,(R (R (R Z5057 u26 26) u84 84) u90 90),Z436,Z436⟩,⟨Z1578,(R Z5606 u102 102),Z1578,Z1578⟩,⟨Z2625,(R Z6961 u28 28),Z2625,Z2625⟩,⟨Z3661,(R Z7690 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z693,(R Z5191 u84 84),Z693,Z693⟩,⟨(R u4 Z1831 4),(R (R Z5722 u102 102) u107 107),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2849 u39 39),Z7148,(R Z2849 u39 39),(R Z2849 u39 39)⟩,⟨Z3830,Z7814,Z3830,Z3830⟩⟩,⟨⟨Z958,(R (R Z5319 u26 26) u90 90),Z958,Z958⟩,⟨Z2167,Z5850,Z2167,Z2167⟩,⟨(R u121 Z3045 121),(R Z7354 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R Z4599 u107 107) u114 114)⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),(R (R Z4883 u76 76) u114 114),(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨(R u121 Z1276 121),(R (R Z5413 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u103 Z2429 103),(R Z6594 u52 52),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3446,(R Z7559 u52 52),Z3446,Z3446⟩⟩,⟨⟨Z509,(R (R (R Z5080 u26 26) u84 84) u90 90),Z509,Z509⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5639 u114 114),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2659,(R (R Z6999 u28 28) u52 52),Z2659,Z2659⟩,⟨Z3708,(R Z7725 u52 52),Z3708,Z3708⟩⟩,⟨⟨(R u7 Z725 7),(R Z5211 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1937,(R Z5751 u102 102),Z1937,Z1937⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7191,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨Z3875,(R Z7844 u52 52),Z3875,Z3875⟩⟩,⟨⟨Z1056,(R (R Z5348 u26 26) u90 90),Z1056,Z1056⟩,⟨Z2210,Z6078,Z2210,Z2210⟩,⟨(R Z3119 u128 128),Z7408,(R Z3119 u128 128),(R Z3119 u128 128)⟩,(R (R (R Z4735 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R Z4931 u114 114),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1386,(R Z5453 u100 100),Z1386,Z1386⟩,⟨Z2485,Z6686,Z2485,Z2485⟩,⟨Z3519,(R Z7591 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u4 Z561 4),(R Z5123 u84 84),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u65 Z1704 65),(R (R Z5673 u100 100) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2738,Z7041,Z2738,Z2738⟩,⟨Z3756,(R Z7749 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z811,(R Z5255 u100 100),Z811,Z811⟩,⟨Z2030,(R Z5794 u107 107),Z2030,Z2030⟩,⟨(R Z2929 u128 128),Z7244,(R Z2929 u128 128),(R Z2929 u128 128)⟩,(R (R Z4263 u26 26) u90 90)⟩,⟨⟨Z1103,(R (R (R (R Z5364 u26 26) u90 90) u102 102) u107 107),Z1103,Z1103⟩,⟨Z2256,Z6182,Z2256,Z2256⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7451 u28 28) u52 52),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩,(R (R (R (R Z4787 u26 26) u76 76) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4842 u76 76) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1143 7),(R (R (R (R Z5384 u26 26) u90 90) u107 107) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6398,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3355,Z7498,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z396 1),Z4990,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5587 u100 100) u102 102),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u121 Z2544 121),Z6902,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3633,Z7639,Z3633,Z3633⟩⟩,⟨⟨(R u30 Z664 30),(R (R Z5163 u84 84) u107 107),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1779,(R Z5705 u100 100),Z1779,Z1779⟩,⟨(R u126 Z2813 126),(R Z7126 u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3806,Z7798,Z3806,Z3806⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z5291,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u121 Z2126 121),Z5831,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7280,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4443⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4863 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1207,(R (R Z5400 u26 26) u90 90),Z1207,Z1207⟩,⟨(R u126 Z2393 126),Z6506,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3415,Z7534,Z3415,Z3415⟩⟩,⟨⟨Z462,(R Z5066 u84 84),Z462,Z462⟩,⟨(R u93 Z1592 93),Z5612,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2637 u52 52),Z6976,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3670,Z7701,Z3670,Z3670⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z5197 u26 26) u90 90) u102 102),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1871,(R Z5734 u102 102),Z1871,Z1871⟩,⟨Z2853,Z7154,Z2853,Z2853⟩,⟨Z3835,Z7823,Z3835,Z3835⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z5323 u26 26) u90 90),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z2175,(R Z5860 u114 114),Z2175,Z2175⟩,⟨(R u121 Z3057 121),(R (R Z7360 u28 28) u52 52),(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4623⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4894 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1341,(R (R Z5417 u26 26) u90 90),Z1341,Z1341⟩,⟨(R (R Z2450 u79 79) u107 107),Z6610,(R (R Z2450 u79 79) u107 107),(R (R Z2450 u79 79) u107 107)⟩,⟨Z3469,(R Z7564 u52 52),Z3469,Z3469⟩⟩,⟨⟨(R Z519 u3 3),(R (R (R Z5084 u26 26) u84 84) u90 90),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1659,(R (R Z5655 u100 100) u102 102),Z1659,Z1659⟩,⟨Z2663,Z7018,Z2663,Z2663⟩,⟨Z3716,(R Z7734 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z771,(R Z5235 u100 100),Z771,Z771⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5759 u107 107),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2907,(R Z7200 u52 52),Z2907,Z2907⟩,⟨Z3883,(R Z7849 u52 52),Z3883,Z3883⟩⟩,⟨⟨Z1076,(R (R (R (R Z5352 u26 26) u90 90) u100 100) u102 102),Z1076,Z1076⟩,⟨Z2244,Z6098,Z2244,Z2244⟩,⟨(R u126 Z3205 126),(R Z7413 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4750 u76 76)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R (R Z4941 u26 26) u90 90) u102 102),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1391,(R Z5473 u107 107),Z1391,Z1391⟩,⟨Z2493,Z6885,Z2493,Z2493⟩,⟨Z3545,(R (R Z7595 u28 28) u52 52),Z3545,Z3545⟩⟩,⟨⟨Z603,(R (R Z5138 u84 84) u102 102),Z603,Z603⟩,⟨Z1720,(R (R Z5679 u100 100) u107 107),Z1720,Z1720⟩,⟨(R (R Z2744 u54 54) u61 61),Z7048,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3760,(R Z7754 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R u65 Z840 65),(R Z5261 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2047,(R Z5800 u107 107),Z2047,Z2047⟩,⟨(R u57 Z2945 57),(R Z7251 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4279 u26 26) u90 90) u107 107)⟩,⟨⟨Z1109,(R (R (R Z5368 u26 26) u90 90) u102 102),Z1109,Z1109⟩,⟨Z2260,Z6206,Z2260,Z2260⟩,⟨(R Z3263 u125 125),Z7464,(R Z3263 u125 125),(R Z3263 u125 125)⟩,(R (R (R Z4791 u26 26) u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4796 u26 26) u76 76) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1121,(R (R (R Z5373 u26 26) u90 90) u107 107),Z1121,Z1121⟩,⟨Z2280,Z6294,Z2280,Z2280⟩,⟨Z3322,Z7475,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4946 u26 26) u90 90) u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5479 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2504 u128 128),Z6890,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3572,Z7608,Z3572,Z3572⟩⟩,⟨⟨Z632,(R (R Z5145 u84 84) u102 102),Z632,Z632⟩,⟨Z1732,(R Z5689 u100 100),Z1732,Z1732⟩,⟨Z2757,Z7077,Z2757,Z2757⟩,⟨Z3776,(R (R Z7761 u28 28) u52 52),Z3776,Z3776⟩⟩,⟨⟨(R u65 Z851 65),(R Z5267 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 Z2064 103),(R Z5808 u107 107),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u121 Z2951 121),(R Z7256 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4303 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4847 u76 76) u100 100),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1182,(R (R (R Z5389 u26 26) u90 90) u107 107),Z1182,Z1182⟩,⟨Z2339,Z6426,Z2339,Z2339⟩,⟨Z3375,Z7514,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5023 u107 107) u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u30 (R (R Z1521 u26 26) u29 29) 30),(R Z5596 u100 100),(R u30 (R (R Z1521 u26 26) u29 29) 30),(R u30 (R (R Z1521 u26 26) u29 29) 30)⟩,⟨(R Z2556 u114 114),Z6926,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3645,Z7661,Z3645,Z3645⟩⟩,⟨⟨Z680,(R Z5176 u84 84),Z680,Z680⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),(R Z5713 u102 102),(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩,⟨Z2830,(R Z7133 u28 28),Z2830,Z2830⟩,⟨Z3823,Z7804,Z3823,Z3823⟩⟩,⟨⟨Z921,(R Z5301 u114 114),Z921,Z921⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5840 u114 114),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3022 57),Z7301,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4527 u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4870 u76 76) u107 107) u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1232 u72 72) u87 87),(R (R (R Z5405 u26 26) u90 90) u114 114),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2405,(R Z6542 u28 28),Z2405,Z2405⟩,⟨Z3427,Z7547,Z3427,Z3427⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5072 u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1614,(R (R Z5619 u107 107) u114 114),Z1614,Z1614⟩,⟨Z2645,Z6981,Z2645,Z2645⟩,⟨Z3677,(R Z7710 u52 52),Z3677,Z3677⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5202 u26 26) u90 90) u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1897 u39 39),(R (R Z5741 u102 102) u114 114),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨Z2862,(R Z7165 u52 52),Z2862,Z2862⟩,⟨Z3859,(R Z7830 u52 52),Z3859,Z3859⟩⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5341 u26 26) u90 90) u102 102),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2186,Z6030,Z2186,Z2186⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7390 u52 52),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4663⟩⟩,⟨⟨⟨Z267,(R Z4908 u84 84),Z267,Z267⟩,⟨Z1372,Z5442,Z1372,Z1372⟩,⟨Z2472,Z6638,Z2472,Z2472⟩,⟨Z3498,(R Z7578 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R Z5095 u84 84),(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨(R u65 Z1689 65),(R (R Z5662 u100 100) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2714 u84 84) u114 114),Z7026,(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩,⟨Z3725,(R Z7742 u28 28),Z3725,Z3725⟩⟩,⟨⟨Z780,Z5240,Z780,Z780⟩,⟨(R u103 (R u71 Z2016 71) 103),(R Z5777 u114 114),(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨Z2916,Z7211,Z2916,Z2916⟩,Z4083⟩,⟨⟨Z1082,(R (R (R (R Z5357 u26 26) u90 90) u100 100) u114 114),Z1082,Z1082⟩,⟨Z2249,Z6134,Z2249,Z2249⟩,⟨(R (R Z3232 u61 61) u64 64),Z7440,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4771 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4832 u76 76) u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1127 u94 94),(R (R Z5377 u26 26) u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6358,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3328,(R Z7481 u52 52),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4950 u26 26) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5491,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2509 57),Z6894,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3610,Z7620,Z3610,Z3610⟩⟩,⟨⟨Z652,(R (R Z5151 u84 84) u114 114),Z652,Z652⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5697 u100 100) u114 114),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2766 u125 125),(R Z7093 u52 52),(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3784,(R Z7765 u28 28),Z3784,Z3784⟩⟩,⟨⟨Z864,Z5274,Z864,Z864⟩,⟨(R u57 Z2089 57),(R Z5815 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2956 121),Z7267,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4327 u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4852 u76 76) u102 102),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1195,(R (R Z5393 u26 26) u90 90),Z1195,Z1195⟩,⟨(R Z2346 u125 125),Z6446,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3382,(R Z7523 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z428 65),Z5041,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1572,(R (R Z5602 u102 102) u114 114),Z1572,Z1572⟩,⟨(R (R Z2585 u54 54) u58 58),Z6951,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3653,Z7684,Z3653,Z3653⟩⟩,⟨⟨Z687,(R Z5184 u84 84),Z687,Z687⟩,⟨Z1823,(R (R Z5718 u102 102) u107 107),Z1823,Z1823⟩,⟨Z2838,Z7145,Z2838,Z2838⟩,⟨Z3827,(R Z7810 u52 52),Z3827,Z3827⟩⟩,⟨⟨(R Z941 u3 3),(R (R (R Z5316 u26 26) u90 90) u102 102),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z2163,Z5845,Z2163,Z2163⟩,⟨(R u57 Z3032 57),Z7337,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4551 u102 102)⟩⟩,⟨⟨⟨(R u4 Z159 4),(R (R Z4875 u76 76) u107 107),(R u4 Z159 4),(R u4 Z159 4)⟩,⟨(R u57 Z1250 57),(R (R Z5409 u26 26) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2413,(R Z6558 u28 28),Z2413,Z2413⟩,⟨Z3441,Z7553,Z3441,Z3441⟩⟩,⟨⟨Z493,(R (R (R (R Z5077 u26 26) u84 84) u90 90) u102 102),Z493,Z493⟩,⟨Z1638,Z5635,Z1638,Z1638⟩,⟨Z2649,(R Z6994 u28 28),Z2649,Z2649⟩,⟨Z3694,Z7720,Z3694,Z3694⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5206 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1925,(R Z5748 u102 102),Z1925,Z1925⟩,⟨(R Z2873 u87 87),Z7185,(R Z2873 u87 87),(R Z2873 u87 87)⟩,⟨Z3863,(R Z7838 u52 52),Z3863,Z3863⟩⟩,⟨⟨Z1046,(R (R Z5345 u26 26) u90 90),Z1046,Z1046⟩,⟨Z2196,(R Z6062 u28 28),Z2196,Z2196⟩,⟨Z3107,(R Z7401 u28 28),Z3107,Z3107⟩,Z4711⟩⟩,⟨⟨⟨Z290,(R (R Z4921 u26 26) u90 90),Z290,Z290⟩,⟨Z1378,(R Z5449 u100 100),Z1378,Z1378⟩,⟨(R Z2479 u64 64),Z6674,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3505,(R Z7588 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z553,(R (R Z5118 u84 84) u107 107),Z553,Z553⟩,⟨(R u65 Z1700 65),(R Z5670 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2719,Z7035,Z2719,Z2719⟩,⟨Z3737,(R (R Z7746 u28 28) u52 52),Z3737,Z3737⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R Z5250 u100 100),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R u103 (R u71 Z2022 71) 103),(R Z5791 u107 107),(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨(R Z2925 u128 128),(R Z7217 u28 28),(R Z2925 u128 128),(R Z2925 u128 128)⟩,Z4215⟩,⟨⟨(R u30 Z1090 30),(R (R (R Z5361 u26 26) u90 90) u100 100),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2253,Z6158,Z2253,Z2253⟩,⟨Z3255,(R Z7448 u28 28),Z3255,Z3255⟩,(R Z4781 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4838 u76 76) u100 100) u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1137 7),(R (R Z5381 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6382,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3351,(R Z7491 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z389 1),(R Z4985 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u93 Z1490 93),Z5504,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u57 Z2518 57),Z6898,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3619,Z7629,Z3619,Z3619⟩⟩,⟨⟨(R u30 Z658 30),(R (R Z5160 u84 84) u107 107),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),(R Z5702 u100 100),(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,⟨(R Z2771 u125 125),Z7114,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3801,(R Z7774 u52 52),Z3801,Z3801⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5282 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 Z2115 121),Z5821,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2963 121),(R Z7276 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4427 u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4859 u76 76) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1203,(R (R (R Z5397 u26 26) u90 90) u114 114),Z1203,Z1203⟩,⟨(R u126 Z2384 126),(R Z6486 u52 52),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3388,(R (R Z7529 u28 28) u52 52),Z3388,Z3388⟩⟩,⟨⟨Z440,(R (R Z5062 u84 84) u102 102),Z440,Z440⟩,⟨(R u93 Z1580 93),(R Z5607 u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2632,Z6968,Z2632,Z2632⟩,⟨Z3663,(R Z7693 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z696,(R (R Z5193 u26 26) u90 90),Z696,Z696⟩,⟨(R u4 Z1833 4),(R (R Z5724 u102 102) u107 107),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2850 u39 39),Z7149,(R Z2850 u39 39),(R Z2850 u39 39)⟩,⟨Z3831,(R Z7815 u52 52),Z3831,Z3831⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R Z5320 u26 26) u90 90),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z2169,Z5852,Z2169,Z2169⟩,⟨(R u121 Z3046 121),(R Z7355 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4607 u107 107)⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),(R Z4884 u76 76),(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨(R u121 Z1277 121),(R (R Z5414 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2430,Z6598,Z2430,Z2430⟩,⟨Z3447,Z7560,Z3447,Z3447⟩⟩,⟨⟨(R Z514 u3 3),(R (R (R Z5081 u26 26) u84 84) u90 90),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5640 u114 114),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2660,Z7003,Z2660,Z2660⟩,⟨Z3710,Z7727,Z3710,Z3710⟩⟩,⟨⟨Z758,Z5212,Z758,Z758⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5754 u107 107),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7192 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨Z3880,(R Z7846 u52 52),Z3880,Z3880⟩⟩,⟨⟨(R u93 Z1058 93),(R (R Z5349 u26 26) u90 90),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2212,Z6082,Z2212,Z2212⟩,⟨(R Z3120 u128 128),(R Z7409 u52 52),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R (R Z4742 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4937 u26 26) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1388,(R Z5457 u102 102),Z1388,Z1388⟩,⟨Z2487,(R Z6694 u52 52),Z2487,Z2487⟩,⟨Z3521,(R Z7592 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u4 Z564 4),(R Z5126 u84 84),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1706,(R (R (R Z5674 u100 100) u107 107) u114 114),Z1706,Z1706⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7043 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3757,(R Z7750 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R u1 Z814 1),(R Z5257 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2041,(R (R Z5796 u107 107) u114 114),Z2041,Z2041⟩,⟨(R Z2930 u128 128),(R Z7248 u28 28),(R Z2930 u128 128),(R Z2930 u128 128)⟩,(R (R (R Z4267 u26 26) u90 90) u100 100)⟩,⟨⟨Z1105,(R (R (R Z5365 u26 26) u90 90) u102 102),Z1105,Z1105⟩,⟨Z2257,Z6190,Z2257,Z2257⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7452 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩,(R (R (R (R Z4788 u26 26) u76 76) u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4843 u76 76) u100 100) u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1145 7),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2325,Z6402,Z2325,Z2325⟩,⟨Z3357,(R Z7499 u52 52),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z398 1),(R Z5008 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5588 u100 100),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u121 Z2547 121),Z6909,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3635,(R Z7641 u52 52),Z3635,Z3635⟩⟩,⟨⟨(R u30 Z666 30),(R Z5167 u84 84),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R (R Z1787 u3 3) u39 39),(R Z5706 u100 100),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R (R Z2821 u102 102) u114 114),(R Z7128 u28 28),(R (R Z2821 u102 102) u114 114),(R (R Z2821 u102 102) u114 114)⟩,⟨Z3808,Z7799,Z3808,Z3808⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z5292 u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u121 Z2128 121),Z5832,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3018,Z7283,Z3018,Z3018⟩,Z4455⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4864 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1208,(R (R Z5401 u26 26) u90 90),Z1208,Z1208⟩,⟨(R Z2396 u102 102),Z6514,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3417,Z7536,Z3417,Z3417⟩⟩,⟨⟨Z473,(R (R Z5067 u84 84) u114 114),Z473,Z473⟩,⟨(R (R Z1604 u79 79) u87 87),Z5613,(R (R Z1604 u79 79) u87 87),(R (R Z1604 u79 79) u87 87)⟩,⟨Z2640,Z6977,Z2640,Z2640⟩,⟨Z3671,Z7705,Z3671,Z3671⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5198 u26 26) u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1879,(R Z5735 u102 102),Z1879,Z1879⟩,⟨(R u103 Z2854 103),Z7158,(R u103 Z2854 103),(R u103 Z2854 103)⟩,⟨Z3837,Z7824,Z3837,Z3837⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5324 u26 26) u90 90),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z2177,(R Z5861 u114 114),Z2177,Z2177⟩,⟨(R u121 Z3059 121),Z7367,(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4635⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4897 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1358,(R Z5431 u100 100),Z1358,Z1358⟩,⟨Z2454,Z6614,Z2454,Z2454⟩,⟨Z3470,Z7565,Z3470,Z3470⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z5085 u26 26) u84 84) u90 90),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R u1 Z1663 1),(R (R Z5656 u100 100) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2664,Z7019,Z2664,Z2664⟩,⟨Z3718,(R Z7737 u28 28),Z3718,Z3718⟩⟩,⟨⟨Z774,(R Z5236 u102 102),Z774,Z774⟩,⟨(R u103 (R u71 Z2007 71) 103),Z5766,(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨Z2908,Z7201,Z2908,Z2908⟩,⟨Z3884,(R Z7852 u52 52),Z3884,Z3884⟩⟩,⟨⟨Z1077,(R (R (R Z5353 u26 26) u90 90) u100 100),Z1077,Z1077⟩,⟨Z2245,Z6114,Z2245,Z2245⟩,⟨(R u126 Z3207 126),Z7418,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R u7 (R Z317 u3 3) 7) u39 39),(R (R Z4942 u26 26) u90 90),(R (R u7 (R Z317 u3 3) 7) u39 39),(R (R u7 (R Z317 u3 3) 7) u39 39)⟩,⟨Z1392,(R Z5474 u107 107),Z1392,Z1392⟩,⟨Z2495,Z6886,Z2495,Z2495⟩,⟨Z3546,(R Z7596 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R Z620 u29 29),(R (R (R Z5139 u84 84) u102 102) u107 107),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1723,(R Z5680 u100 100),Z1723,Z1723⟩,⟨(R Z2745 u61 61),Z7049,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3761,(R Z7755 u28 28),Z3761,Z3761⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5262 u102 102) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2052 u39 39),(R Z5801 u107 107),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u57 Z2946 57),(R Z7252 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4283 u26 26) u90 90)⟩,⟨⟨Z1112,(R (R (R Z5369 u26 26) u90 90) u102 102),Z1112,Z1112⟩,⟨Z2261,Z6214,Z2261,Z2261⟩,⟨Z3317,(R Z7466 u52 52),Z3317,Z3317⟩,(R (R (R Z4792 u26 26) u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4797 u26 26) u76 76) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1123 u94 94),(R (R Z5374 u26 26) u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z6310 u28 28),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3323,Z7476,Z3323,Z3323⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R Z4947 u26 26) u90 90),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5482 u114 114),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2505 u128 128),(R Z6891 u28 28),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3575,Z7609,Z3575,Z3575⟩⟩,⟨⟨(R u93 Z635 93),(R (R Z5146 u84 84) u102 102),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1734,(R Z5691 u100 100),Z1734,Z1734⟩,⟨Z2758,Z7078,Z2758,Z2758⟩,⟨Z3778,(R Z7762 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R u65 Z853 65),(R Z5268 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),(R Z5810 u107 107),(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨(R u121 Z2952 121),Z7261,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4307 u26 26) u90 90)⟩⟩,⟨⟨⟨Z35,(R (R Z4848 u76 76) u100 100),Z35,Z35⟩,⟨Z1187,(R (R Z5390 u26 26) u90 90),Z1187,Z1187⟩,⟨(R Z2342 u125 125),Z6430,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3376,Z7515,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z422 65),(R Z5030 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1553,(R Z5598 u102 102),Z1553,Z1553⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6934,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3647,(R Z7665 u52 52),Z3647,Z3647⟩⟩,⟨⟨Z682,(R (R Z5179 u84 84) u114 114),Z682,Z682⟩,⟨Z1819,(R Z5714 u102 102),Z1819,Z1819⟩,⟨Z2832,(R Z7134 u28 28),Z2832,Z2832⟩,⟨Z3824,(R Z7806 u52 52),Z3824,Z3824⟩⟩,⟨⟨Z926,Z5311,Z926,Z926⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5841 u114 114),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3029 57),Z7302,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4531 u102 102) u114 114)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4872 u76 76) u107 107),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u87 87),(R (R (R Z5406 u26 26) u90 90) u114 114),(R (R (R Z1233 u72 72) u84 84) u87 87),(R (R (R Z1233 u72 72) u84 84) u87 87)⟩,⟨Z2407,(R Z6546 u28 28),Z2407,Z2407⟩,⟨Z3428,Z7548,Z3428,Z3428⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z5073 u26 26) u84 84) u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u30 Z1620 30),(R Z5621 u107 107),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2646,Z6989,Z2646,Z2646⟩,⟨Z3689,Z7714,Z3689,Z3689⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5203 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u103 Z1911 103),(R (R Z5742 u102 102) u114 114),(R u103 Z1911 103),(R u103 Z1911 103)⟩,⟨(R u103 Z2863 103),Z7169,(R u103 Z2863 103),(R u103 Z2863 103)⟩,⟨Z3860,(R Z7832 u52 52),Z3860,Z3860⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R Z5342 u26 26) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2187,Z6042,Z2187,Z2187⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7393 u52 52),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,Z4667⟩⟩,⟨⟨⟨Z268,(R (R Z4909 u84 84) u100 100),Z268,Z268⟩,⟨Z1373,(R (R Z5443 u100 100) u102 102),Z1373,Z1373⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6646 u52 52),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3500,Z7581,Z3500,Z3500⟩⟩,⟨⟨Z547,(R Z5097 u84 84),Z547,Z547⟩,⟨(R u65 Z1692 65),(R (R Z5663 u100 100) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u114 114),Z7027,(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R (R Z2715 u84 84) u100 100) u114 114)⟩,⟨Z3729,(R Z7743 u28 28),Z3729,Z3729⟩⟩,⟨⟨Z800,Z5246,Z800,Z800⟩,⟨(R u103 (R u71 Z2018 71) 103),(R Z5778 u114 114),(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨Z2917,Z7212,Z2917,Z2917⟩,(R (R (R Z4127 u26 26) u84 84) u90 90)⟩,⟨⟨(R u30 Z1084 30),(R (R (R Z5358 u26 26) u90 90) u100 100),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2250,Z6138,Z2250,Z2250⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7444 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R (R Z4772 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4833 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1128 u94 94),(R (R Z5378 u26 26) u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6362 u28 28),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3335,Z7483,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4951 u26 26) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u93 Z1484 93),Z5492,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u57 Z2512 57),Z6895,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3611,Z7623,Z3611,Z3611⟩⟩,⟨⟨Z653,(R Z5153 u84 84),Z653,Z653⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R Z5698 u100 100),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R Z2767 u125 125),(R Z7097 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3786,(R (R Z7766 u28 28) u52 52),Z3786,Z3786⟩⟩,⟨⟨Z868,Z5276,Z868,Z868⟩,⟨(R u57 Z2095 57),(R Z5816 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2957 121),Z7268,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4331⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4853 u76 76) u102 102) u114 114),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1197,(R (R Z5394 u26 26) u90 90),Z1197,Z1197⟩,⟨(R Z2347 u125 125),(R Z6454 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3384,(R Z7524 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z430 65),(R Z5042 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1574 u29 29),(R Z5604 u102 102),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6956,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3656,(R Z7685 u52 52),Z3656,Z3656⟩⟩,⟨⟨Z689,(R Z5187 u84 84),Z689,Z689⟩,⟨(R u4 Z1825 4),(R (R (R Z5719 u102 102) u107 107) u114 114),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2847,Z7146,Z2847,Z2847⟩,⟨Z3828,Z7812,Z3828,Z3828⟩⟩,⟨⟨(R Z942 u3 3),(R (R Z5317 u26 26) u90 90),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z2164,Z5846,Z2164,Z2164⟩,⟨(R u57 Z3033 57),Z7347,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4575⟩⟩,⟨⟨⟨(R u4 Z160 4),(R Z4876 u76 76),(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R (R Z1256 u26 26) u29 29),(R (R Z5410 u26 26) u90 90),(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,⟨Z2417,(R (R Z6562 u28 28) u52 52),Z2417,Z2417⟩,⟨Z3443,Z7554,Z3443,Z3443⟩⟩,⟨⟨Z500,(R (R (R Z5078 u26 26) u84 84) u90 90),Z500,Z500⟩,⟨Z1640,Z5636,Z1640,Z1640⟩,⟨Z2655,(R Z6995 u28 28),Z2655,Z2655⟩,⟨Z3696,Z7723,Z3696,Z3696⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5207 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1928,(R Z5749 u102 102),Z1928,Z1928⟩,⟨Z2878,Z7188,Z2878,Z2878⟩,⟨Z3866,(R Z7840 u52 52),Z3866,Z3866⟩⟩,⟨⟨(R Z1047 u29 29),(R (R (R Z5346 u26 26) u90 90) u114 114),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z2198,Z6070,Z2198,Z2198⟩,⟨Z3117,Z7402,Z3117,Z3117⟩,Z4727⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z4926 u102 102),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1379,(R Z5450 u100 100),Z1379,Z1379⟩,⟨(R (R Z2480 u46 46) u64 64),Z6678,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3512,(R Z7589 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u4 Z555 4),(R Z5120 u84 84),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u65 Z1701 65),(R Z5671 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2731,Z7038,Z2731,Z2731⟩,⟨Z3738,(R Z7747 u28 28),Z3738,Z3738⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R Z5251 u100 100),(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨(R u103 (R u71 Z2023 71) 103),(R Z5792 u107 107),(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨(R Z2926 u128 128),Z7223,(R Z2926 u128 128),(R Z2926 u128 128)⟩,(R Z4219 u107 107)⟩,⟨⟨(R u30 Z1093 30),(R (R (R Z5362 u26 26) u90 90) u100 100),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2254,(R Z6162 u52 52),Z2254,Z2254⟩,⟨Z3256,(R Z7449 u28 28),Z3256,Z3256⟩,(R (R (R Z4784 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z4839 u76 76) u100 100),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R u7 Z1139 7),(R (R (R Z5382 u26 26) u90 90) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6386,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3352,Z7494,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z392 1),Z4986,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5505,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u57 Z2521 57),(R Z6899 u52 52),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3620,(R Z7630 u52 52),Z3620,Z3620⟩⟩,⟨⟨(R u30 Z660 30),(R (R Z5161 u84 84) u107 107),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1765,(R Z5703 u100 100),Z1765,Z1765⟩,⟨(R u126 Z2800 126),Z7123,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3803,(R Z7780 u52 52),Z3803,Z3803⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5286 u114 114),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u121 Z2117 121),(R Z5827 u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7278,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4431⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4861 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1205,(R (R Z5398 u26 26) u90 90),Z1205,Z1205⟩,⟨(R u126 Z2386 126),Z6490,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3390,(R Z7530 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z453,(R Z5063 u84 84),Z453,Z453⟩,⟨(R u93 Z1583 93),(R Z5608 u107 107),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2634 u52 52),(R Z6969 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3665,(R (R Z7695 u28 28) u52 52),Z3665,Z3665⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z5195 u26 26) u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u4 Z1836 4),(R (R Z5732 u102 102) u114 114),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2851 u39 39),(R Z7150 u52 52),(R Z2851 u39 39),(R Z2851 u39 39)⟩,⟨Z3832,(R Z7817 u52 52),Z3832,Z3832⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z5321 u26 26) u90 90) u114 114),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z2171,(R Z5855 u114 114),Z2171,Z2171⟩,⟨(R u121 Z3048 121),(R Z7357 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4611 u107 107)⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R Z4886 u76 76),(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5415 u26 26) u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u103 Z2435 103),Z6602,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3449,Z7561,Z3449,Z3449⟩⟩,⟨⟨(R Z515 u3 3),(R (R (R (R Z5082 u26 26) u84 84) u90 90) u114 114),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5651,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2661,Z7005,Z2661,Z2661⟩,⟨Z3712,Z7729,Z3712,Z3712⟩⟩,⟨⟨Z765,Z5215,Z765,Z765⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5755 u107 107) u114 114),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7197,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨Z3881,Z7847,Z3881,Z3881⟩⟩,⟨⟨(R u93 Z1067 93),(R (R Z5350 u26 26) u90 90),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2242,Z6090,Z2242,Z2242⟩,⟨(R Z3123 u128 128),Z7410,(R Z3123 u128 128),(R Z3123 u128 128)⟩,(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4939 u26 26) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1389,(R Z5461 u102 102),Z1389,Z1389⟩,⟨Z2489,(R Z6710 u52 52),Z2489,Z2489⟩,⟨Z3524,(R Z7593 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R Z569 u28 28),(R (R (R Z5127 u84 84) u100 100) u102 102),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1712,(R (R Z5676 u100 100) u107 107),Z1712,Z1712⟩,⟨(R (R Z2741 u54 54) u61 61),Z7045,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3758,(R Z7751 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R u1 Z817 1),(R Z5258 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2042,(R Z5797 u107 107),Z2042,Z2042⟩,⟨(R u57 Z2939 57),(R Z7249 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4271 u26 26) u90 90) u102 102)⟩,⟨⟨Z1106,(R (R (R Z5366 u26 26) u90 90) u102 102),Z1106,Z1106⟩,⟨Z2258,(R Z6194 u28 28),Z2258,Z2258⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7459 u52 52),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩,(R (R (R Z4789 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4844 u76 76) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1146 7),(R (R (R Z5386 u26 26) u90 90) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2330,Z6406,Z2330,Z2330⟩,⟨Z3359,Z7508,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z404 1),(R Z5010 u102 102),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5590 u100 100),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u121 Z2548 121),Z6911,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3641,(R Z7648 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u30 Z669 30),(R Z5169 u84 84),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R (R Z1788 u3 3) u39 39),(R (R Z5708 u102 102) u107 107),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨Z2825,(R Z7129 u28 28),Z2825,Z2825⟩,⟨Z3818,Z7800,Z3818,Z3818⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z5293,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R Z2131 u107 107),Z5833,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3019 57),(R Z7285 u52 52),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4459⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4866 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1223,(R (R Z5402 u26 26) u90 90),Z1223,Z1223⟩,⟨Z2401,(R Z6526 u52 52),Z2401,Z2401⟩,⟨Z3422,Z7541,Z3422,Z3422⟩⟩,⟨⟨Z484,(R Z5068 u84 84),Z484,Z484⟩,⟨Z1606,Z5614,Z1606,Z1606⟩,⟨Z2642,Z6978,Z2642,Z2642⟩,⟨Z3672,Z7707,Z3672,Z3672⟩⟩,⟨⟨(R Z704 u94 94),(R (R (R Z5199 u26 26) u90 90) u107 107),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1893 u39 39),(R Z5736 u102 102),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2856,Z7159,Z2856,Z2856⟩,⟨Z3840,(R Z7825 u52 52),Z3840,Z3840⟩⟩,⟨⟨Z971,(R (R Z5325 u26 26) u90 90),Z971,Z971⟩,⟨Z2180,(R Z5862 u114 114),Z2180,Z2180⟩,⟨Z3071,Z7372,Z3071,Z3071⟩,Z4639⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4899 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1363 u28 28),Z5433,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2459,(R Z6622 u52 52),Z2459,Z2459⟩,⟨Z3471,(R Z7566 u52 52),Z3471,Z3471⟩⟩,⟨⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R Z5086 u26 26) u84 84) u90 90),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107)⟩,⟨(R u1 Z1666 1),(R (R Z5659 u100 100) u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2665,Z7022,Z2665,Z2665⟩,⟨Z3719,(R Z7738 u28 28),Z3719,Z3719⟩⟩,⟨⟨Z776,Z5237,Z776,Z776⟩,⟨(R u103 (R u71 Z2010 71) 103),(R Z5768 u114 114),(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨Z2910,Z7202,Z2910,Z2910⟩,Z3885⟩,⟨⟨(R u30 Z1078 30),(R (R (R (R Z5354 u26 26) u90 90) u100 100) u107 107),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2246,Z6118,Z2246,Z2246⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7419,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,(R (R Z4755 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u4 Z335 4) 7),(R (R (R Z4943 u26 26) u90 90) u107 107),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1393,(R (R Z5475 u107 107) u114 114),Z1393,Z1393⟩,⟨Z2498,Z6887,Z2498,Z2498⟩,⟨Z3547,Z7601,Z3547,Z3547⟩⟩,⟨⟨Z621,(R (R Z5141 u84 84) u102 102),Z621,Z621⟩,⟨Z1724,(R Z5683 u100 100),Z1724,Z1724⟩,⟨Z2748,(R Z7051 u52 52),Z2748,Z2748⟩,⟨Z3762,(R (R Z7757 u28 28) u52 52),Z3762,Z3762⟩⟩,⟨⟨(R u65 Z845 65),(R Z5264 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z2053 u39 39),(R (R Z5803 u107 107) u114 114),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u57 Z2947 57),(R Z7253 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4291 u26 26) u90 90) u114 114)⟩,⟨⟨Z1114,(R (R (R Z5370 u26 26) u90 90) u102 102),Z1114,Z1114⟩,⟨Z2262,(R Z6226 u52 52),Z2262,Z2262⟩,⟨Z3318,Z7470,Z3318,Z3318⟩,(R (R (R (R Z4793 u26 26) u76 76) u90 90) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4798 u26 26) u76 76) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1124 u94 94),(R (R Z5375 u26 26) u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z6318,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3326,Z7479,Z3326,Z3326⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R Z4948 u26 26) u90 90),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5484,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2506 u128 128),Z6892,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3603,Z7613,Z3603,Z3603⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z5148 u84 84) u107 107),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1735,(R Z5692 u100 100),Z1735,Z1735⟩,⟨Z2761,(R Z7080 u52 52),Z2761,Z2761⟩,⟨Z3780,(R Z7763 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u65 Z856 65),(R Z5271 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2083,(R Z5811 u107 107),Z2083,Z2083⟩,⟨(R u121 Z2953 121),Z7262,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4311 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4849 u76 76) u102 102),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1189,(R (R (R Z5391 u26 26) u90 90) u114 114),Z1189,Z1189⟩,⟨(R Z2344 u125 125),Z6438,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3378,Z7518,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z424 65),Z5037,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1560,(R (R Z5599 u102 102) u107 107),Z1560,Z1560⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6940,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3649,Z7669,Z3649,Z3649⟩⟩,⟨⟨Z683,(R (R Z5181 u84 84) u114 114),Z683,Z683⟩,⟨Z1820,(R Z5715 u102 102),Z1820,Z1820⟩,⟨Z2834,(R (R Z7135 u28 28) u52 52),Z2834,Z2834⟩,⟨Z3825,Z7808,Z3825,Z3825⟩⟩,⟨⟨(R Z938 u3 3),(R (R Z5314 u26 26) u90 90),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5842 u114 114),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3030 57),Z7316,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4539 u102 102)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4873 u76 76) u107 107),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R (R Z1234 u72 72) u84 84),(R (R (R Z5407 u26 26) u90 90) u114 114),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨Z2408,(R Z6550 u28 28),Z2408,Z2408⟩,⟨Z3430,Z7549,Z3430,Z3430⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5075 u26 26) u84 84) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5622 u107 107),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2647,(R Z6990 u52 52),Z2647,Z2647⟩,⟨Z3690,(R Z7716 u52 52),Z3690,Z3690⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5204 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1914,(R Z5744 u102 102),Z1914,Z1914⟩,⟨(R u103 Z2865 103),Z7179,(R u103 Z2865 103),(R u103 Z2865 103)⟩,⟨Z3861,(R Z7835 u52 52),Z3861,Z3861⟩⟩,⟨⟨Z1023,(R (R (R Z5343 u26 26) u90 90) u107 107),Z1023,Z1023⟩,⟨Z2188,Z6046,Z2188,Z2188⟩,⟨Z3105,Z7398,Z3105,Z3105⟩,Z4671⟩⟩,⟨⟨⟨Z269,(R Z4914 u84 84),Z269,Z269⟩,⟨Z1375,(R Z5446 u100 100),Z1375,Z1375⟩,⟨(R (R Z2477 u46 46) u64 64),Z6650,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3501,Z7584,Z3501,Z3501⟩⟩,⟨⟨(R u4 Z548 4),(R Z5098 u84 84),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u65 Z1694 65),(R Z5665 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2716 u84 84) u100 100) u114 114),Z7033,(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R (R Z2716 u84 84) u100 100) u114 114)⟩,⟨Z3733,(R Z7744 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R (R Z5247 u100 100) u102 102),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨(R u103 (R u71 Z2019 71) 103),Z5785,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨Z2920,(R Z7213 u52 52),Z2920,Z2920⟩,(R Z4131 u84 84)⟩,⟨⟨(R u30 Z1087 30),(R (R (R Z5359 u26 26) u90 90) u100 100),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2251,Z6142,Z2251,Z2251⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7445 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R (R Z4773 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4835 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1132 7),(R (R Z5379 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2295,Z6370,Z2295,Z2295⟩,⟨Z3337,Z7485,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z344 7),(R Z4979 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u93 Z1485 93),(R Z5498 u114 114),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u57 Z2515 57),Z6896,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3613,Z7624,Z3613,Z3613⟩⟩,⟨⟨(R u30 Z655 30),(R Z5154 u84 84),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5699 u100 100),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R Z2769 u125 125),Z7102,(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3787,(R (R Z7768 u28 28) u52 52),Z3787,Z3787⟩⟩,⟨⟨Z877,(R (R Z5279 u107 107) u114 114),Z877,Z877⟩,⟨(R u57 Z2099 57),(R Z5817 u114 114),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2961 121),(R Z7270 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4343⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4854 u76 76) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1200,(R (R Z5395 u26 26) u90 90),Z1200,Z1200⟩,⟨(R u126 Z2377 126),Z6462,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3385,(R Z7526 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z431 65),(R Z5046 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1577 u29 29),(R Z5605 u102 102),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2613,(R Z6957 u52 52),Z2613,Z2613⟩,⟨Z3658,(R Z7689 u28 28),Z3658,Z3658⟩⟩,⟨⟨Z691,(R Z5189 u84 84),Z691,Z691⟩,⟨(R u4 Z1827 4),(R (R Z5721 u102 102) u107 107),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2848 u39 39),Z7147,(R Z2848 u39 39),(R Z2848 u39 39)⟩,⟨Z3829,(R Z7813 u52 52),Z3829,Z3829⟩⟩,⟨⟨(R Z943 u3 3),(R (R (R Z5318 u26 26) u90 90) u107 107),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z2166,Z5847,Z2166,Z2166⟩,⟨(R u57 Z3034 57),Z7349,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4595 u107 107)⟩⟩,⟨⟨⟨(R u4 Z161 4),(R Z4882 u76 76),(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5411 u26 26) u90 90),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2427 u39 39),(R Z6566 u28 28),(R Z2427 u39 39),(R Z2427 u39 39)⟩,⟨Z3445,Z7557,Z3445,Z3445⟩⟩,⟨⟨Z503,(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),Z503,Z503⟩,⟨Z1649,Z5637,Z1649,Z1649⟩,⟨Z2658,(R Z6996 u28 28),Z2658,Z2658⟩,⟨Z3707,Z7724,Z3707,Z3707⟩⟩,⟨⟨(R u7 Z723 7),(R Z5210 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1931,(R Z5750 u102 102),Z1931,Z1931⟩,⟨Z2888,Z7189,Z2888,Z2888⟩,⟨Z3868,Z7843,Z3868,Z3868⟩⟩,⟨⟨(R u93 Z1054 93),(R (R Z5347 u26 26) u90 90),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2207,Z6074,Z2207,Z2207⟩,⟨(R Z3118 u128 128),Z7407,(R Z3118 u128 128),(R Z3118 u128 128)⟩,(R (R Z4733 u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z4927,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1384,(R Z5451 u100 100),Z1384,Z1384⟩,⟨Z2484,(R Z6682 u52 52),Z2484,Z2484⟩,⟨Z3517,(R Z7590 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z5121 u84 84) u114 114),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u65 Z1703 65),(R (R Z5672 u100 100) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2735,Z7040,Z2735,Z2735⟩,⟨Z3739,(R Z7748 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R (R Z5252 u100 100) u114 114),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R u103 Z2024 103),(R Z5793 u107 107),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2928 u128 128),Z7234,(R Z2928 u128 128),(R Z2928 u128 128)⟩,(R (R Z4255 u26 26) u90 90)⟩,⟨⟨(R Z1099 u54 54),(R (R (R Z5363 u26 26) u90 90) u102 102),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2255,Z6166,Z2255,Z2255⟩,⟨Z3257,(R Z7450 u28 28),Z3257,Z3257⟩,(R (R (R Z4786 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1141 7),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6394 u52 52),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3353,Z7497,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z395 1),Z4988,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5507,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u57 Z2522 57),Z6900,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3632,(R Z7632 u52 52),Z3632,Z3632⟩⟩,⟨⟨Z663,(R (R Z5162 u84 84) u107 107),Z663,Z663⟩,⟨Z1773,(R Z5704 u100 100),Z1773,Z1773⟩,⟨(R u126 Z2807 126),Z7124,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3805,(R Z7789 u52 52),Z3805,Z3805⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),Z5289,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u121 Z2119 121),Z5830,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7279,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4439⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4862 u76 76) u114 114),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1206,(R (R Z5399 u26 26) u90 90),Z1206,Z1206⟩,⟨(R u126 Z2390 126),Z6502,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3413,Z7531,Z3413,Z3413⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z5064 u84 84) u107 107),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1586,Z5610,Z1586,Z1586⟩,⟨(R Z2635 u52 52),Z6973,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3668,(R Z7696 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R Z701 u94 94),(R (R (R Z5196 u26 26) u90 90) u100 100),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1839 u52 52),(R Z5733 u102 102),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2852,Z7153,Z2852,Z2852⟩,⟨Z3833,(R Z7821 u52 52),Z3833,Z3833⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5322 u26 26) u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2173,(R Z5859 u114 114),Z2173,Z2173⟩,⟨(R u121 Z3055 121),(R Z7358 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4619 u107 107)⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),(R Z4888 u76 76),(R u4 (R Z166 u3 3) 4),(R u4 (R Z166 u3 3) 4)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5416 u26 26) u90 90),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u103 Z2441 103),Z6606,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3454,Z7563,Z3454,Z3454⟩⟩,⟨⟨(R Z518 u3 3),(R (R (R Z5083 u26 26) u84 84) u90 90),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R (R Z5654 u100 100) u102 102) u107 107),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2662,(R Z7014 u52 52),Z2662,Z2662⟩,⟨Z3713,(R Z7733 u28 28),Z3713,Z3713⟩⟩,⟨⟨Z770,Z5221,Z770,Z770⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5757 u107 107),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2905,Z7198,Z2905,Z2905⟩,⟨Z3882,(R Z7848 u52 52),Z3882,Z3882⟩⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R (R Z5351 u26 26) u90 90),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2243,(R Z6094 u52 52),Z2243,Z2243⟩,⟨(R u126 Z3204 126),Z7412,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R (R (R Z4940 u26 26) u90 90) u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1390,Z5469,Z1390,Z1390⟩,⟨Z2491,Z6884,Z2491,Z2491⟩,⟨Z3530,(R Z7594 u28 28),Z3530,Z3530⟩⟩,⟨⟨Z599,(R (R Z5128 u84 84) u100 100),Z599,Z599⟩,⟨Z1718,(R (R Z5678 u100 100) u107 107),Z1718,Z1718⟩,⟨(R (R Z2743 u54 54) u61 61),Z7047,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3759,(R (R Z7752 u28 28) u52 52),Z3759,Z3759⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5259 u102 102) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2044,(R Z5799 u107 107),Z2044,Z2044⟩,⟨(R u57 Z2940 57),(R Z7250 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4275 u26 26) u90 90)⟩,⟨⟨Z1108,(R (R (R (R Z5367 u26 26) u90 90) u102 102) u114 114),Z1108,Z1108⟩,⟨Z2259,Z6202,Z2259,Z2259⟩,⟨(R (R Z3261 u125 125) u128 128),Z7463,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩,(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4845 u76 76) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1148 7),(R (R (R Z5387 u26 26) u90 90) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2334,(R Z6410 u28 28),Z2334,Z2334⟩,⟨Z3372,(R Z7510 u52 52),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z415 65),(R Z5011 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5591 u100 100),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u121 Z2550 121),Z6912,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3642,(R (R Z7650 u28 28) u52 52),Z3642,Z3642⟩⟩,⟨⟨(R Z674 u46 46),(R Z5170 u84 84),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R (R Z1790 u3 3) u39 39),(R Z5710 u102 102),(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨Z2826,(R Z7130 u28 28),Z2826,Z2826⟩,⟨Z3821,(R Z7801 u52 52),Z3821,Z3821⟩⟩,⟨⟨Z917,Z5295,Z917,Z917⟩,⟨Z2136,Z5837,Z2136,Z2136⟩,⟨(R u57 Z3020 57),Z7287,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4499 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4868 u76 76) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z5403 u26 26) u90 90) u114 114),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨Z2402,(R Z6534 u28 28),Z2402,Z2402⟩,⟨Z3424,Z7543,Z3424,Z3424⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5070 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u30 Z1608 30),Z5615,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2643,Z6979,Z2643,Z2643⟩,⟨Z3674,Z7708,Z3674,Z3674⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5200 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1894 u39 39),(R Z5737 u102 102),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u103 Z2857 103),Z7163,(R u103 Z2857 103),(R u103 Z2857 103)⟩,⟨Z3854,Z7827,Z3854,Z3854⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5326 u26 26) u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2183,Z5870,Z2183,Z2183⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7375 u52 52),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,Z4647⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4902 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1369,(R Z5434 u107 107),Z1369,Z1369⟩,⟨Z2461,Z6626,Z2461,Z2461⟩,⟨Z3472,(R Z7568 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z5087 u26 26) u84 84) u90 90),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R u1 Z1672 1),(R (R Z5660 u100 100) u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2697,Z7023,Z2697,Z2697⟩,⟨Z3722,(R (R Z7739 u28 28) u52 52),Z3722,Z3722⟩⟩,⟨⟨Z777,(R Z5238 u107 107),Z777,Z777⟩,⟨(R u103 (R u71 Z2012 71) 103),Z5772,(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨Z2911,Z7204,Z2911,Z2911⟩,(R Z4023 u76 76)⟩,⟨⟨Z1079,(R (R (R Z5355 u26 26) u90 90) u100 100),Z1079,Z1079⟩,⟨Z2247,Z6126,Z2247,Z2247⟩,⟨Z3211,(R Z7421 u52 52),Z3211,Z3211⟩,(R (R Z4761 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z4944 u26 26) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1427,(R Z5476 u107 107),Z1427,Z1427⟩,⟨(R Z2501 u128 128),Z6888,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3550,(R Z7603 u52 52),Z3550,Z3550⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z5143 u84 84) u102 102),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1726,(R Z5684 u100 100),Z1726,Z1726⟩,⟨Z2749,Z7052,Z2749,Z2749⟩,⟨Z3763,(R Z7759 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z847 65),(R Z5265 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z2054 u39 39),(R (R Z5805 u107 107) u114 114),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7254 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4295 u26 26) u90 90)⟩,⟨⟨Z1115,(R (R (R Z5371 u26 26) u90 90) u102 102),Z1115,Z1115⟩,⟨Z2264,Z6230,Z2264,Z2264⟩,⟨Z3319,(R Z7472 u52 52),Z3319,Z3319⟩,(R (R (R Z4794 u26 26) u76 76) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33636 ok33636)
