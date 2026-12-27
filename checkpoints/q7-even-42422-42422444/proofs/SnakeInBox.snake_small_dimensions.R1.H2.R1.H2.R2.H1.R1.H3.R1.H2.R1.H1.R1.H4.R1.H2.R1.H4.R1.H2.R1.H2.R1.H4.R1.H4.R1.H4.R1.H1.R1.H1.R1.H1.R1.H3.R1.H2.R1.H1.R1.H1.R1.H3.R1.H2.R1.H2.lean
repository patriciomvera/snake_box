import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s29896 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131948912263192) (lf 57349) (lf 57349)) (node (lf 90067113590792198824411146) (lf 8855392018564662329398) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107603027) (lf 2056376) (lf 6107603027) (lf 6107603027)) (lf 3260681)) (node (node (lf 112710479093893) (lf 963864884028997672) (lf 112710479093893) (lf 112710479093893)) (node (lf 3691405331) (lf 9150666036628746534988) (lf 3691405331) (lf 3691405331)) (node (lf 1558297154224209946) (lf 7969660049559096819724) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3539285)) (node (node (lf 48930482233365) (lf 8486322023603420708908) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115691389089) (lf 134702523547656) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892455) (lf 999900283084193824) (lf 1892455) (lf 1892455)) (lf 9329000472)) (node (node (lf 53328528777233) (lf 12885770304) (lf 53328528777233) (lf 53328528777233)) (node (lf 118760544960648) (lf 1130514567882424352) (lf 118760544960648) (lf 118760544960648)) (lf 2023603) (lf 7114276875))) (node (node (node (lf 1335443) (lf 8486276978811053899804) (lf 1335443) (lf 1335443)) (node (lf 3288703013) (lf 864793390150582330) (lf 3288703013) (lf 3288703013)) (node (lf 1531272257522401300) (lf 16443293766) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3277083)) (node (node (lf 113260302041226) (lf 954863182198259752) (lf 113260302041226) (lf 113260302041226)) (node (lf 12819292339) (lf 1035944469642133588) (lf 12819292339) (lf 12819292339)) (node (lf 6376087631) (lf 90169349013516) (lf 6376087631) (lf 6376087631)) (lf 3440993)) (node (node (lf 711654513434574986) (lf 954857685043019820) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15235342531) (lf 1103478675124649996) (lf 15235342531) (lf 15235342531)) (node (lf 1630363545429098570) (lf 118758262374436) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 12482723851)) (node (node (lf 1008911880453079196) (lf 126458065109076) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1679437) (lf 16443015204) (lf 1679437) (lf 1679437)) (lf 974951) (lf 327704))) (node (node (node (lf 10000375941) (lf 7896026204447548293148) (lf 10000375941) (lf 10000375941)) (node (lf 3288719399) (lf 8486421113790339317824) (lf 3288719399) (lf 3288719399)) (node (lf 14564384979) (lf 5682227753418909384712) (lf 14564384979) (lf 14564384979)) (lf 3309867)) (node (node (lf 1319057) (lf 1117004865827602472) (lf 1319057) (lf 1319057)) (node (lf 105015911211163) (lf 1117010363385987158) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025212065) (lf 8781343814799604269076) (lf 123710025212065) (lf 123710025212065)) (lf 3506539)) (node (node (lf 86322065875085) (lf 1116987273641803820) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369609413) (lf 1130500273425743892) (lf 15369609413) (lf 15369609413)) (node (lf 7449960551) (lf 12349423658) (lf 7449960551) (lf 7449960551)) (lf 868359)) (node (node (lf 8338730055520019054755) (lf 16643981402) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6375989319) (lf 1103478677137915946) (lf 6375989319) (lf 6375989319)) (lf 25233924184) (lf 1116987273641295896))) (node (node (node (lf 106507) (lf 7896161312436369653788) (lf 106507) (lf 106507)) (node (lf 62125695639569) (lf 9150666030031676768320) (lf 62125695639569) (lf 62125695639569)) (node (lf 66526426865689) (lf 7969741112153366380552) (lf 66526426865689) (lf 66526426865689)) (lf 3162439)) (node (node (lf 83418980732527781374738436) (lf 102266124582956) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228341815) (lf 1117018059967381604) (lf 4228341815) (lf 4228341815)) (node (lf 15369789603) (lf 8191327227616722354196) (lf 15369789603) (lf 15369789603)) (lf 3473785)) (node (node (lf 6375596059) (lf 116560715481146) (lf 6375596059) (lf 6375596059)) (node (lf 15503777987) (lf 1130500273828397082) (lf 15503777987) (lf 15503777987)) (node (lf 16175194289) (lf 14497022040) (lf 16175194289) (lf 16175194289)) (lf 1008911876090232843)) (node (node (lf 88859811120685952419553286) (lf 837769592289312822) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1843407) (lf 1103490772168654896) (lf 1843407) (lf 1843407)) (lf 210014640652350) (lf 963875879145439256)))) (node (node (node (node (lf 286727) (lf 1117015860944044056) (lf 286727) (lf 286727)) (node (lf 102815948431523) (lf 1035927976699183158) (lf 102815948431523) (lf 102815948431523)) (node (lf 14295916739) (lf 1130512370872401982) (lf 14295916739) (lf 14295916739)) (lf 3195149)) (node (node (lf 7526974222789667537028) (lf 12482723880) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12550824099) (lf 9150548947436481200212) (lf 12550824099) (lf 12550824099)) (node (lf 15101304989) (lf 6125012663782550487052) (lf 15101304989) (lf 15101304989)) (lf 3490135)) (node (node (lf 1269787) (lf 837764094731173932) (lf 1269787) (lf 1269787)) (node (lf 106115624272032) (lf 1130512367248523272) (lf 106115624272032) (lf 106115624272032)) (node (lf 127008828350631) (lf 122056528871456) (lf 127008828350631) (lf 127008828350631)) (lf 1116978478823964700)) (node (node (lf 87045020344130017658339344) (lf 117661435084876) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 50032947060803) (lf 1130534359092019232) (lf 50032947060803) (lf 50032947060803)) (lf 1859795) (lf 123152416636939))) (node (node (node (lf 1089541) (lf 105563585773596) (lf 1089541) (lf 1089541)) (node (lf 130304007577771) (lf 8486421110491804434490) (lf 130304007577771) (lf 130304007577771)) (node (lf 119311307415701) (lf 1130525565817438282) (lf 119311307415701) (lf 119311307415701)) (lf 3244321)) (node (node (lf 3288473613) (lf 1035930175722176552) (lf 3288473613) (lf 3288473613)) (node (lf 12886417590) (lf 9150666041026793046100) (lf 12886417590) (lf 12886417590)) (node (lf 123160269340878) (lf 7453277316283856453644) (lf 123160269340878) (lf 123160269340878)) (lf 3391845)) (node (node (lf 1286173) (lf 9150539918246993887276) (lf 1286173) (lf 1286173)) (node (lf 55530505150531) (lf 1130512367516958732) (lf 55530505150531) (lf 55530505150531)) (node (lf 16175177957) (lf 828759099599880230) (lf 16175177957) (lf 16175177957)) (lf 13690830859)) (node (node (lf 2617548835) (lf 14362034262) (lf 2617548835) (lf 2617548835)) (node (lf 1495237412451287052) (lf 1103478676869480486) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 7986798647) (lf 123151745089560))) (node (node (node (lf 13221666949) (lf 7527109337371195686940) (lf 13221666949) (lf 13221666949)) (node (lf 4228243499) (lf 7896161332227578953792) (lf 4228243499) (lf 4228243499)) (node (lf 14430134471) (lf 6124985639985762959368) (lf 14430134471) (lf 14430134471)) (lf 3309873)) (node (node (lf 1220755) (lf 126450683035688) (lf 1220755) (lf 1220755)) (node (lf 1126002723126591642) (lf 1080987063388209242) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123709890961569) (lf 7305631310497920057364) (lf 123709890961569) (lf 123709890961569)) (lf 3441009)) (node (node (lf 121506840682637) (lf 112162400469046) (lf 121506840682637) (lf 121506840682637)) (node (lf 125908377247941) (lf 1130512368053829652) (lf 125908377247941) (lf 125908377247941)) (node (lf 131957436235982) (lf 1071957878195994672) (lf 131957436235982) (lf 131957436235982)) (lf 16107266160)) (node (node (lf 10773096719422698307588) (lf 131956428636256) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1695943) (lf 1130511270018580522) (lf 1695943) (lf 1695943)) (lf 1121531563521802424) (lf 13690830872))) (node (node (node (lf 1155211) (lf 8265105201110486532124) (lf 1155211) (lf 1155211)) (node (lf 91882494649641645491159056) (lf 963882477557563468) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14564384981) (lf 96766150443016) (lf 14564384981) (lf 14564384981)) (lf 3342663)) (node (node (lf 116558702747794) (lf 117659287601196) (lf 116558702747794) (lf 116558702747794)) (node (lf 106115691372703) (lf 9150666050922397696102) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876069) (lf 6125039693076896153626) (lf 1876069) (lf 1876069)) (lf 3219847)) (node (node (lf 12819112095) (lf 125356808634426) (lf 12819112095) (lf 12819112095)) (node (lf 127008023044291) (lf 1130525562596212762) (lf 127008023044291) (lf 127008023044291)) (node (lf 974931) (lf 122059079008326) (lf 974931) (lf 974931)) (lf 1026932871938015243)) (node (node (lf 15436406946) (lf 9150422830154240180278) (lf 15436406946) (lf 15436406946)) (node (lf 1974477) (lf 1130525564072607792) (lf 1974477) (lf 1974477)) (lf 3195139) (lf 1026937269984591896)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008892084880736284) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 837764100167843978) (lf 8855446061760190873654) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 963886882651390098) (lf 16443228222) (lf 963886882651390098) (lf 963886882651390098)) (lf 3260687)) (node (node (lf 647215) (lf 14362001448) (lf 647215) (lf 647215)) (node (lf 34638307680295) (lf 1080980466318393428) (lf 34638307680295) (lf 34638307680295)) (node (lf 1008927826794610844) (lf 7969687071156861091852) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3440987)) (node (node (lf 50031738740763) (lf 864785692495446060) (lf 50031738740763) (lf 50031738740763)) (node (lf 4765294659) (lf 16845438984) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720846502) (lf 93469494558756) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 11543085063)) (node (node (lf 106113677910173) (lf 126457528238156) (lf 106113677910173) (lf 106113677910173)) (node (lf 99739700883462732043010058) (lf 134702523777060) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2040053) (lf 131948912394251))) (node (node (node (lf 4630585349) (lf 10469720092) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577765) (lf 1035930175722438714) (lf 130304007577765) (lf 130304007577765)) (node (lf 9002984002601856041108) (lf 1130525566756962392) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3162407)) (node (node (lf 9731940489) (lf 954868679756480552) (lf 9731940489) (lf 9731940489)) (node (lf 136352328261814) (lf 1117010363385856086) (lf 136352328261814) (lf 136352328261814)) (node (lf 122609909481630) (lf 7969903243938975268876) (lf 122609909481630) (lf 122609909481630)) (lf 3359079)) (node (node (lf 1946378261) (lf 1026915279752085548) (lf 1946378261) (lf 1946378261)) (node (lf 11953868503918561476612) (lf 16845471756) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15906676909) (lf 8191210143922015158310) (lf 15906676909) (lf 15906676909)) (lf 14362001419)) (node (node (lf 11476967587) (lf 14362165334) (lf 11476967587) (lf 11476967587)) (node (lf 112713566560397) (lf 1130511269750145062) (lf 112713566560397) (lf 112713566560397)) (lf 16712130743) (lf 11543085080))) (node (node (node (lf 581639) (lf 837755299711893532) (lf 581639) (lf 581639)) (node (lf 7449600047) (lf 9150548936441364922432) (lf 7449600047) (lf 7449600047)) (node (lf 53332287348821) (lf 5903651732698609958920) (lf 53332287348821) (lf 53332287348821)) (lf 3211583)) (node (node (lf 1269907) (lf 123152416636968) (lf 1269907) (lf 1269907)) (node (lf 483357) (lf 1080990361923141722) (lf 483357) (lf 483357)) (node (lf 1859683) (lf 8191093040436098662420) (lf 1859683) (lf 1859683)) (lf 3359091)) (node (node (lf 990879889489084556) (lf 123157516910646) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8412670172895966150788) (lf 16442884116) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131957436235982) (lf 12752191550) (lf 131957436235982) (lf 131957436235982)) (lf 1080963973643681803)) (node (node (lf 94569074278532) (lf 131956697071716) (lf 94569074278532) (lf 94569074278532)) (node (lf 14966972619) (lf 1130525563669954602) (lf 14966972619) (lf 14966972619)) (lf 2056429) (lf 15033171992))) (node (node (node (lf 1155085) (lf 8486511165991677591580) (lf 1155085) (lf 1155085)) (node (lf 132504104607889) (lf 8855446073854818779212) (lf 132504104607889) (lf 132504104607889)) (node (lf 16711885015) (lf 7969849198544423469064) (lf 16711885015) (lf 16711885015)) (lf 3391821)) (node (node (lf 14429905043) (lf 126455380754476) (lf 14429905043) (lf 14429905043)) (node (lf 105565935550622) (lf 1130488177992351752) (lf 105565935550622) (lf 105565935550622)) (node (lf 1603336999258325028) (lf 882806692369694746) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3408255)) (node (node (lf 14966579355) (lf 136351925076026) (lf 14966579355) (lf 14966579355)) (node (lf 14564253893) (lf 1103472079396962336) (lf 14564253893) (lf 14564253893)) (node (lf 2023669) (lf 8781650096957661364312) (lf 2023669) (lf 2023669)) (lf 116555346771979)) (node (node (lf 26940786663461) (lf 864791190053584950) (lf 26940786663461) (lf 26940786663461)) (node (lf 16174915729) (lf 138001461477438) (lf 16174915729) (lf 16174915729)) (lf 3318163) (lf 1117009263874179096)))) (node (node (node (node (lf 1597573) (lf 7527046286976412385308) (lf 1597573) (lf 1597573)) (node (lf 3288703019) (lf 7896071256936496496698) (lf 3288703019) (lf 3288703019)) (node (lf 48933972254741) (lf 1130534361507938372) (lf 48933972254741) (lf 48933972254741)) (lf 3277077)) (node (node (lf 1695889) (lf 15435874344) (lf 1695889) (lf 1695889)) (node (lf 12416639155) (lf 8855446078252865290324) (lf 12416639155) (lf 12416639155)) (node (lf 6510338135) (lf 7305631306099873546252) (lf 6510338135) (lf 6510338135)) (lf 3293535)) (node (node (lf 85232590957989897410068490) (lf 918828888023990316) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161584323) (lf 1130491476795719692) (lf 14161584323) (lf 14161584323)) (node (lf 9076870067985174806694) (lf 972878685588357156) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 837764098019508268)) (node (node (lf 123708011454621) (lf 117661971955796) (lf 123708011454621) (lf 123708011454621)) (node (lf 927853687049044106) (lf 1130512369127571492) (lf 927853687049044106) (lf 927853687049044106)) (lf 991351) (lf 10469212184))) (node (node (node (lf 9463472261) (lf 10469851164) (lf 9463472261) (lf 9463472261)) (node (lf 1062946280693907596) (lf 8855473085556978401338) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232775721031) (lf 1130534363252768862) (lf 52232775721031) (lf 52232775721031)) (lf 3457321)) (node (node (lf 10805715081) (lf 1080969471201902632) (lf 10805715081) (lf 10805715081)) (node (lf 4228341787) (lf 9150593984532266614870) (lf 4228341787) (lf 4228341787)) (node (lf 1585320401457315872) (lf 6051225691885624573972) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3359083)) (node (node (lf 10477894764999764770828) (lf 9150593961442522431532) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 117111747289283) (lf 1103472078591655956) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129856929895) (lf 118758396592166) (lf 62129856929895) (lf 62129856929895)) (lf 15033171979)) (node (node (lf 12013854883) (lf 15301640282) (lf 12013854883) (lf 12013854883)) (node (lf 1695823) (lf 1130525563401519142) (lf 1695823) (lf 1695823)) (lf 2039929) (lf 963864884028997656))) (node (node (node (lf 9739988966106397196292) (lf 864776897476165660) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 62125695672361) (lf 9150611986836148224064) (lf 62125695672361) (lf 62125695672361)) (node (lf 53332287348761) (lf 7969732104954111623176) (lf 53332287348761) (lf 53332287348761)) (lf 3350935)) (node (node (lf 14161240211) (lf 131948912394280) (lf 14161240211) (lf 14161240211)) (node (lf 1564735) (lf 8855464099248444571744) (lf 1564735) (lf 1564735)) (node (lf 6778806307) (lf 96766955749396) (lf 6778806307) (lf 6778806307)) (lf 3375481)) (node (node (lf 2214846491) (lf 131953610063926) (lf 2214846491) (lf 2214846491)) (node (lf 12027736550504384708614) (lf 1130491477735243802) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 202317723713584) (lf 13289062470) (lf 202317723713584) (lf 202317723713584)) (lf 102263910383674)) (node (node (lf 1368103) (lf 136354877866086) (lf 1368103) (lf 1368103)) (node (lf 16040845519) (lf 1103486374122078256) (lf 16040845519) (lf 16040845519)) (lf 1941725) (lf 16107044888))) (node (node (node (lf 81000834017446539126980612) (lf 1035913683316555804) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131954281685136) (lf 1035940071595622476) (lf 131954281685136) (lf 131954281685136)) (node (lf 1117015867454570708) (lf 130851011411976) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3391829)) (node (node (lf 14362787986) (lf 6863008545114027376684) (lf 14362787986) (lf 14362787986)) (node (lf 4362592289) (lf 1130493675550572552) (lf 4362592289) (lf 4362592289)) (node (lf 1099008066820260004) (lf 91270202834976) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 196615)) (node (node (lf 1318945) (lf 12885639232) (lf 1318945) (lf 1318945)) (node (lf 1777861) (lf 1130500274231050272) (lf 1777861) (lf 1777861)) (lf 2007219) (lf 1117010364661170262)) (node (node (lf 1333091880732508196) (lf 864791191127326774) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 16175079569) (lf 134704671424600) (lf 16175079569) (lf 16175079569)) (lf 3547567) (lf 117654858416152))))) (node (node (node (node (node (lf 155653) (lf 1026943867054456856) (lf 155653) (lf 155653)) (node (lf 90068884478223274941366282) (lf 8265105215404137693238) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107619411) (lf 138004682702958) (lf 6107619411) (lf 6107619411)) (lf 3293449)) (node (node (lf 112711552835717) (lf 1026915279751708712) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550856883) (lf 963886874530332756) (lf 12550856883) (lf 12550856883)) (node (lf 1558295504352788506) (lf 81373255860236) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3359063)) (node (node (lf 48929945329673) (lf 819749697295401004) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691323553) (lf 138001058430984) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029808136231) (lf 12349341728) (lf 61029808136231) (lf 61029808136231)) (lf 10469212171)) (node (node (lf 53330676293661) (lf 131954281152576) (lf 53330676293661) (lf 53330676293661)) (node (lf 1663051) (lf 1130525562998865952) (lf 1663051) (lf 1663051)) (lf 2056419) (lf 9329000538))) (node (node (node (lf 1597587) (lf 8855211860285916020764) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 8855301948771138011194) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530437) (lf 16845946950) (lf 119311307530437) (lf 119311307530437)) (lf 3293467)) (node (node (lf 1187857) (lf 864793387331960872) (lf 1187857) (lf 1187857)) (node (lf 12819292327) (lf 8855473099850629562452) (lf 12819292327) (lf 12819292327)) (node (lf 105784551419033653416149022) (lf 91268860657676) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3490145)) (node (node (lf 837756402579759242) (lf 8265096202707324796972) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 14161633475) (lf 1130500272888872972) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545429098538) (lf 122056797306916) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 12483387450)) (node (node (lf 1008911880453079184) (lf 14227947604) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 42336231399437) (lf 16845668388) (lf 42336231399437) (lf 42336231399437)) (lf 974935) (lf 105557411561496))) (node (node (node (lf 11074117765) (lf 8264961085922410414108) (lf 11074117765) (lf 11074117765)) (node (lf 4228259887) (lf 918839884214009920) (lf 4228259887) (lf 4228259887)) (node (lf 14967054551) (lf 5903588682303826657288) (lf 14967054551) (lf 14967054551)) (lf 3178801)) (node (node (lf 1450129) (lf 1008922871206674472) (lf 1450129) (lf 1450129)) (node (lf 1126004372998078634) (lf 9150666042126304673878) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101321433) (lf 6051252713483388846100) (lf 15101321433) (lf 15101321433)) (lf 3285391)) (node (node (lf 121506572230805) (lf 9150666019036560490540) (lf 121506572230805) (lf 121506572230805)) (node (lf 15369674949) (lf 134702523645972) (lf 15369674949) (lf 15369674949)) (node (lf 7449960527) (lf 118758665027626) (lf 7449960527) (lf 7449960527)) (lf 868363)) (node (node (lf 1351717) (lf 125359358771296) (lf 1351717) (lf 1351717)) (node (lf 7449731143) (lf 1130500274902138922) (lf 7449731143) (lf 7449731143)) (lf 136905775325369) (lf 12214255640))) (node (node (node (lf 221195) (lf 954848888949997596) (lf 221195) (lf 221195)) (node (lf 91880723694654925561987088) (lf 8412670172889455689804) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526963769369) (lf 91268592222216) (lf 66526963769369) (lf 66526963769369)) (lf 3211591)) (node (node (lf 117108525670547) (lf 105564659515436) (lf 117108525670547) (lf 117108525670547)) (node (lf 96111964126363120197550110) (lf 9150666049822886068324) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007363) (lf 8781623037976501747732) (lf 15504007363) (lf 15504007363)) (lf 3506553)) (node (node (lf 6375858207) (lf 117660227125306) (lf 6375858207) (lf 6375858207)) (node (lf 14430101703) (lf 1130507970409906202) (lf 14430101703) (lf 14430101703)) (node (lf 16175177905) (lf 14899675230) (lf 16175177905) (lf 16175177905)) (lf 1080969471201902603)) (node (node (lf 88859811120685952352403462) (lf 8486340043499488362550) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1974479) (lf 1130512369932877872) (lf 1974479) (lf 1974479)) (lf 210014640521278) (lf 1116998268757737496)))) (node (node (node (node (lf 286739) (lf 1117024657037197336) (lf 286739) (lf 286739)) (node (lf 837764100167843978) (lf 1080963973643976758) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14295916691) (lf 1130514569895690302) (lf 14295916691) (lf 14295916691)) (lf 3162383)) (node (node (lf 7527046280383705464964) (lf 12885426216) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550824083) (lf 1008922871206723668) (lf 12550824083) (lf 12550824083)) (node (lf 14832804045) (lf 6272586616372495335436) (lf 14832804045) (lf 14832804045)) (lf 3277145)) (node (node (lf 50029859676187) (lf 8486340038001930223660) (lf 50029859676187) (lf 50029859676187)) (node (lf 106115624206496) (lf 1130514566271811592) (lf 106115624206496) (lf 106115624206496)) (node (lf 131407143297191) (lf 828753601907441700) (lf 131407143297191) (lf 131407143297191)) (lf 94567328481320)) (node (node (lf 87046200935750735069642768) (lf 13690945612) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 58829979623499) (lf 1130494776941264932) (lf 58829979623499) (lf 58829979623499)) (lf 1859763) (lf 1080987063388209163))) (node (node (node (lf 872488965) (lf 112160655638556) (lf 872488965) (lf 872488965)) (node (lf 95119232770189) (lf 918836585679126586) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510330671253) (lf 16443326538) (lf 121510330671253) (lf 121510330671253)) (lf 3277089)) (node (node (lf 2214731785) (lf 102261695397928) (lf 2214731785) (lf 2214731785)) (node (lf 136352328261814) (lf 1026938369496268886) (lf 136352328261814) (lf 136352328261814)) (node (lf 123160269340830) (lf 96766418878476) (lf 123160269340830) (lf 123160269340830)) (lf 3424613)) (node (node (lf 18143888236565) (lf 963864884297777196) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042021443) (lf 1130514566540247052) (lf 55531042021443) (lf 55531042021443)) (node (lf 16175177933) (lf 7969786164642314584102) (lf 16175177933) (lf 16175177933)) (lf 13691347020)) (node (node (lf 2885984291) (lf 123159664394326) (lf 2885984291) (lf 2885984291)) (node (lf 182524098150412) (lf 1130500274633703462) (lf 182524098150412) (lf 182524098150412)) (lf 7986667575) (lf 7113867288))) (node (node (node (lf 13221798021) (lf 7896044218846057807900) (lf 13221798021) (lf 13221798021)) (node (lf 7449468971) (lf 9150539929242110165056) (lf 7449468971) (lf 7449468971)) (node (lf 14967038151) (lf 7010429355525432049672) (lf 14967038151) (lf 14967038151)) (lf 3359031)) (node (node (lf 10403094675) (lf 7114276904) (lf 10403094675) (lf 10403094675)) (node (lf 9224227823600260169882) (lf 1117015860944044122) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101304993) (lf 7969714097152671875092) (lf 15101304993) (lf 15101304993)) (lf 3457393)) (node (node (lf 121506572181645) (lf 116560447045686) (lf 121506572181645) (lf 121506572181645)) (node (lf 117111747289221) (lf 1103500665894404116) (lf 117111747289221) (lf 117111747289221)) (node (lf 16108085478) (lf 118759067680816) (lf 16108085478) (lf 16108085478)) (lf 16643981323)) (node (node (lf 10773348923200854310916) (lf 136354475212896) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1827023) (lf 1130512369530224682) (lf 1827023) (lf 1827023)) (lf 1121531563521802424) (lf 14227767320))) (node (node (node (lf 1269899) (lf 8412679153700431380508) (lf 1269899) (lf 1269899)) (node (lf 106114751766673) (lf 8855401037858544992332) (lf 106114751766673) (lf 106114751766673)) (node (lf 136903762043093) (lf 891813890416492552) (lf 136903762043093) (lf 136903762043093)) (lf 3162443)) (node (node (lf 116558232961156) (lf 11543461932) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015911309471) (lf 1117024657037197418) (lf 105015911309471) (lf 105015911309471)) (node (lf 55531981545509) (lf 7305631313796454940698) (lf 55531981545509) (lf 55531981545509)) (lf 3416479)) (node (node (lf 14966595743) (lf 126456320278586) (lf 14966595743) (lf 14966595743)) (node (lf 127008023109831) (lf 16442933274) (lf 127008023109831) (lf 127008023109831)) (node (lf 811091) (lf 118760812511306) (lf 811091) (lf 811091)) (lf 112157300195339)) (node (node (lf 126456052375714) (lf 7527136373262611120182) (lf 126456052375714) (lf 126456052375714)) (node (lf 1679505) (lf 16443113520) (lf 1679505) (lf 1679505)) (lf 3227907) (lf 1035944469373550616)))) (node (node (node (node (lf 1138821) (lf 94568469331996) (lf 1138821) (lf 1138821)) (node (lf 102266058326154) (lf 8855464076158700388406) (lf 102266058326154) (lf 102266058326154)) (node (lf 1744981) (lf 16845881406) (lf 1744981) (lf 1744981)) (lf 3293455)) (node (node (lf 81605370723245044590002182) (lf 737320) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437512784544503578662) (lf 1117009263874228308) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1826911) (lf 6051252709085342334988) (lf 1826911) (lf 1826911)) (lf 3473755)) (node (node (lf 85231410240267290920763402) (lf 8265006130714777223212) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033730115) (lf 1130534357481406472) (lf 5033730115) (lf 5033730115)) (node (lf 1071983720075411622) (lf 828759099465662500) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 11543085067)) (node (node (lf 123705863954589) (lf 13691076684) (lf 123705863954589) (lf 123705863954589)) (node (lf 99740291233317385855918090) (lf 138001058660388) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2007269) (lf 136348770959466))) (node (node (node (lf 1409392645) (lf 123155772080156) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577741) (lf 102261695660090) (lf 130304007577741) (lf 130304007577741)) (node (lf 9003002017000365523092) (lf 16443441240) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3211559)) (node (node (lf 10805715085) (lf 105559156588584) (lf 10805715085) (lf 10805715085)) (node (lf 16644571321) (lf 8486511197877514797142) (lf 16644571321) (lf 16644571321)) (node (lf 1843297) (lf 8191264172823892541452) (lf 1843297) (lf 1843297)) (lf 3408231)) (node (node (lf 18143888187405) (lf 1035922479141044268) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953940561512599404548) (lf 1130534357749841932) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906480301) (lf 104464745218086) (lf 15906480301) (lf 15906480301)) (lf 14362435670)) (node (node (lf 12013838499) (lf 131955757547606) (lf 12013838499) (lf 12013838499)) (node (lf 13758931085) (lf 1130512369261789222) (lf 13758931085) (lf 13758931085)) (lf 16577781975) (lf 837764092583575576))) (node (node (node (lf 1122313) (lf 864776896402423836) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 9150593972437638709312) (lf 1450033) (lf 1450033)) (node (lf 66526426882133) (lf 6125039683181291503624) (lf 66526426882133) (lf 66526426882133)) (lf 3244351)) (node (node (lf 1466515) (lf 1080987063388209192) (lf 1466515) (lf 1466515)) (node (lf 532525) (lf 131948912394330) (lf 532525) (lf 532525)) (node (lf 6913040483) (lf 7969741118750436147220) (lf 6913040483) (lf 6913040483)) (lf 3391859)) (node (node (lf 990878240020267148) (lf 125356540198966) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630279) (lf 16845537300) (lf 1630279) (lf 1630279)) (node (lf 16040902862) (lf 909834889216999492) (lf 16040902862) (lf 16040902862)) (lf 918836587893719098)) (node (node (lf 125355869642914) (lf 136354743648356) (lf 125355869642914) (lf 125355869642914)) (node (lf 16040714443) (lf 16443064362) (lf 16040714443) (lf 16040714443)) (lf 2056413) (lf 15301640216))) (node (node (node (lf 42334217805837) (lf 9150593952646429409308) (lf 42334217805837) (lf 42334217805837)) (node (lf 105564995944592) (lf 9150593979034708475980) (lf 105564995944592) (lf 105564995944592)) (node (lf 15101272277) (lf 8191210127429340741640) (lf 15101272277) (lf 15101272277)) (lf 3457357)) (node (node (lf 14429905055) (lf 11543593004) (lf 14429905055) (lf 14429905055)) (node (lf 105015844192414) (lf 1103469878763061256) (lf 105015844192414) (lf 105015844192414)) (node (lf 195719848296484) (lf 12349292570) (lf 195719848296484) (lf 195719848296484)) (lf 3441023)) (node (node (lf 1564831) (lf 112163071557696) (lf 1564831) (lf 1564831)) (node (lf 13356277897) (lf 1130494776672829472) (lf 13356277897) (lf 13356277897)) (node (lf 2056437) (lf 130856380121176) (lf 2056437) (lf 2056437)) (lf 1117009265149542484)) (node (node (lf 22542605918217) (lf 8265006136212335362102) (lf 22542605918217) (lf 22542605918217)) (node (lf 1974497) (lf 138001998348358) (lf 1974497) (lf 1974497)) (lf 3449251) (lf 117653784674328)))) (node (node (node (node (lf 1204363) (lf 7822194192156302082076) (lf 1204363) (lf 1204363)) (node (lf 26941055131661) (lf 864793389076840506) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531272257522516036) (lf 1130514570432561222) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3490073)) (node (node (lf 1302667) (lf 868392) (lf 1302667) (lf 1302667)) (node (lf 105015777091751) (lf 9150593983432754987092) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510338127) (lf 7453205258689818394636) (lf 6510338127) (lf 6510338127)) (lf 3318163)) (node (node (lf 102815008792731) (lf 8486421102795223040044) (lf 102815008792731) (lf 102815008792731)) (node (lf 15235326147) (lf 1130493675819008012) (lf 15235326147) (lf 15235326147)) (node (lf 61030076801099) (lf 12349374500) (lf 61030076801099) (lf 61030076801099)) (lf 1035922481624170540)) (node (node (lf 123708011454609) (lf 14227816532) (lf 123708011454609) (lf 123708011454609)) (node (lf 113263389532298) (lf 1130514568150859812) (lf 113263389532298) (lf 113263389532298)) (lf 8121147495) (lf 819740897712504856))) (node (node (node (lf 10000343173) (lf 131951865233436) (lf 10000343173) (lf 10000343173)) (node (lf 1062944631225090188) (lf 1080966172667363386) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 103367511432038939215151174) (lf 16443621486) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3195179)) (node (node (lf 11879456905) (lf 1116998268757737512) (lf 11879456905) (lf 11879456905)) (node (lf 3959775259) (lf 1026938369899003990) (lf 3959775259) (lf 3959775259)) (node (lf 1585320401457315872) (lf 6125012668180596998164) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3391851)) (node (node (lf 88521223397525) (lf 1035922479409578028) (lf 88521223397525) (lf 88521223397525)) (node (lf 125907840311491) (lf 1130493676355878932) (lf 125907840311491) (lf 125907840311491)) (node (lf 7584211051) (lf 122056931524646) (lf 7584211051) (lf 7584211051)) (lf 15033524320)) (node (node (lf 15235080355) (lf 15435874394) (lf 15235080355) (lf 15235080355)) (node (lf 5302214727) (lf 16443031590) (lf 5302214727) (lf 5302214727)) (lf 206716307161176) (lf 1008900880973791256))) (node (node (node (lf 9740061023700435124228) (lf 9150449837458353291292) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 62126769446957) (lf 1035933474525855808) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426882073) (lf 8191093033839028895752) (lf 66526426882073) (lf 66526426882073)) (lf 3506497)) (node (node (lf 1220629) (lf 136347495776296) (lf 1220629) (lf 1220629)) (node (lf 35738356244535) (lf 9150612004428334268512) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181492323) (lf 972878684514615316) (lf 7181492323) (lf 7181492323)) (lf 3408249)) (node (node (lf 4228128799) (lf 136351656640566) (lf 4228128799) (lf 4228128799)) (node (lf 12027736550504854511622) (lf 1130494776270176282) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 202317723713584) (lf 999910180299456586) (lf 202317723713584) (lf 202317723713584)) (lf 1080966172666970123)) (node (node (lf 56628540153895) (lf 16107044970) (lf 56628540153895) (lf 56628540153895)) (node (lf 1695949) (lf 1130507971886301232) (lf 1695949) (lf 1695949)) (lf 137455329968348) (lf 16643981336))) (node (node (node (lf 95117487743109) (lf 11543085096) (lf 95117487743109) (lf 95117487743109)) (node (lf 1466419) (lf 8855473095452583051340) (lf 1466419) (lf 1466419)) (node (lf 52232909840411) (lf 6051198665889813790732) (lf 52232909840411) (lf 52232909840411)) (lf 3424597)) (node (node (lf 14362787998) (lf 7527091331768779194412) (lf 14362787998) (lf 14362787998)) (node (lf 35738356162593) (lf 1130494775062216712) (lf 35738356162593) (lf 35738356162593)) (node (lf 1099004218327990436) (lf 882806692772347936) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1138712)) (node (node (lf 53328528793629) (lf 123158187999296) (lf 53328528793629) (lf 53328528793629)) (node (lf 1613961) (lf 138001058627616) (lf 1613961) (lf 1613961)) (lf 2056439) (lf 123151745499147)) (node (node (lf 1333088032240467976) (lf 9150449851752004452406) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1080987069697327248) (lf 138003206307928) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 3178761) (lf 1117010363385823256))))) (node (node (node (node (node (lf 286725) (lf 123152416636952) (lf 286725) (lf 286725)) (node (lf 90068884532267570048622602) (lf 9150548930943806783542) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6107586579) (lf 1103489673596534846) (lf 6107586579) (lf 6107586579)) (lf 3326217)) (node (node (lf 112711552966797) (lf 1116987273641295912) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388643) (lf 8265105231896812109908) (lf 12282388643) (lf 12282388643)) (node (lf 15101305045) (lf 8781316788803793485836) (lf 15101305045) (lf 15101305045)) (lf 3408215)) (node (node (lf 48930482233353) (lf 8855256905078282829868) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115288670369) (lf 1130507969201946632) (lf 106115288670369) (lf 106115288670369)) (node (lf 13208400242012121219110) (lf 104464342564896) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 10470121500)) (node (node (lf 53328528744465) (lf 136352327729216) (lf 53328528744465) (lf 53328528744465)) (node (lf 50033081294923) (lf 16442982432) (lf 50033081294923) (lf 50033081294923)) (lf 2056403) (lf 131948912263179))) (node (node (node (lf 1597603) (lf 100066027552796) (lf 1597603) (lf 1597603)) (node (lf 97318390292645) (lf 9150449853951027707962) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307530389) (lf 1130534361642156102) (lf 119311307530389) (lf 119311307530389)) (lf 3391773)) (node (node (lf 1140957193) (lf 954865381221548072) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925158) (lf 1080980466318524500) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025162959) (lf 7453250294686092181516) (lf 123710025162959) (lf 123710025162959)) (lf 3514795)) (node (node (lf 837755303000948874) (lf 8486457131592242069548) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 15235375299) (lf 1130507969470382092) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545428901930) (lf 130852890460196) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 12885426187)) (node (node (lf 1008911880453062800) (lf 131955623329876) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 182524098199620) (lf 1130534359360454692) (lf 182524098199620) (lf 182524098199620)) (lf 974903) (lf 112155286634520))) (node (node (node (lf 13221601413) (lf 8412535038512355262492) (lf 13221601413) (lf 13221601413)) (node (lf 7449485359) (lf 8855355995265201438784) (lf 7449485359) (lf 7449485359)) (node (lf 14564384967) (lf 5682263782215928414216) (lf 14564384967) (lf 14564384967)) (lf 3211569)) (node (node (lf 1204243) (lf 1080980466318344232) (lf 1204243) (lf 1204243)) (node (lf 1126004372998078618) (lf 1035951066443415642) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025179297) (lf 6125039689778361270292) (lf 123710025179297) (lf 123710025179297)) (lf 3375473)) (node (node (lf 121506572230797) (lf 102266795671606) (lf 121506572230797) (lf 121506572230797)) (node (lf 14295801989) (lf 1103486372243030036) (lf 14295801989) (lf 14295801989)) (node (lf 7449960495) (lf 122057199960106) (lf 7449960495) (lf 7449960495)) (lf 1138794)) (node (node (lf 55528088969251) (lf 126458870415456) (lf 55528088969251) (lf 55528088969251)) (node (lf 7449862223) (lf 138001058709546) (lf 7449862223) (lf 7449862223)) (lf 136905708437720) (lf 12482723864))) (node (node (node (lf 352267) (lf 8412670146501176623132) (lf 352267) (lf 352267)) (node (lf 91882494582086001678942224) (lf 9150539935839179931724) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12691900407449987481624) (lf 828759097586614280) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3227975)) (node (node (lf 117108525670533) (lf 112161729380396) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115691405495) (lf 1080990361923174502) (lf 106115691405495) (lf 106115691405495)) (node (lf 15504007331) (lf 122055723565076) (lf 15504007331) (lf 15504007331)) (lf 3539321)) (node (node (lf 10805829787) (lf 12482986042) (lf 10805829787) (lf 10805829787)) (node (lf 15503843527) (lf 1130512368456482842) (lf 15503843527) (lf 15503843527)) (node (lf 132507124990128) (lf 15973417070) (lf 132507124990128) (lf 132507124990128)) (lf 112156226453515)) (node (node (lf 127005875298467) (lf 837769593363054646) (lf 127005875298467) (lf 127005875298467)) (node (lf 16175079631) (lf 1130514568956166192) (lf 16175079631) (lf 16175079631)) (lf 210014103650366) (lf 963886874261880856)))) (node (node (node (node (lf 548883) (lf 10469310492) (lf 548883) (lf 548883)) (node (lf 94569476931722) (lf 8412724203990356328502) (lf 94569476931722) (lf 94569476931722)) (node (lf 14430134467) (lf 1130522266477199422) (lf 14430134467) (lf 14430134467)) (lf 3211535)) (node (node (lf 7527046286980976582794) (lf 13690830888) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 837769598262853778) (lf 1035944469373599828) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14832803997) (lf 7305604284502109274124) (lf 14832803997) (lf 14832803997)) (lf 3359067)) (node (node (lf 50029725442067) (lf 837764095804915756) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115221553312) (lf 1130525561388253192) (lf 106115221553312) (lf 106115221553312)) (node (lf 135805189808295) (lf 7969741127546529169444) (lf 135805189808295) (lf 135805189808295)) (lf 1138728)) (node (node (lf 87046201075363972919820304) (lf 123158993305676) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 58829979639883) (lf 1130496975964553252) (lf 58829979639883) (lf 58829979639883)) (lf 1728691) (lf 1080989262411497483))) (node (node (node (lf 1409359877) (lf 116558702215196) (lf 1409359877) (lf 1409359877)) (node (lf 130303739125925) (lf 954865381624414266) (lf 130303739125925) (lf 130303739125925)) (node (lf 9003002018649834406084) (lf 16845979722) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3178789)) (node (node (lf 3288473609) (lf 1080966172666970152) (lf 3288473609) (lf 3288473609)) (node (lf 136352328261814) (lf 1035945568885227606) (lf 136352328261814) (lf 136352328261814)) (node (lf 123160269275294) (lf 12349177868) (lf 123160269275294) (lf 123160269275294)) (lf 3457381)) (node (node (lf 18143888236557) (lf 8265105209906579554348) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042086981) (lf 1130525561656688652) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175177901) (lf 96768163708966) (lf 16175177901) (lf 16175177901)) (lf 14227767307)) (node (node (lf 2886000675) (lf 125358687682646) (lf 2886000675) (lf 2886000675)) (node (lf 13758980293) (lf 138001058676774) (lf 13758980293) (lf 13758980293)) (lf 16712130791) (lf 131948911853592))) (node (node (node (lf 73735) (lf 837755298638151708) (lf 73735) (lf 73735)) (node (lf 4228243495) (lf 963875879414054976) (lf 4228243495) (lf 4228243495)) (node (lf 9076798002144061571270) (lf 8191020976244990836744) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3424567)) (node (node (lf 12013707411) (lf 131948912263208) (lf 12013707411) (lf 12013707411)) (node (lf 532539) (lf 1117018059967332442) (lf 532539) (lf 532539)) (node (lf 15101272225) (lf 87970862596116) (lf 15101272225) (lf 15101272225)) (lf 3482023)) (node (node (lf 720662262378037388) (lf 117659958689846) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125907840311429) (lf 1103503964429336596) (lf 125907840311429) (lf 125907840311429)) (node (lf 131957436235982) (lf 130853695766576) (lf 131957436235982) (lf 131957436235982)) (lf 16644137080)) (node (node (lf 125905692565667) (lf 126459138850916) (lf 125905692565667) (lf 125905692565667)) (node (lf 1958095) (lf 1130514568553513002) (lf 1958095) (lf 1958095)) (lf 136905573990584) (lf 14362001432))) (node (node (node (lf 1400971) (lf 1008892084881145884) (lf 1400971) (lf 1400971)) (node (lf 132504104607917) (lf 9150548943038434689100) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101272279) (lf 972878683709308936) (lf 15101272279) (lf 15101272279)) (lf 3195211)) (node (node (lf 116558702747780) (lf 123156845821996) (lf 116558702747780) (lf 116558702747780)) (node (lf 105565935583414) (lf 1130480481410842632) (lf 105565935583414) (lf 105565935583414)) (node (lf 195719848542276) (lf 7969714100451206758426) (lf 195719848542276) (lf 195719848542276)) (lf 3359103)) (node (node (lf 1302683) (lf 12483117114) (lf 1302683) (lf 1302683)) (node (lf 1035945575865442498) (lf 16845586458) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 679987) (lf 122059347443786) (lf 679987) (lf 679987)) (lf 1080976068271767563)) (node (node (lf 15436529831) (lf 7822284278442500816950) (lf 15436529831) (lf 15436529831)) (node (lf 16175079629) (lf 16845766704) (lf 16175079629) (lf 16175079629)) (lf 3252619) (lf 116555346771992)))) (node (node (node (node (lf 1204357) (lf 6862963500321660567580) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 1080963973644107830) (lf 1417261) (lf 1417261)) (node (lf 48933972369477) (lf 1130534361105285182) (lf 48933972369477) (lf 48933972369477)) (lf 3326223)) (node (node (lf 1187979) (lf 15033172008) (lf 1187979) (lf 1187979)) (node (lf 1396180759832092722) (lf 8412724220483030745172) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 53332690034775) (lf 6125039685380314759180) (lf 53332690034775) (lf 53332690034775)) (lf 3490139)) (node (node (lf 85232590831888008332066826) (lf 864785693569187884) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033746499) (lf 1130484879725854732) (lf 5033746499) (lf 5033746499)) (node (lf 1108012517094375590) (lf 7969786163542802956324) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 11543863340)) (node (node (lf 123708011454623) (lf 131955086458956) (lf 123708011454623) (lf 123708011454623)) (node (lf 99740291233317385788735498) (lf 1130507971080994852) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2007253) (lf 85764591550488))) (node (node (node (lf 2483134469) (lf 125354795368476) (lf 2483134469) (lf 2483134469)) (node (lf 792728653582860428) (lf 8855464078357723643962) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9003002018649834291348) (lf 16443490398) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3227943)) (node (node (lf 11879456909) (lf 1008911876090232872) (lf 11879456909) (lf 11879456909)) (node (lf 1531963) (lf 1008923971389489238) (lf 1531963) (lf 1531963)) (node (lf 53332690018337) (lf 8781559983183671934988) (lf 53332690018337) (lf 53332690018337)) (lf 3424615)) (node (node (lf 2214830101) (lf 1080958476085837868) (lf 2214830101) (lf 2214830101)) (node (lf 14295802051) (lf 1130488178797658132) (lf 14295802051) (lf 14295802051)) (node (lf 1080994217999302828) (lf 111061815083046) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 737291)) (node (node (lf 15235063971) (lf 136353804124246) (lf 15235063971) (lf 15235063971)) (node (lf 14832738445) (lf 1130514568285077542) (lf 14832738445) (lf 14832738445)) (lf 16577781943) (lf 918828887084204056))) (node (node (node (lf 22541666230281) (lf 8265006121918684200988) (lf 22541666230281) (lf 22541666230281)) (node (lf 35737416605737) (lf 1026926275271098432) (lf 35737416605737) (lf 35737416605737)) (node (lf 48934106603545) (lf 828750301493461000) (lf 48934106603545) (lf 48934106603545)) (lf 3277119)) (node (node (lf 1728659) (lf 1117015860944044072) (lf 1728659) (lf 1728659)) (node (lf 532509) (lf 136347495776346) (lf 532509) (lf 532509)) (node (lf 7181475939) (lf 8191102047635353419796) (lf 7181475939) (lf 7181475939)) (lf 3424627)) (node (node (lf 990879889489035404) (lf 126456051843126) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12027664488512300269574) (lf 1103512760522489876) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1974385) (lf 999906881764573252) (lf 1974385) (lf 1974385)) (lf 102263910252602)) (node (node (lf 125355399856260) (lf 15435907174) (lf 125355399856260) (lf 125355399856260)) (node (lf 14966972615) (lf 16845717546) (lf 14966972615) (lf 14966972615)) (lf 2007277) (lf 15435874328))) (node (node (node (lf 80999653353768227677749252) (lf 8486529180390187106332) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131954281685164) (lf 8855464088253328293964) (lf 131954281685164) (lf 131954281685164)) (node (lf 16711885013) (lf 8191327221019652587528) (lf 16711885013) (lf 16711885013)) (lf 3490125)) (node (node (lf 12215107730) (lf 131952938975276) (lf 12215107730) (lf 12215107730)) (node (lf 1581121) (lf 1130491476527284232) (lf 1581121) (lf 1581121)) (node (lf 130307497435301) (lf 828752502127362080) (lf 130307497435301) (lf 130307497435301)) (lf 3473791)) (node (node (lf 1826975) (lf 116561118134336) (lf 1826975) (lf 1826975)) (node (lf 1777863) (lf 1130496975696117792) (lf 1777863) (lf 1777863)) (node (lf 2007267) (lf 130856782774366) (lf 2007267) (lf 2007267)) (lf 117654858416139)) (node (node (lf 26940786663433) (lf 8412580088802280210486) (lf 26940786663433) (lf 26940786663433)) (node (lf 1843345) (lf 134703731900490) (lf 1843345) (lf 1843345)) (lf 3482023) (lf 1008923970718318616)))) (node (node (node (node (lf 1335435) (lf 8264916049926136627228) (lf 1335435) (lf 1335435)) (node (lf 3020251173) (lf 8265006138411358617658) (lf 3020251173) (lf 3020251173)) (node (lf 1531272257522515988) (lf 1130522267014070342) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3522841)) (node (node (lf 1695883) (lf 16107044904) (lf 1695883) (lf 1695883)) (node (lf 12819308727) (lf 1026937270387376212) (lf 12819308727) (lf 12819308727)) (node (lf 6510338079) (lf 7969714092754625363980) (lf 6510338079) (lf 6510338079)) (lf 3375457)) (node (node (lf 102814874558611) (lf 8855355984270085161004) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624729795) (lf 1130494775330652172) (lf 13624729795) (lf 13624729795)) (node (lf 61030076604459) (lf 8191210142822503530532) (lf 61030076604459) (lf 61030076604459)) (lf 94567328989228)) (node (node (lf 864779649745649808) (lf 123159530176596) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 112163810721930) (lf 1103500666968145956) (lf 112163810721930) (lf 112163810721930)) (lf 8121147479) (lf 837755296490422296))) (node (node (node (lf 11074084997) (lf 136349911810076) (lf 11074084997) (lf 11074084997)) (node (lf 1062946280693858444) (lf 7896125303430559924288) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12618104422856315822162) (lf 16846274670) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3244331)) (node (node (lf 1187977) (lf 112157300195368) (lf 1187977) (lf 1187977)) (node (lf 34638576050203) (lf 9150611998930776129622) (lf 34638576050203) (lf 34638576050203)) (node (lf 193520556769312) (lf 7305604288900155785236) (lf 193520556769312) (lf 193520556769312)) (lf 3441003)) (node (node (lf 88521223397517) (lf 8855473077860397006892) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377182403) (lf 1130496974890811412) (lf 125908377182403) (lf 125908377182403)) (node (lf 7584211047) (lf 130853024677926) (lf 7584211047) (lf 7584211047)) (lf 15301640203)) (node (node (lf 12013887651) (lf 868442) (lf 12013887651) (lf 12013887651)) (node (lf 6375989323) (lf 16845684774) (lf 6375989323) (lf 6375989323)) (lf 25233924214) (lf 1026915279751708696))) (node (node (node (lf 9664798852) (lf 8486421093999130017820) (lf 9664798852) (lf 9664798852)) (node (lf 35737416572945) (lf 8855473088855513284672) (lf 35737416572945) (lf 35737416572945)) (node (lf 66526963769429) (lf 90169080578056) (lf 66526963769429) (lf 66526963769429)) (lf 3547567)) (node (node (lf 46731190542357) (lf 1117024657037197352) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362592315) (lf 8855473106447699329120) (lf 4362592315) (lf 4362592315)) (node (lf 15504023779) (lf 12349243412) (lf 15504023779) (lf 15504023779)) (lf 3424633)) (node (node (lf 6375612447) (lf 105565599039546) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821735768159698950) (lf 1130496975293464602) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 24696987696) (lf 13557497930) (lf 24696987696) (lf 24696987696)) (lf 1116994971498381370)) (node (node (lf 88858040197222780681601030) (lf 16643981418) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15101190349) (lf 1103489672657010736) (lf 15101190349) (lf 15101190349)) (lf 7449862207) (lf 102260621656088))) (node (node (node (lf 95118293082253) (lf 918828887084204072) (lf 95118293082253) (lf 95118293082253)) (node (lf 3959873587) (lf 1080976068272013388) (lf 3959873587) (lf 3959873587)) (node (lf 1558297154224275530) (lf 6124985642184786214924) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3473749)) (node (node (lf 117659959279762) (lf 7822239236948668891180) (lf 117659959279762) (lf 117659959279762)) (node (lf 1441187619047604256) (lf 1130496974085505032) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9003074083391570215076) (lf 909828290536620064) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 105557411430411)) (node (node (lf 35736342732825) (lf 125357211287616) (lf 35736342732825) (lf 35736342732825)) (node (lf 14564237449) (lf 1130507970812559392) (lf 14564237449) (lf 14564237449)) (lf 2023651) (lf 126453166162010)) (node (node (lf 1400875) (lf 8855355989767643299894) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 138003608961118) (lf 1728595) (lf 1728595)) (lf 3211529) (lf 123151745499160))))) (node (node (node (node (node (lf 548869) (lf 1080987063388209176) (lf 548869) (lf 548869)) (node (lf 90068884532267569981440010) (lf 1026920777310224438) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430150867) (lf 1130511271360757822) (lf 14430150867) (lf 14430150867)) (lf 3178765)) (node (node (lf 6346382602072256233604) (lf 12214255656) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12282388627) (lf 963886875604074580) (lf 12282388627) (lf 12282388627)) (node (lf 15101305037) (lf 6051225687487578062860) (lf 15101305037) (lf 15101305037)) (lf 3424599)) (node (node (lf 1261056276323049492) (lf 7084387488397454164012) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 106115624272048) (lf 1103489669972656136) (lf 106115624272048) (lf 106115624272048)) (node (lf 131407143526567) (lf 8191264183819008819232) (lf 131407143526567) (lf 131407143526567)) (lf 1026906486276390940)) (node (node (lf 53330676293657) (lf 116561923440716) (lf 53330676293657) (lf 53330676293657)) (node (lf 58829174317131) (lf 16845635616) (lf 58829174317131) (lf 58829174317131)) (lf 2056371) (lf 136348770959450))) (node (node (node (lf 873787397950750852) (lf 102265050841116) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 97318390292621) (lf 918836584605384762) (lf 97318390292621) (lf 97318390292621)) (node (lf 117112149942421) (lf 1103500669518282826) (lf 117112149942421) (lf 117112149942421)) (lf 3178785)) (node (node (lf 2214731789) (lf 102260621656104) (lf 2214731789) (lf 2214731789)) (node (lf 136902151184567) (lf 1117009263874359380) (lf 136902151184567) (lf 136902151184567)) (node (lf 123710025162911) (lf 93467883945996) (lf 123710025162911) (lf 123710025162911)) (lf 3375461)) (node (node (lf 837756402512576650) (lf 8855392013067104190508) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1613893) (lf 1103489670241091596) (lf 1613893) (lf 1613893)) (node (lf 1630361895557480490) (lf 93469628776486) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 13690830855)) (node (node (lf 1335331) (lf 136353669906516) (lf 1335331) (lf 1335331)) (node (lf 182524098199564) (lf 1130496976098770982) (lf 182524098199564) (lf 182524098199564)) (lf 7986798679) (lf 6040125464))) (node (node (node (lf 11074183301) (lf 7084387479601361141788) (lf 11074183301) (lf 11074183301)) (node (lf 3154468903) (lf 9150503900445091135552) (lf 3154468903) (lf 3154468903)) (node (lf 16577667287) (lf 5903624711100845686792) (lf 16577667287) (lf 16577667287)) (lf 3244337)) (node (node (lf 1812111379) (lf 1117009263874179112) (lf 1812111379) (lf 1812111379)) (node (lf 1126004372998013082) (lf 123152416637018) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101321377) (lf 828750302298767380) (lf 15101321377) (lf 15101321377)) (lf 3408241)) (node (node (lf 88521223348365) (lf 105565330604086) (lf 88521223348365) (lf 88521223348365)) (node (lf 15369543813) (lf 1130507970007253012) (lf 15369543813) (lf 15369543813)) (node (lf 132507192058063) (lf 12349472816) (lf 132507192058063) (lf 132507192058063)) (lf 16107044871)) (node (node (lf 55528357437477) (lf 15033253984) (lf 55528357437477) (lf 55528357437477)) (node (lf 1695947) (lf 1130507971483648042) (lf 1695947) (lf 1695947)) (lf 136905708437688) (lf 12885426200))) (node (node (node (lf 614411) (lf 963856088204754972) (lf 614411) (lf 614411)) (node (lf 91882494649641645491191824) (lf 8412679180088710447180) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 123709622509781) (lf 7969786148149640167432) (lf 123709622509781) (lf 123709622509781)) (lf 3293511)) (node (node (lf 85771907383428) (lf 116559775957036) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115691405471) (lf 1117019159479009382) (lf 106115691405471) (lf 106115691405471)) (node (lf 1035953273856082082) (lf 6051252716781923729434) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3187075)) (node (node (lf 1319071) (lf 123157785346106) (lf 1319071) (lf 1319071)) (node (lf 15503909063) (lf 1130514567479771162) (lf 15503909063) (lf 15503909063)) (node (lf 974947) (lf 111063962566726) (lf 974947) (lf 974947)) (lf 1008918473160097803)) (node (node (lf 12215181474) (lf 8855274924974350483510) (lf 12215181474) (lf 12215181474)) (node (lf 1843405) (lf 1130522265537675312) (lf 1843405) (lf 1843405)) (lf 3187075) (lf 1008922871206674456)))) (node (node (node (node (lf 548899) (lf 864776894657396764) (lf 548899) (lf 548899)) (node (lf 102266125508746) (lf 8486511180285328752694) (lf 102266125508746) (lf 102266125508746)) (node (lf 14430134419) (lf 1130525565012131902) (lf 14430134419) (lf 14430134419)) (lf 3244303)) (node (node (lf 7527046286980775231620) (lf 14227767336) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1499191) (lf 116555346821204) (lf 1499191) (lf 1499191)) (node (lf 14832738461) (lf 7453178237092054122508) (lf 14832738461) (lf 14832738461)) (lf 3391835)) (node (node (lf 50031738724379) (lf 8855274919476792344620) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 16442785800) (lf 1597507) (lf 1597507)) (node (lf 1108016365720846534) (lf 91270471270436) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 126453166161960)) (node (node (lf 87046201075363972919787536) (lf 125358016593996) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 58829979607107) (lf 1130500274499485732) (lf 58829979607107) (lf 58829979607107)) (lf 9224480056518695862450) (lf 126453166194790))) (node (node (node (lf 2483101701) (lf 117658213859356) (lf 2483101701) (lf 2483101701)) (node (lf 97318390243469) (lf 8486457139288823463994) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834406036) (lf 1130534361910591562) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3227941)) (node (node (lf 3288604689) (lf 1116994970222805032) (lf 3288604689) (lf 3288604689)) (node (lf 16644513974) (lf 1080981565830021206) (lf 16644513974) (lf 16644513974)) (node (lf 1008928926440472734) (lf 7453340366678639755276) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3506533)) (node (node (lf 15944730714125) (lf 9150548925446248644652) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042021381) (lf 16442818572) (lf 55531042021381) (lf 55531042021381)) (node (lf 15906676941) (lf 12349390886) (lf 15906676941) (lf 15906676941)) (lf 14228217940)) (node (node (lf 11208532131) (lf 126458199326806) (lf 11208532131) (lf 11208532131)) (node (lf 13758980237) (lf 1130507971215212582) (lf 13758980237) (lf 13758980237)) (lf 16712130775) (lf 136347495235608))) (node (node (node (lf 319495) (lf 8486340029205837201436) (lf 319495) (lf 319495)) (node (lf 7449468967) (lf 8265105220901695832128) (lf 7449468967) (lf 7449468967)) (node (lf 1777753) (lf 81372987424776) (lf 1777753) (lf 1777753)) (lf 3522871)) (node (node (lf 14161191059) (lf 136347495645224) (lf 14161191059) (lf 14161191059)) (node (lf 483373) (lf 126450951569498) (lf 483373) (lf 483373)) (node (lf 1013431976714764448) (lf 8781370836397368541204) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3506545)) (node (node (lf 990879889489084564) (lf 12214550582) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125908377182341) (lf 1130525562193559572) (lf 125908377182341) (lf 125908377182341)) (node (lf 16108085454) (lf 999903583229689918) (lf 16108085454) (lf 16108085454)) (lf 1008906378532012043)) (node (node (lf 125905692565637) (lf 15301689444) (lf 125905692565637) (lf 125905692565637)) (node (lf 13893198023) (lf 1130522265135022122) (lf 13893198023) (lf 13893198023)) (lf 2056379) (lf 737304))) (node (node (node (lf 1663115) (lf 1035913683048022044) (lf 1663115) (lf 1663115)) (node (lf 132503030833297) (lf 1008918473831350348) (lf 132503030833297) (lf 132503030833297)) (node (lf 136904298930391) (lf 12349145096) (lf 136904298930391) (lf 136904298930391)) (lf 3375437)) (node (node (lf 12282224787) (lf 125355869110316) (lf 12282224787) (lf 12282224787)) (node (lf 105565935583390) (lf 1130484879457419272) (lf 105565935583390) (lf 105565935583390)) (node (lf 195719848542244) (lf 7453250302382673575962) (lf 195719848542244) (lf 195719848542244)) (lf 3383707)) (node (node (lf 12819095707) (lf 131953878499386) (lf 12819095707) (lf 12819095707)) (node (lf 1630405) (lf 1130534358689366042) (lf 1630405) (lf 1630405)) (node (lf 1666396739890462770) (lf 130855440597066) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1117004867103031372)) (node (node (lf 126456052375714) (lf 7896071254737473241142) (lf 126456052375714) (lf 126456052375714)) (node (lf 15101173905) (lf 1130534360165761072) (lf 15101173905) (lf 15101173905)) (lf 3260675) (lf 1080980466318344216)))) (node (node (node (node (lf 1335429) (lf 7084324429206577840156) (lf 1335429) (lf 1335429)) (node (lf 26941055131685) (lf 7527136375461634375738) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933972369429) (lf 16443277380) (lf 48933972369429) (lf 48933972369429)) (lf 3195157)) (node (node (lf 1302673) (lf 15301640232) (lf 1302673) (lf 1302673)) (node (lf 101717107957927) (lf 8486511196778003169364) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510338139) (lf 828750301761896460) (lf 6510338139) (lf 6510338139)) (lf 3277151)) (node (node (lf 85232590957989897477251082) (lf 9150449846254446313516) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13624713411) (lf 1130488178260787212) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365720617126) (lf 96768029491236) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 837764092583575559)) (node (node (lf 106113677893777) (lf 136353133035596) (lf 106113677893777) (lf 106113677893777)) (node (lf 927853687049044106) (lf 1103489671851704356) (lf 927853687049044106) (lf 927853687049044106)) (lf 2023543) (lf 774704900767711256))) (node (node (node (lf 4630814725) (lf 126454307012636) (lf 4630814725) (lf 4630814725)) (node (lf 1062946280693907620) (lf 1035930175990972474) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1761367) (lf 16846143582) (lf 1761367) (lf 1761367)) (lf 3309863)) (node (node (lf 1187981) (lf 105560230330408) (lf 1187981) (lf 1187981)) (node (lf 4228341803) (lf 8855446079352376918102) (lf 4228341803) (lf 4228341803)) (node (lf 193520556818520) (lf 118756651761676) (lf 193520556818520) (lf 193520556818520)) (lf 3457383)) (node (node (lf 2214830093) (lf 8486511174787770613804) (lf 2214830093) (lf 2214830093)) (node (lf 15369543875) (lf 1130491477332590612) (lf 15369543875) (lf 15369543875)) (node (lf 1957999) (lf 8191327237512327004198) (lf 1957999) (lf 1957999)) (lf 1138778)) (node (node (lf 11476983971) (lf 15033172058) (lf 11476983971) (lf 11476983971)) (node (lf 8707854107422429315212) (lf 1103503965637296166) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16577650871) (lf 954857684640038936))) (node (node (node (lf 79790579942186610048679940) (lf 8412580074508629049372) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26941055115281) (lf 8855464081656258527296) (lf 26941055115281) (lf 26941055115281)) (node (lf 66526963769431) (lf 828752500516749320) (lf 66526963769431) (lf 66526963769431)) (lf 3309887)) (node (node (lf 12013756563) (lf 1080990361923141672) (lf 12013756563) (lf 12013756563)) (node (lf 368669) (lf 1026943867457142880) (lf 368669) (lf 368669)) (node (lf 6778806339) (lf 91269397528596) (lf 6778806339) (lf 6778806339)) (lf 3252619)) (node (node (lf 1302559) (lf 12214681654) (lf 1302559) (lf 1302559)) (node (lf 12027736546106338197510) (lf 1130534358286712852) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 24696987758) (lf 13154844740) (lf 24696987758) (lf 24696987758)) (lf 102261695397895)) (node (node (lf 125355869642884) (lf 131956831289446) (lf 125355869642884) (lf 125355869642884)) (node (lf 16040714439) (lf 1130534359763107882) (lf 16040714439) (lf 16040714439)) (lf 2007261) (lf 868376))) (node (node (node (lf 81000833945388945089052676) (lf 9150611967044938924060) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131953275011216) (lf 9150611993433217990732) (lf 131953275011216) (lf 131953275011216)) (node (lf 16711950553) (lf 122054918258696) (lf 16711950553) (lf 16711950553)) (lf 3375445)) (node (node (lf 14362591378) (lf 136350985551916) (lf 14362591378) (lf 14362591378)) (node (lf 4362592305) (lf 1103472077786349576) (lf 4362592305) (lf 4362592305)) (node (lf 1099008066820260036) (lf 8191093047033168429088) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3506559)) (node (node (lf 14966841503) (lf 117660629778496) (lf 14966841503) (lf 14966841503)) (node (lf 1630345) (lf 1103478676466827296) (lf 1630345) (lf 1630345)) (lf 2007251) (lf 1080981565829988363)) (node (node (lf 26940786647049) (lf 8486367065097252634678) (lf 26940786647049) (lf 26940786647049)) (node (lf 1974417) (lf 138002266783818) (lf 1974417) (lf 1974417)) (lf 3514795) (lf 1026938369496236056)))) (node (node (node (node (lf 1597579) (lf 8412490002516081475612) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 8486367067296275890234) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531270608053633044) (lf 1130525565549002822) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3195163)) (node (node (lf 1695903) (lf 16643981352) (lf 1695903) (lf 1695903)) (node (lf 12416639143) (lf 8855464092651374805076) (lf 12416639143) (lf 12416639143)) (node (lf 6376087639) (lf 828752500785184780) (lf 6376087639) (lf 6376087639)) (lf 3408225)) (node (node (lf 102815008776339) (lf 7896161321232462676012) (lf 102815008776339) (lf 102815008776339)) (node (lf 14161600707) (lf 1130496974353940492) (lf 14161600707) (lf 14161600707)) (node (lf 58830516477995) (lf 8191327236412815376420) (lf 58830516477995) (lf 58830516477995)) (lf 1116987274916986924)) (node (node (lf 1008894837821505680) (lf 125358553464916) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 113263322349706) (lf 1130525563267301412) (lf 113263322349706) (lf 113263322349706)) (lf 8121147447) (lf 1116978477548142616))) (node (node (node (lf 13221568645) (lf 7822239228152575868956) (lf 13221568645) (lf 13221568645)) (node (lf 3288719403) (lf 8265060184905422045248) (lf 3288719403) (lf 3288719403)) (node (lf 12618104422856315822150) (lf 5460866824533992112136) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 3260715)) (node (node (lf 11879587985) (lf 1080976068271767592) (lf 11879587985) (lf 11879587985)) (node (lf 105015911276715) (lf 1080981565830152278) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101321437) (lf 7969687075554907602964) (lf 15101321437) (lf 15101321437)) (lf 3457387)) (node (node (lf 121506840682651) (lf 1080958476085968940) (lf 121506840682651) (lf 121506840682651)) (node (lf 14295867589) (lf 1103478675661520916) (lf 14295867589) (lf 14295867589)) (node (lf 7584211023) (lf 96768432144426) (lf 7584211023) (lf 7584211023)) (lf 15435874315)) (node (node (lf 15235113123) (lf 16107044954) (lf 15235113123) (lf 15235113123)) (node (lf 7449731147) (lf 1130534359494672422) (lf 7449731147) (lf 7449731147)) (lf 206716307161176) (lf 1035922479140667416))) (node (node (node (lf 1138699) (lf 9150503880653881835548) (lf 1138699) (lf 1138699)) (node (lf 62126769446953) (lf 1080969471202246720) (lf 62126769446953) (lf 62126769446953)) (node (lf 53332287332377) (lf 828753600028393480) (lf 53332287332377) (lf 53332287332377)) (lf 3195205)) (node (node (lf 10182728842672787832836) (lf 100067101294636) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4362592311) (lf 1080989262411546724) (lf 4362592311) (lf 4362592311)) (node (lf 15369789635) (lf 7969849205141493235732) (lf 15369789635) (lf 15369789635)) (lf 3449251)) (node (node (lf 4228112411) (lf 112162668904506) (lf 4228112411) (lf 4228112411)) (node (lf 14430036163) (lf 1103478676064174106) (lf 14430036163) (lf 14430036163)) (node (lf 132507192107185) (lf 999917876880851032) (lf 132507192107185) (lf 132507192107185)) (lf 105559156588555)) (node (node (lf 88859811084653856798556166) (lf 136355548954736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16174932173) (lf 1130511270421233712) (lf 16174932173) (lf 16174932173)) (lf 210014640652382) (lf 954868679756480536))) (node (node (node (lf 95118293049477) (lf 954857684640038952) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691405347) (lf 1117004865827848268) (lf 3691405347) (lf 3691405347)) (node (lf 1558297154224275482) (lf 7305577262904345001996) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3490133)) (node (node (lf 18143619751945) (lf 8264961094718503436332) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115691389105) (lf 1130500272620437512) (lf 106115691389105) (lf 106115691389105)) (node (lf 1099008066820014244) (lf 972878685319921696) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 125353654517784)) (node (node (lf 53328528777241) (lf 126456722931776) (lf 53328528777241) (lf 53328528777241)) (node (lf 1777801) (lf 1130512368859136032) (lf 1777801) (lf 1777801)) (lf 2023635) (lf 7114276871)) (node (node (lf 58827831877675) (lf 8486457137089800208438) (lf 58827831877675) (lf 58827831877675)) (node (lf 5839167571) (lf 2007224) (lf 5839167571) (lf 5839167571)) (lf 3227913) (lf 7114276888))))))
set_option maxRecDepth 524288 in
private def p29896 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11c0218125024e05940aa4ee98ba2173c109823a9dcf38745b64ee58076366a771c03b1b653a3e03480b5045e3a3a31cc6cd0c713b8636186109dbf025c7044edd862a0d5276dc3cd1db315842a74ed7880211846f64ed59b7e12e2769c5990b793b46378868f8dd61a3a767c4b91b7e16fa36ec6df0db93b3630980928d131a2435286f68cf31bac33c4ecb84262f1a764c5cf14420b8416e89f89d8f06641854ec584d215542a44ec38b4612642f14ec19d32302a75fcc0b077e305275ec03100b538760b68e1c9cbf02cc72f46ed8dde1bb46f446178c2e1ba42fe4b9390f6094c52e8e351725380604b80b91c012e4e5d681f103ea2e4c5818ebb807a3aa26c8cd9115e13aae1e685529d470f340504e0f80763aa259bc3c1077a3a8a59ac0cb1c612c5e04b809b1c1d2c5659b8b35162a04ac58b4b35826604b459a4b37966e2d640978b189c3f05cc70f4e3d812638f431d4e959d563a5458f4eb987860ee474c83770be13ade5e68daf17953ad66ca8c289d670e6c74c83a1005601da758c1ad0a06078a757c04f1c3607842818bca9d5b07c40fa8af89d57088c10d8b8c9d5302f402e46298c5217fe36b85fe9d4f14745da4ea5877e0f0c751cbb51b5e2eca750c50318453a7e06084cd03453a7605680a90cce2bb274dc09f05e53a660378daf07360ebc5944a5b815e02b457a48b994b614f445c4e9787ce068a74ac21716353a4e5da85031835182637486089c2b38541324e91816e3a3e02180868bdb05cc7458bd102c2019c02785ed012602b41bb8afc8bdb013c2e7860f0bda18d40f0828f05e5399e73386349d1b06641864e8b87aa39ca6d4cbb5161639e40568da89d130564096809300ee182c37386069d0f01a401c80869ccb173c29d8a369c4b174c01c803b02a5199e1e38e248be30efc1e18c1a8bcf18c431b85e70be217ec3338e649d0b183c0494e659cca016a741c09306ae183c740c6d70cc939fe115820e9cfb013c0288bb29cf7069c1094e79835a077a73bc503062a0d72712c0691c4939d628183569ce7112c2584e71877e0f0c5f28daf17c539be28e831508f60e52735cdaf183d297652e85cf1cd60c3415182ec9cdb2d946d78b669cd7173c0b48e529cd323640ff88ac84cf099c0494b3b80ba00ec01e8b3a8c8b01d413186090dd21912704c03b00b929762e7829b1c1122e652f854114b922de45b853b1171399e36b860e9ca3160c2bd8e5084cf184c13386498be21922732c00706ad398e031806516b939862a088f09cbf01a40a38e0e9cbb0a6c0f34e5b8d86188272cc1731ca5395e2e781b7042539562e782ff05360bb2729c2a305e538b671686309ca30d942874e4f84c6369c0ee4e4d8dce18c2725ce3506193926374861e9c8f05cc1774e458ba2173c11c823d1c8301b47204e43847a39060d882129c7f1b9c3304e3d8dd2183271dc1690b9e0c0c1774e13815e384a700c5cf1c01384e0c480931c26189a091c06b02453846708812d00d22cca71cc5cf05e538de04b82729c6b05cc2e7829d05e538ce058805c9c6305bc6fb4e2f819203d2716c6e70bf538ae07d8377089938a62e78e2780da083a712c3af0735368e0378da29c4700e402e4e218de21aee37586ba9c3f0a7407a41d78c6e024c2f8861283a7074c00b81d69c3b173c70cc06b1c31386e0d681dc9c3303440934e1784c6385604986431c271b9c3054e11825204ac0968b571666383e02080869c1b0f041de8e0b984a36bc6174df39be6173c704c17305e5381e2e78e05812e0bca701c1af03cd1b2e0d781e88beb17d43654e0181760c341774dff8b3217846fecd7f0b7537ee00c802503a137e62e985850ae60d0c2164df78b9e37d603581269b0316646c04df3853a300a6f8c44f0b7d37be04f82ee8c9f165419f848b085917e62fc864e837306e40dd858e8b8b164423a85c49bdb10742fbc67f0b7e17dc3714deb82fe12e26f4c5990bc5379e2d88591054e17226f2c5990b7d378e0da80269bc316942f1464b8dde192a6efc4b71bbb19e4375869e9bb7100c23f4dd9880210726ebc3ff1b8d37562d7859108e2171236ac6d50add19ee36f867a9ba70304186461b8bee186a6e8c6770d1b1bbc346464d8b2217122f9c5f30c9a0a526e7c6770d071bbc3414dcd8b9e0b141638289041909c613880a09b97008401184e69b9306fc1064dc78b56116421e4dc58bbe155c37686ef0d89370e2dd8dc1896e36fe36e86df0d4136f62c984f70bb210b26ddc3ff083536e60d981b1059136de1648db580da06c41064db3817601726d8c0cd01cd0e5e18e83969b5f01bc1e7831d073d36b606480e69b57039c01081d49b5309946d3c6310dce190a164c5cf0591369604e8026836b06cc0da858e9b470f441cf4da18b5e12a20cec0b902ce06726cfc3d90141172e2d685ca9b3b059c0cf4d9b817201720d2cd951b2106860d280970341173623b85cc9b3316442e6439780de0f3c1cb4d978996176a6c8cb0b08f62c32255c06f062e3642254c4ab013e12a26cac16b098e364e1e584ac9b230eb41e383969b1f123c2ed420b836e082a6c6c38b0a49362e2de84ef1b131b6c354c6eb0d51361e24385da9b0b0e2c2414d8387c20fd40504d818b7a17846bfc6d91afb1bbc3764d7b8b3e16fa6bcc4090816009a0f7c1b703dd35de24a840308f9) (ReplayFast.packedGroup 6 0x96412d809f0a9e387415d8ef5116e3c12133c1790576027c5b0854f14ba0c2c77a85cf04ce208c5118a5f03fe2f5c5e38b938bba2e4a411cef50b9e0bec12a8e69178d099e15d8ef5013e2d842a78a5d1cda05e41858e1d02ae01342e985d104ce0bec5f88b6300e204b40a882391045099e73185cf04ce288c52f85431e0a30525f8c09f05f630545f883bf07863b025f8c2fb1c3a0aec77a8e6302ae013470a8ba383ee2fc25b0c5d116c215922f8c5f1184a0eec6174b6197462d847598217057605d45cf8b5917f93ace15d8ba31dea2e4e0ba8bd096c30aec77a8bd50ba20aec77a8b930472199c04f85530a162e8c2aa8e1d1cc6055c026823f16c205dc7068eb305f62d945b383bb04cd2d8615d809f0aa6142c70e8ef51cc6055c0268b61183e30a41dd8e149d6708fc2e882bb1dea2e4c11c8667174615540bc8e1d1cc6055c02685cf0616383417d82bd04ce286c510838d18592e4e15d8ba302f23bd470e85cf17260c2c7068b6d120e2f52706c175181d241e17d82bd120d2e8e15d809f01362e8c1e283bd078238347928552974715545d14bf197e22e525d1ce1d05763bd47318157009a2d840b98e6d01262e8c30586e70c863c5c5f8cb5917e139b67908243178d2e8e0498e150c161b9c3218f17178e085c5ca4b6185762e8c6008b59853e380a15dcbbd0576059c0ba809b009a173c7598b59170602ac7658f3f17d20bec79d81a7035a084c5e84b5996c2027c15d85530a02059c70e8157013601342e78ecb1e222d640558e6d1e56084c01281a7073e075c0338b669e57398c5ae81ad03ad39b61de83c11cd93c467658b61013e0aec2a985010a9e059c0ab804d00c63cac79c8f4103ae0ef41e08f109e8302b42b08b789e73026c2e781a7035a3ce2795c0631d963acc5b0809f0576154c280854f02ae026c02685830af6173c055851506a636bc79581a7001606b41098eb7077a11ec049860d0c1e1ba436b861f0c6a046417081e09e5715540eb81df077a18c437385610c863c5c5f24ecb857607d479f8bec9d6705cc6094e75877a0f046058e6b9b5e30225b0c09f0576153c0b98b61049a09042b08bda96c3027c15d854f02e62ebc121856117550aee0b982bb117322e41278251175d22e65df824d18290aee7a2816702e605d470e8157013601342e782bb177e2dbc5c48c151872383403180930c161b9c2fd88b917ae084c0d88ba503e63d0245cce1d16de018c0ab804d1c1a024c30686e90c76187c04f809701360af40d68201042a38440898117000611ec617839b07423a243338b3285773d140b981751c3a0aec5dc8c0f16d222e45e882bd16c20efc1e18e419cd630a25b0c8b917a206b470e8b6900c6055c04f809b009a024c306860f0dd21b5c31d8665040e14746148daf073e307c1878e74917338745b4806302ae027c04d804d0b9e084c01281b1073e2e7c61481f3005e0efc7a542bb9e8a05cc79582bb11723acc7658b6103ea07cc7204ecb82e617747654b61878a055c02680630126182c373864302e6075c2ee809b0b9e2f1c5ed820f042a14f413248b982e638742ee8b62857705cc0b38f2b06160f1470e815700ca0aec5ad8b6316b22d840d681f505f622e2795cf2b1dcd3d2e0498f498c161b9c2fd805a9e57059c0b98f2b0bba2df2795c3c51e8a055c026806301260aec30586e70c0e05cc2ee80630136173c5e3820f1dfe08547958b249d6717745d74bb18bba2f1a15dc3c51e8a055c02680630126183c36b86650c161b9c303816702e6027c04d82bb1b5e0e6c1cf83a1061e0c5c3338f4917623d2c594812d1d652ec60318bb1163a00c409680769e97013473a4f49809a2dcc73a8b7e8577173c2ee82bb18153d0e2e78f4316f93d1e28e8a329e8b059c0b981751c3a173c05580ad014a2d645be8b8317122de458c8eff0cce2dd47a1cb81057a147423d8a3283af075c0ef42bb88f6147415d8a329e8300bc02d4f3f813e3b6279ec51d178d22e6127804d015a024c305860f0dce1b5c321863504d2077c2aa85390a0222e279dc241013e154c2a785010aaa077c6d382689e73084c5ba46d38dd61b4c2b74f37842a08024f0c2df13c13cd62e789f105c2286a799c1f517d93cc602681f3005e015a797c2bd05c5191e2ff86469d97026c2e781a7035a3b2a795c02b1e553cb628085529e5704b403a4f2997ae18a45d24f27809a0162792c50b18360fa41cd4f2380ca01840338b1f0cce2f32790c249047e2f6a78fc09f07760efc60f8c391e3b142c2a94f1b8a3a30a278cc25117ad3c5e17d8268971b3bd47018b8c974707dc5d14f158a0207a2789c3c51c19399e73381e093c3173c16e89e09e232e046d78b7e9e1f1b0c32a4f0d8c260804320c69b0c8139062e78b8f1c822f0a782cf0516dd18a60d886289e170e7c5cd4f098cca0d52783c175088603da782c2bd17ad195e0af80630cad3c0e0ea8f01836208e2334c0c91c3d196632c86689dff01a42e78227041d195e17181130cae1a6c3114efd808608ac77dc1b103a13be618282b29def2f0c15e8bda9deb01b472b46298b9e01b41128210831318a40c44e5d835e3972779c403092a11fa778c40108353bbe03282009ddb173c166896c9dd73b4c0fcc1f90c721b82770cee1012539462a38e509bef37dc0658154824f01ac2e985cf002a)) (q (ReplayFast.packedGroup 6 0x2c6c18a802b021b043403a4f2d84a2018c0af804d0126183c36b866502ae2f345d38f2d1e6f3a2c5e54f2d82ae013418a8f2b8a060d7421b8f29879612c273fc655040e055c73f8f259d1617c273fcbd700da395c5df82d91172057c031804d0126182c37385fb1e362fbc0fa806d009a173c02d802b005e2ccc73f8ba49e37183c36b863517ae01b472b8bbf05b222e40ab804d0b9e3ca40f981a9042607740108edd851e03d2103c15f00c601341ec8f1b1dea3c742a78bcb162e3b7433286d70c1e024c12182069e37055c61b8f1f1e363a2c58bce29162e2f2a714c353077638a278fc243049a2eaa78dc157186e0f640af8063009a024c30786d70cca18d476e8e8b1e5a01342e78bb317962f8c0368f17842607d40d381de9dbb055c1ec84b1086e013476e83531c532c5c5e64c3787b23b62133c26700c6057c61b4267814a099a61bcc39049636bc60f83c300de0134049860b0dce181c78b8be90cce0f1c5d18b2c97ef2ee461c85830af6173c60f8519173f140c51b461380c6055c02685cf00da395c7148bb904260bcc1778215049e069c0d8828f05ea2e7c0f981dd0c6e18c434d86e70c26190c049826302b22fa471d8b828cab195461b438997ee01d41c4810d821a004232acf1b0ca92e8e10d8ba29e3701bc0ab83c707363c661f580a097472e8c5fb4bad9c6a2eb278ac06f1e293c5e03781571e2b0f1c788c0c301413c2e7298bc6982b37cc60a4e559c6a2f1260cc04d177e2fbc60c81f51d792fde01580788cab395423d8c2f0caa2f341258f1302c2018c0268bf7012602ac0568b8117ca38ec2ee8c0a97ef395423d8c2f0caa2f3412581570b9e183c36b86351d96302c17982ef051e2fdc1518bb49d97177461746559caa11ec6178f1302c2018c32a80ad014a2f9477f8b2a8cab01342e7806d1cae084c5da81b1049e19525fbc04d1c3607d45fb82ff17c93b262ff863c9cd30f4c7344e559caa30da6d3c1f504d2369c70d4e5588f6055c1e6854f1caa30b238cc157079a153c2b08c031d9202845f285d10b9e01a4595823904361c62764cbe5179a0b642e885cf018202dc5c0830b1d832cac11c89078436241a601c5d10b9e01b41078213014206c46014eb3886e03da72ac06f1caa0e6a737c3cd0b0615ec2e782f30aa60a8c28a4e6980de0e6c2a78e5587e20282601c0b704792ff62e7806d042600941e9839e962f0f342c1857b00da395c45bc5150aa519565cd809303e600bc7a4415782ae3b9a15dc54f1e3a15845f1415782ce055a133c6671659081e2b08bc282af055c05680ab05762de41038e5516f5081e0ab80ab014a2c6433382bb1dea2dd41038b891e8605d45c1420782ae02ac04f8f410a9d055e773816702ad081615e811882af05d415d8ef502ae22dc04f8655162e37cc12582671caa2f120abc8b70576099c32a8c03040a387477a8e6302ae013404981730c1a1ba4336863b0c3e398c0ab8207022e04540068bf1057a302460a8daf072a302a103c157012e026c0948bf117fa081c6048b7d1b5e04ac0968c0b168e2c9428e804107260e8404442078b9e0af41038a331b5e38462ee8f1a97fb2e2460a8e11057a085408c800b04012fc65e38b9397a217745eb46158c2a024a102c16704092d8661c847b1c1508160ba820496933bd45e58f1d14bd2c5e58b82490496302478e8c14962f3bd45e38bcb1e3a2d8252fceb7077e2f5a511cb611445081e0948b7f025604b45a48b291d1e2c5c5c98b98840b0aec133865518063bd452f8e1d1cc6055c026817317e20af41248093040a1834374861f0c7622dc089800b040e2ff460f8c391b5e3c6a5fec65517f9300e04f8ed91e26307c78f8822840b04a415d8ef50caa297c0b98bf104920af470e8e6302ae0134049860d0dd218ec45b8c03183e30e45c18daf025604b46148b4f165a147458b82150409300e5f88bfd88f617747054bf19812303c6d7847b1815297e75b847b17a1195632a8ee694472f1c1258c148cab195451188b71c3a0aec77a8e6302ae01340b98e0d178e305412580930c1a1ba43368a5f1cde302a52fce1d05763bd47318a2302ae013432a88b7182a2f1c1258093013e026c52f839e97470e841cd4b9383563cda32ac2bb1dea22dc32a8b9317ad2e362ee8bd08cab22dc7738e1d05763bd47318a2302ae01345b080930c1a1ba431d82bd171a080410a8654971b22dc15d8353034e160c2bd850f03d1195645b8ee7057a387415d8ef51cc6288c0ab804d16c2024c30886c30caa0d4c13380970b0615ec28781ed04e60a3c17a82e2970f2cac599847b072b14741ca4b6184923c6252fc60f0dae19941878025009a3c541ab4a23916e0f0c1e08175187122de79f826691471474103820500160b5c089438f84920af4006800f02320e3c103426797da059c1338b86904736bc61442678576297413382fb1825099e5b082bb013e153c52e81790616099c4118ef51cda38742e885cf114622dc5b78bd7120e08dc0d782bb03ce0a7c60148b79c3a0aec77a8e6302ae027c04d804d0a7e385c0fb88b703ce2e347648025035e147478548b79c3a0aec77a8e6302ae013429f80930c221b0c32a828f05c62db415e829f1789228e70e82bb1dea398c0ab804d182a14fc5d18e169047027c2a7825b04b2208c45b8c149047096412d85cf1146) (ReplayFast.packedGroup 6 0x3d1c61442058c1e1b5c332860d0dd219b430f80771dea01640318157009a099c25884371e2a0d541c4800d0409099e02c806318722f441338c2917670c541ca43898c1e1b5c3328ef507122f325ccc1170232002c7954b7f82be058460746138c262f425bdc1570b9e0bbc17f8e3b16f501de0ab80770b9e0bbc17f8c008393399c049418b848e386a03bc05902ae062c061807707723b6475f877d1cd501de0c580c300b2055c0e48c0f07963b643be80768393062c061805902ae05840e48ed9182a1df46048daf1653302c050882380da3cf43c1477d982a2ebc2c1857b06a6140c28c877d014107260c58baf00c601341e383c9079a302c60488b9182a0c542818e828317055c0c581c9186e0e3e745835b8772055c25685f103c701bc5d941c983923c4c61c83c3077e208c5f941c987723b620c5c15f00c601340f183cb186e22e4049860f0dae19941ad81c90c5a078c1e5815f00c601340ab8c371172024c30786d70cca0d6c0e4860b0dce189c2fd84ad096636542618e8b16fe3074082818b1e6204a40968b991d1e2ca21adc157096210dc026835b1e81078e0f18ed91cf6057c031804d03c63b6445c809300b2173c73783531b5e0e3c7a282bd1c2228ca7a2c1571e8717747a78bd0871f057c031804d01261834374866d0c76187c02c85cf1e36382c06182bd035a0e3c1c88755022e08041d08073025208540468b329cdf22e402c81570b0615ec2e7851917e63d0c2818acf14620af42ee853b17a239bc5684f438c1a1ba431d861f02be01640318f4283c70f3445c81e307922fca0f1c5830af60d4c28c81e31cf72ee42ee8bbe83c7057c031804d0126183c36b8635013a01642e78f450a0628c415e82e10bba2f4473d81e29e8b057c031804d01261834374863b0c3e01647a1cf1b057a06b4792cf2b022d3c2e03680a0873701bc1cd4e93809a024c30586e70bf6016c00281d69cdf173c036820f181b09bc0504bf3983e17746124655974e3bfc58e435b86a60d541ad830f062a0e7c7498c2e81472c9477f8bc680b3055c32a8059014602ac0528f4500d204361e580a080b3016432a8157021a3a2c71a8bf28cc3055c2e782ef1b2a392a086c0590caa055c08680779d16302202cc65502ae3c942588437095a0434031804d00ee19847378c1514ba0f0c5ed8c0d021609140ac81050126182c30786e70dae17ec3328059000e0d52737c35302ae04347378c128cc301dc1a98f25021a1954031804d0b0615ec2e78661182a14641e181c91e9a199436b860f012605640888e7f1b2a2dcc28181f5115130362618c0c8cc30d4c79283d4821736545be407786a619540ab8f2509620434031804d0b9e01dc78a8d951db230542f8810b04963c2404986611ca6302a784c5cf02b2394c5be4661862a10dc026860f0dae3c22085cef50b9e3c2a03bc3531e4a043432a806302ae01341ea8c1507863d440e486650dae183c049815900ee365478a8b8080ef04341a98f2507aa30541e1806302ae3d4402686550392199436b860f0126042c08881590cc21b9c30381090ba6173c1c18f43116e01c40158077071621446ca815083930f0c1a98157096210dc02681c9061e0c541cf8e9306b50e7e037839e9ea3092c1278ba71e9f01b478841c98786072246bc8d70a822362732c5cf1cca28e27a6c245049e2eaa7a4ce8b16fd043632a810d015602947a280690146055c79280a09e8b365458c4f4386a6160c2bd85cf07aa14646ca8b8117122dcc28e8b9e9cff36545bc48b79b2a2dd477f8b1891472f5c77f8b3287ab160c2bd88b6870b187c31d88a2821b04340378e7f0ca90436086865502ae0f5479b8c230caa04341ea8157077212b415e85cf070a0e34515875907de028279fc2fb14413cde15e835307761c642f843d5821a09240af865500c6055c02680930c1a1ba430f863b1e6e0f544518c239d16306a1eacf370caa0f547a08f3f1e3a308a7a0c1571e713cfe32a815707aa12b4086824900c6057c31681ad1e723cfc79983f30a913cce02685011e66075a79fc3d502ae3b6479cce8b18490f561ea83d918493cde086824900c6057c02680930c1e1b5c332860d0dd20af432a81571e4a12c421b83550c76187c031800d001e044c795c2d704013c961e5865491470af4124815f00c6228a086c655021a3c5e0378e7f87a2055c2568bb387ce0e6a086c65502ae081c7928e7f04a2057c32a806302ae0134049860f0dae19940868ef5179a3cdc1c4c315079607260ab804d1e55043673f825102be1954796810d071219540af8063039218b60ab8e8b17650726128804d012601b40ab85cf041e084c10a81a7036207241ea8c028393182c373862d17c62e640fa802f03910e26036825100c6057c02680930c1e1b5c31a85cf06a60e245da8e931e2e2f921c4c063009a024c1c4862917553cae258843706a918a6036860b0dce17ec02685cf042606c45c5802f03ee016a1c4c315009a024c30786d70cca055c795410d80da018c02680930caa055c2e786291dfe083c1098215034e043458d838918352c6e1ea8f108713183437485e90c161b9c3038063009a2e64594802f07110436031804d0126183437485e90c161b9c3038b1b005e3ce45da8b1d062a043279cc04d0a0607cc0eb4b1b8c1a1ba42f4860b0dce181c031804d1736))) (q (q (ReplayFast.packedGroup 6 0x2f0a001c07700b200a4001800d1be6297415d8159000e014e02680530b0615ec2e788a7119615040ff851d0a7623246d48daf0a31056603b8003001a297415d8df3005201640ab85830af605646018ba703ea232c2a088c90a320d4c2f68eb682b3000c03b800d14ba0aec6f98063009a0f2c0ac809302c2184a0acc1570006173c179828f05de0bd40148077001a297415d8e550c5201340fa8204801b000c0ab85cf05e6003408bc29b180100365de8029001a08fc0ab80030b9e0bcc14782ef05ea01340fa8e1b0c621b9c32182690aaa042e1e6854e801b055c03b83cd18062f52001c02900ee01640318157009a042c0018ef51cda024c30686e90c3e18ec33681590392075c08b8c15181236bc60588230a3a0e541c9800d001e0e8408a82030252085410d8b25016e023208bcb991cda042c03185cf057a28cc3aa8119022e002c06381290402085410d82171d3218b42ee851d18460e220ebc1c902b2042c031804d005201dc0018ef51cda024c30686e90cda182c373860700b2075c60a8bb3181601bc33383c717462c920ebc1c902b2042c031804d005201dc0018ef51cda024c30786d70cca1834374866d0c76187c02c81570b9e0af451987550232045c006800b018e04a410082150436085c0eb862d0bba1504133835d086e12c2316cb5716662e940238ad083af173c02c82bd0eaa018c04c83cb078e099c5c385dd010e2d5c0238ba4839305640018ef500b2055c5eb8bc7178a07245cc81d7096238420ebcbd700b2307470841c980063bd45e3815917ae042c031804d005201dc73680930c1a1ba43368059053e278479a830b1b2a177413341598216018c026802900ee000c77a8e6d01261834374863b0c3e0564609805900c6055c2e782bd0eaa0464005820104360f3405080b71661056677a8bd48007042c014805900c601340ac88b90126183430786e90dae187c31d866d0c6a1e0c00181c9181230546d78c0b072a0c4c1b78c06839301640fe8b991172042c03185cf057a28cc08c800b0402086c74c81c91d4e2efa0e4c10b00c6016415e8119018a055c02681f51dba386a001c7830216018c02681591172024c30586e70bf600a45a4878302b2000c5df862d0bba2ee2001c7830216018c02681591172024c30586e70c8600a402c81f503ae01b40e480030b9e150429e8a3305ba09a2001c02903ea018c02680930c161b9c2fd80031c15075e3c1815900b22f5c75b83831e5a38420e4c06d0126182c37386430b9e07240eb828f034e2784108821504c51e0e0858063009a056445c80930c1e1b5c31a860d0dd218ec30f860b0dce17ec01483530f0628c415e8baf182a07d42818e78946315ec2c1851900ee016403185cf14661d5408c81171462002c06381290a8208045ab8c19042a086c0248b3315a302dc04347838af605642c183530a3222e4085802900b2018c02685cf0f062ebc5e38c1503ea01b42818acf03ae069c29d8211042a38523c1c1590216018c02688b9012600a43c18629174d1e0e02c81590af6160c1a985190216018c02688b90126183c36b86350c161b9c32180290b9e07d4568806d0f06155470a8269042a2784108828f034e07723c1c57b0b060d4c28c80590f0630f2568c3530b9e2f5c757850305c228c23c1c50316362b420acc10b005201dc031804d1652056479080930c161b9c2fd8783169330245d781f506de3af4603478380c60134049860d0dd218ec30f83cd005201dc02c85cf057a1d5408c8117001604a410082150436085c5a4804d0126183c36b86350c161b9c32181f51c363ccc16f8ec482b30f3403b815702b2300c5e3415982160f34014807704861e0a085c15f02b2042c5bf4b49963a3a445c54b2986a60f341ea402980ee2fb2003c1f51759000e02d8063009a024c30686e90cda187c02c8029000e000c002802b072204545948b33074204a410a808e9653018c02680930c1e1b5c31a805903ea385c0ee828f13c11e0e3c1815718052c6e29d8ace95a72f6c5f785dd17d11e0e031804d0126183c36b86350c1a1ba430f860b0dce190c2fd8059174e2f1c0fa8e9300b6140400180050a9204640ee855505b609a22f8cad30a822b4215dc8b91e9a37ca102c09d0b9e084c10781a7042a393a03bc05902ae094c03b8ef5040a0ee42f88b4905762c6c60a80c30142150c3c14b1b9e2601640ab85cf07120af41ad8755163517c61dc83531e2a3b642f8420580ee055c102815f1e1238ec6ca8b7e840b01dc0ab85cf1ca6081403b8ef504a601640ab8b9905762ca461b8e6718492ca660a80c31e2a2ca2733c5cf1cd530965d88bd697330f2c1e68b99184a38462ee8388984b0f246044b99879a0f24612420580ee055c2e78e5300ee3bd402c806302ae01345cc8ed91446024c30686e90cda399c1028063009a01dc77a8b991db2288c049805902ae173c7088e6b857a1d547884b9980ee3bd4031804d17320f3451180931cd60f2c6074e6b8c1a1ba433683cd00ee3bd41e58266973301dc77a805900c6055c02683cd1446024c30686e90cda2e64733cbc7182a3c545d98c0a9733018c02680930c1a1ba431d861f00b2384415e8b989c23177478d4c379dea01640ab85cf071212c47a08f15183a0af451987550a3a2c6c60d4c1d88962f2a1c4c5cf183e2f4461c8daf057a) (ReplayFast.packedGroup 6 0x2a44848717121a11ec1c68bb9012606b478642058006173c6c8820515d9186615e80c11b2a000c2e885cf0b0a2bfc5f4847b0eaa024411b8b8f1212087c59180390116397c1bd837f0c9e2d045ef8be7083228b202acd951e3e057c0018afd17862e9c5e8804f077a11ec1ea800315fa36545e880c100c62c7c05480930c221b0c34b8055033e12cc26684a3179e10e41bb8bca8be30f3400385cf061617c45d38bab16e60af417d8a2114360e2c23d8a1717720f9c25645f1800e0c2c1e68f1f0a9212b425980330be20af430c81c90006173c57a82fb1442286c1c583e7142d186600385491e3e0c2c1e684ad096600cc309c00303922bfa2f8c00303922bf2019c04f02be018c2e985d10b9e08e40a88607057a06b401985f10c262c6410d80a9121a08041c68e3c8c27184c15e85f10ba617442e782fb14420e2c50b837b076d184e00185cf15ea241c5764033857a013c03180030b9e2bfc5bc8b23017a029c096881510a2213410f838b071a3a240198b3a8c0f057c0318bc3163e2dd409680a905f6063442c88530c560e3477045ed8c22024a2a4c0070616081c0e485d30ba2173c11c81510a920af42f685f108f62e0c4838b2c8be3173c50d890905f6086c58c45ed8b9e2de45918be9025a11ec426454997862c7c5ba8bd1025a0bec23d8852840f000c2e78afd15fe2bd46c882bd040d150e28a854887ab00e46cd4393842a3a1c72f8129169e031c089438f8ba208e42e78b23165a11ec4848e95012300f46cd40079dce001c0018b0506ee02421c4c03d1b65099e01c8db2800f3b6c048800702ea0ddc08b40a38b9e2e4c15e80a307121774426838f1711028e2e7847b16c22e0c596851d025a2142048c00704ce302c5d7809f07aa305460485030af6160c28c85d302ce38345be847b012214745e380a31dfe04b40a8886e84cf001c133809f07aa0d6e61781750bba30a2133c007013e0f5404d85cf02ea045c133835b17e1001e1c98003160a001c03685cf06b70d6c1094393800e01b41c98395818604321c9cedb0b9e001c0368213022e0d6e05d8052822f000c58981118bba2c32029c01700b9001e2c1857b0b9e014c0038ee702be2dfc6058baf178e3054745851d0a3230240488503022228da003c35b16c6045c003435b96fe045e745811684d3000c1bb8b0480a7014c76d8ee704d20d6c1bb81e2871f04b4599438780aa06721adc57b0b0614640f180bb0b9e0d6c6058baf181230543be85030a3a28dc08788791c4a01721adc57b0b06146415e835b176a306c61785030bba399461483f309590d6e15e857b0b0614642e78c3d0a3a28dc7508bbc84cf0af4133851d0bba2fda133c267187109a60298edb07960f241348c0b05773b2c614426984d2303c61c82bd0a3a2fda134c47b04ce024428e8c1484cf177461e41e38006160c2bd85cf15f62c145858b13057a14745198d911d1614645cf8b0880ab38946cd400b8c76187c23d8003160a0af40058f2480a73b6c0298d9517e1014e5e68edb17ae0efc5d3804f00062bf405d80531cc62dd40f180550126029c7118b1e80ab2f5c1df8ba7009e183c36b866517e23a2c2588bcb086e0c5402a835c83c72f5c1e58bb117a1072601c8e3280a7014c1248247175d014e0298bc682b30804005c00b035a04645da847b1771055e3618618822f0f641ea407797ca2f0c28e8bee80b33c847368bc28007000c773405597ae140c5d34053849a2e9a014ce3f0bf5001e0b18e1d16d1000e00180ad17da001c00180ab16f5001e00180ad0156001c03b805302ae01640038f1500523054605851d119601640018053000e00a460a81571e2a302c28e80550ffd02465d78c150b0615ec28c8c090a062b3a014c5cf00b200a4029c003015a001c055805300ef39fc56940538006029400380ab114622dc05180531dea2e32029c003014a195405588b7000e228c0ab8f4300b2001c2c1857b079214645f98503159e14ec1f185f0800f0f3476c8003015a055c2e78059000e2f6c014c2bd114e000c02c85cf00aa1f72001c05902ae01dc00183b9012200a408b8df314ba07241e18ea51806297c0fa8052822f00a400183b900ee055c2e782ef05e6153c17a828f0aaa05647348117012219840f18267166e2ee2133c04d1b4d078e5f283bd17d105660ab800d1cd22f341de866117a100a6001807700b2173c0ac80291e2607240f182bd1466150c61c8d9506162e24103c2fb1435078e00180291e263afc6078daf06b500a60ac80030772055c0148f1d1cd2078c60483bb1815078e1dc854f02ae39a402c85cf057a1c645198755070e02841f88a268053000c1dc815703c600a473a8c0f1ce63022014c1e30052056403b805902ae173c15e82071b2a0c2c50d82fb1e91081e10385cf00b2056415e8029177207d44534207800600a459b81f502b20af42e78059114d078e014815900060ee40ab83bb0782081c6078c0b03c612b2103c00307820eec03b8059057a081c78b8f36840f07f42e885cf1852199c11c8b2d040b086c48441d793c23cd20acc00300ee01640ab81591e2607240eb83c3077e0e3c72041d7982a2f5c61c806d1cae36545df830b171207d417d88b2839339c45f74159800601dc0ab800d178e056475b8383077a081c5e84159878238a478b8bd0801b0ee460140079806)) (q (ReplayFast.packedGroup 6 0x17440064033801601dc1c38077000e002c05c8033060e017400b811080ef024c15e80330016001c77a80030ba2173c57f8077010e028c4538a1b04aa24245818b59046d028e00181a4810f001c1838111002e3bd405180b300d2000c57f85d10b9e04440d78af9046e085c04389090322367c6c84111853e079a051c00315fe174411c8d950409024e00580071dea00cc0018afd01722f345e185d30ba2024402e8237007600e4712803f167a2c7c74a8bc900b30edc09783a3103100ce00580071dea174405f8edb00ee0036048800d017e09dc02c803280ef000c5898d950221016600b801303d2394402ac1670141014e0128350806702fc02e400b9826014c18580071dea000c0058b0b1702072402a400b800e014c1858077006604541858ef500b22f5c1bb8ef517862dd417d85dd17a20f2c05783bf02be398c5e580510126182c3738627014601a40c6800a81470efc731815f17862dd405780510126183c36b8665062a0bec2ee8bd10ba6054458f8607025a12cc42c84a90a8210dc1ae4033800e014c185807702be3bd402c8e6300660f342a985010146045615e8ea90ba617442e7803b0072389401f8b15076e2134428838b1091028e5e18b75162e2f2c05780a280ef3bd400185cf15fa2bfc57a8207057a01dc17d83d91442286c2a7838b07d2285a029cedb00a6001c2c1857b014e0ddc28781e9003a05d41ca40a780062c42051c051062a3a0a029c0071dea398c0018b7f00a62c146058bc716fa303c05d83bd08f63b6c60a8a230a3a1dfc1348c09176619b4374860d0126029c7118b2480a7014c6148edb1d95014e0038edb022e02ec77a85d30b0615ec133815101460d4c287805303d100ce1eb8f1c801b388c11d400796da001c609400b82ea12b2003c00d1b2a002c15d8033001a002c0038003022a04642ee8b0d017201b42e78091035a017208acf1f02be018c0018b1317de2efc61c80b9009e3c4c23d81d701220a3c5d28167033a06a40f881a30252077425986370d36188c34c8115094603147594033801a002c0038f1f02be018c00182f500662c2c5da8be5185202440278f13173607c40d381c9165500ce003800d001604640ac803307aa04460018110834f088c0548e1682b3056417a8f1f02be018c0018b131872024478981a703922cca0d3cba50152088c0d3415980da000c2e78aff017202440ac81ad802e00e4774821082b3000c02e8afe823304640b3800c8233001c005800d02b206b400682010016001c2e78bf103c60af428e811914650806003800d02b2002c1c68bf0835b000c2e885cf16262f5c7828c39012211ec11b8ba5042e24220acc61917850036005800d06b600340ba8158834f2efc5d2804f03e2385a0acc1ad0a910036003800b1e3e057c0318003001a2c2c5da8be5185e2e0402782fb015e05640368ecb185200cc03883cb095a063431586c30c223ae4049415997ca2e0417d800316160c2c5e68055057a01a4058810d02b10036003800b001a069c0d680330402000c0e48af4840301b478f815f00c6000c17d80af04022efc57d8ea5079612b40c6862b0d8618440498e8b1cf9080605782fb00da057c031804f04020efc049860b0dce189c10783cb031a12b2107c15f00c602bc02783bf0126183c36b866500060f2c25884371d1639dc5844201809e02bc17d806d02be018c0018b13079612b40c6862b0d86184404983bb1e71063625980b10072063409483e7011106b6003800b0066072408b41a78c2600ce03685d10b9e390c107400d800e0c2c005800d0a9201dc019806901620432019c00700160c2c00685d30ba2173c11c8151034e06b42a4800706163c7c1e584ad096600ca0d3c5d10472173c5ba8b1f05f604b440b82cf108d01de00185cf16262bf457a851d057a3cfa006cf1f0b9e01dc5d58bc31dee2fbc3ab8a210bba0b7c1c28be90dd218cc7458eb117c5002e00581670019002e2e88007001601b42e7820f042606c411e800d01663a8a006c007001601b42e782130362069c2c1857b001a027c2a982570402000c57d8af514b63ab402782fb1e75095e00185830af6080457f400d8ba201b42e7820f042606c411e8017042a003478f815f00c6095c719800315f62bd452d8ead009e0bec70b425780062bfc0588ea2801730b40058167001605d42a4420186ee14520d6cb73120e2c72005c0071e3e057c031800300162c2c5da8bcd009e06b415e825707aa2f345f285d10b9e08e4595821b01522424100863b0dd2183404984a11d69095e5e682bd00062c2c5f2830b17020bec0ac83d9095a160c2bd837707e6150a0acc5cf1436174c614849f092e286450e846d099d01565e68be50ba2173c760400b800e17c46ca80550c320e341ea800a8233186415e80c11b2a3c7c0af806308f62ee402781190dd21834319865102b2024c12b838f04ba0b7c70d438f857a03042e78a2107163a5c50b425786fe365478f815f0af6161417a8f2f051e38aa0accd9507760ddc60f411980c6187c31d839302b1002e15e8d95000e3c7c0af80630006173c57d8d91161a013c0d683bd00161ba430686330ca2024c08c81d714360a3c12e8e1a82330af40af80630b9e0bd4797828f01ea031408c86210d8618fc1008257114d0e3615e80071e3e057c03185d10b9e08e4102838f0436) (ReplayFast.packedGroup 6 0x5401945498a921b22391c1db1a5d1c5638a8722974b3504656821b1a8d2e8e06e8b68973f071c27941a588e206925cdc5ad034d1c561678714973335f42f04b95886a106a5c9c0690036004c03580eb02a52e3e1c58d76971b01a4009806d003a075411d4b8b80d201b411c82350a621b925c4c47303ad2d3e034806d04da2d3a5c3c5d904712dd6034806b16e92e0e24284670ef92e06661812d18f52df61708d8096f7071c5bcc4d509dd2dd6244819902a12dce1c5847c8e0b1c1437d80dd0e5d0a562d5829496d30ffc22a841c96c716ac22a80dd087a373c20e4b618716149a2f7c0690036004c03585ef02992d662ec815096af19fc11d4b4f8a5a08e2372c013003a07522f9c5f30de517e62fc86e4969310d43718d7a968f125c23f4b4180d201ac2ec81510126054a59ec01b013603d20d2c5af03492cee2e486f2966f025413b4b33825e3272598c1b703d12cb6022808a837b06f40df858e9657163c0df82c896531254592c68f0d3e12e2591c065047e3b3258fc0c307f52c7605f830504e52c6e12681631d092c6602080b5044e022a58bc5a10bc12c560b480a082d705ac0504b1383620842376c6ed0db12c4626a8d8a961b100423f4b0b9b1216f2584c35f004d13c626a84f0960b1564581c5f50dc12bfe33d86bc95fb3b4423f4afb8552069230bc04701d5038620c8f270c2e038257cc4e315eb16d42c74203847e06ac10b820281fb05b406880fc95e30b041084aef8a462bb616c81fd03112b4e25086f70d2610c429d852115a3159c2ef4acf8466297e05a808a94bb0b9452dc283031128c6247808502a928b6314830c944f35f42ef4a2389a613ba510c3ff08a2107250ec39d0d4d28661ff8a189437126476184b909ee1bda50cc4511d86107433d86f2942f03fc63849e1890a075a076c5b1034d03a6076801501d124ae29d85e0920f15ec2ed48c984ae0c9c20d48b98b12095a45bc0b707f522ce27688a38a921af2375c6eb075121e62c185da90df02dc04548598c9a15f41614853885a0ea2428c4970971212633c86a909da15ac20d484787fe19e420d48238b26176a40bc343102b101c0f147dd8932115c25c4783868608023bfc4310a4d1df6203825c8eaf0d2410247198d761c5e36385568a4b14ec29246ef83320c22375c3bf0cdd1ba634f84b68dcf0d0c6de46df89c2009a36bc49709011b5636d85be8da3061c25e46cd864e13b2361c4e109be009a35fc1550d7305e425e46b784da0c2a35ac0670d6301841d346ad80ce019434d46ab9de61a9634886a38dba16fa34dc4d50a4d1a6620084828d2f01a405980a08d2b00540e8468b808a0222343c357005300a402d410d82d60304086467f8b26075233ac48902a919ce2438121002a0222338c039011119b62b0866b879a1532332c533076d19860b680f480af0bec0ad80568cbf00bc02d465d89ce163a32ac48b0ca316542ed464580d2054a1dac48d0bb50c860e4814c863f0c8418f858e82930ed40a480888c8706a47988e2d03b918fe0b980a08c77011c6d6463782ea03d231ace1f002a01722b1c5630bb508c611885da8c6714ac2ed463185de0bc4317c283059118b6296823a8c570b9c050462982ee0e52313c469080e193a312c31106a9188e0b98ea28c430f642a8461f8916097230ec0b702960ed404446198b22176a309cdb903a1062e716818a8c2300f402e460f87920db21d9c0b70766022a18dc31b004d1836060819e8c173b2402d431986360c642c7460789ee12da2f8c24103e217a22f7c0eb091a05422f4c0a9006a088c2f445eb8b6e0a922f4c0610c89179e02885e68b9b011c6d54003800636422e5c5910b99016e026805a8227018c08941dd809e077203cc06100f1080e032820286b301441ac435780a20d5a1aac05106a9077e02781de83c3013c0f0439180ce0e422e4c6df0da9171e36f86b48adf1b7c34345498dbe1aaa2a1c6eb0ce113fe3758624870b1b5c1c244fd8dae18ba27dc6e70cd513e632e861c89ef1a9435144a18d4a1a5221ac6a50cfd10ce352867488631b3435f442f8d9a1ada216c6cd0ce50f5636686ac870f1bbc1c343bf8dde1ae21cec6ef0d610e66361869687271b0c345438f8d8618aa1aec6e906b90e36374865e870f1b442b740118bde00421c2c5eb00210d762f4801080af02ac02680568317013c0c5435b8b5a1712165c06d1b910b1e2c885ca858b011c6d8408f80d2023a045c06901150b0e2c984f8857701bc1cc426980de0e72109c06d04250836036820c841701b4105421180da0842133c5cf058909762ca842e811301a4044408d80d2023212bc59309ed083e2c984fe840f164c27d42058b2613f2100c5950869078e2ca843083af165421641ad8b2a10ca0d3c5910b8d06962c885c8833b173c165418d8b9e0b1a0c4c5cf058504860358120824b01ac092400d80da00320acc5ad0c9904660018b0c822f000c585411580062bfa088c00315f502be0018aee8147000c57840578312015a049c1671c5d021e12180af05f6098a03bc4cd034101d624c892a80b301840548223006a01d2019c02306a100362e782128017000c58140079c3a3b9c0198007001600345ed8003160a02e477a8bc71816174c2e8809100ba2e5411b803b0072389401f8217168e2c9402c8c06801b000c58280b91dea)))) (q (q (q (ReplayFast.packedGroup 6 0x3d5e06182729e9f0b547a74f5585060b941334f5385ae23ca7a8c2d311e53d3e16b88e2999f010c0444cc18a8225fa642ccc1199e04b46424f4d90560b544b94f499dce0aea7a3cba704ad3d1629b85649e870cb46dd4f41831205bc0904f3f89160eb41e381d708120e7a79ec30500ba002a79dc5b30a313ce62458f378b2a2f3279ac0e3004d3cce24f847c9e630f1c1cf4f2f813e0bc2796c53b093e33aa555c49915551a8e2cc86a29e5700841094edd813e3b72792c2cd12c93c86166896a9e3f259c166897a9e3b185c6fa81529e371af436e85bc9e2f16242874f1593be3adc4e54f138a76155a788c5a505be17823bfc9d30efe272a786c023003203aa784c5cf10453c1625086f70bbd3bfe1688830883f107c21ac4350d5d3bde5eb84829dd30e7c773c325062e095a770c1bf03620b0a76ec213004a0e7a757c99b1d5e268a76dc83705aa25fa76cceb1169b2d343794ed78b66143a766c5890afa1132765c34117693b2622e84971d423b1634786e89d8305b406881209d7f0b7c4ab4ebd864e2ed275cc83d05aa261275bcb6f13811dfe3bf8ea09d6b1b6c2e04aff95fe1072759c2d90212099a753c4dd1d4d3ac62d0853d0bbd3abe4d28b6f13393aa6511855903e21412550caa115493a9e2d6850e954314f45504aa38a7615045514a83892e12645414be3804616442e785af17c60a0c07a4ea58a7638aa750c401175d3a66013828b1d2f103c2c74e9588021a646e8841a9567127c5594e9390921b6a748c49718793a3e02581d49d170b544194e898d1a1a72743c0dd1dad39fe00c81d48eff13543bf86928bef17dc2104e7d84d608f273dc961059a25d26dfcdbf0b811bb637685be9cf314ec6754e77893212e273ac4350dc63792739c53b1bfd39c641d82d5130539be76189b09cdb10c437a85e09cd70d345aac1cf04092d3636e8ed2968b2d345a285dd16a939a629e8b169ccf05940504e6590660b544bd48a3914613ba731c5991b15397e4be8e5785aa20d272ac82d1ca70b544ba4e4f90720b544c04e43830e1e62720c1b7042538f61ba85129c770abc1844e3392de0b4441d47e588ae1f92716c82d05a22582715c54113ad38a60cf830a9c4725a41688834971338545c44e1b88ba11444da4e1585aa0b344134e0b859a22225fec2ab17f12f264b68bbd85a220e25c4c82905a225725abc5d516ad2c6e0278b1a80f3162c1334035806a01e25b7c53b17792d9e2ca8bc896c70ffc5b14673891219ca5b2c48517112d760b380f696b70b7c6f0466181a219820a4c0b302910496031806716ce36bc5b2806516ba3bd45ad8bfd16de160c2bd8e0a8247173c09280230246027c1cf816f000d1876020861c9c23136c29340058a060012706c58d0591382e28185190e7d37f6160830a8eeb019c3ba8d770f011ce6129830a8e6314943608433074d1ca614182a48d63019c0308dfd0e521ac4349842d074d1ac639a8e0b0e721ac439684730bb2018c033848309020ff4201849313c2207c39884cf06de2ecc0494dfd9c160f9c39c46b180c6019c34c8693086237f403180670d321a4c21686b09c171cd403180671c161a4c36b4e0b885a10c435a8dfd8e5214bc39e86ad0e8537ce23481d69b9f075c6e4c57f0c9936f60e38a229b63008400a81d49b5b06bc0f54dab8b1614526d4c55d1b4f2c0c2e044bb82f212ea1acc31106b1023605b808c8bcf085c04343d387a61532002c0050bcd367e1ec8d9182ee12b2676cd5d1aca14746a04c6985ae23da599cc69166633b240fc48504b9206e2da84dd0a1d19c605886709033206440f832d103535a62c783191a2713940134ceb8b3237f42ef4c9d85920bca64cc1b7041932460688e1e991b203440981c7106930e62448c3898f705cc1784a9b88aa116422d8a9a979f166c2698bcf0b7931c624581ac964704f404446419dde19045914c69826604ac648465b89ee196a319c4870c65319e12b8c638b1206b2628c48b080e06b2623cb030aad01e61118078988b1b842e04c4383520772620c53d05be2c5a61fc59d0b7d190e0f98642987b1bb47694c398a5a176a1c3c5bb070e1b62607c4dd0585145e6078c628a27145c2be8512986f30dc675812f193130de099812b191930be2cc85de87230c541c846878d0e311c61f812d18891a1e3438c43025e3142343c13302563102002c00f000a1a1a616c52904ad30a6199838d0bf9309626984ec984709b41864c1f8b620a9c0d34c1d8a62176a323c1f103e6319a132c64704c9306e69d8d690a0635d260cc4b70a6e289e513869c982b181c2f14c138bbe181e30386f6981f07c46344c039806371a605c1f503e6344a604c531041d301e26e851498071a0c34e45e78bce077a5fbc21317e70a0c1334bf181d6039c5f7c48d03ad2fb604f809903452fa604c855297cf0c5c15d4be58372079a5f1c40d17bf0c942c74bdb802e039a5ebc4310d252f563e9883501ba267a5e8c0f7003602825e7c6db0d5213b25e6c5cf0bb52f2e2cd85ba9793101c2db858e8c1f183c1c04bc788ea193a5e2c4d509d92f0e0b48f0a977b125c5de856b0ad22efe2908e210bbd2ef624b8ad3175d2ee62ec8151029e01040454bb589ba095a5d9c5b708992ec626a88b30a412ebe24b847c975b14e426d8520975714cc0428238974f0cdc1a380268067) (ReplayFast.packedGroup 6 0x4245a48b471de2128419386f71f463e3c4c8472f8d7e1cbc4c3838b092e3d8c7578fa30a5240b41a3833702123f9480586d70312128416c86f71bd123264d187451fae100422e8ec513b612dc76c869f0d3a275433c868f1afa137420e8ef111922d1c6f480db064e176408482d9040e2b3c0a94ec588ba40b40848ec5168d38367df86bf1be22e54808845d1c1a162c7c08327185a3e6a7c0cef11ede19dc1c58f809c1b1afc7df90111c1a3e6e7fa8f919fb23dba706c529203a04245a386910cf63bc47b7832707163e8c7c84df18d7e267420089c7131a0e2c7c2902f2002272429d8fff2062405470682d91f3637c44e28d9f2051383639d8dcc9be316644e38f9b0bc227143798df11c1940c608d811d01e93ffe4e38f5514ba04240fe8fff17ae1492817c9c7131a1cec81681091ffe1a4c21684311eb227141c2c3851f4540b6294901d1ece0a241458ba6a04716cc8114eefa016297231ec45f0f810e1619383a4835706ac1c2863d1ddd40ae26e8206a0530d9c76b4e0da02a0d9c2d98515089a326470650278a52303a812c529041d408e1b385149cb7044c72d80109b6f40546db8fad040a005c2ec9021829e054c059808aa03f10046c2501da02a36dc1614af58b26137457a501b87163b225a3c401168d36be6d7844c869b16942f04081891e14bc00c8081069a3cc280cc2591f99405e14481889fd301ac27084df1fd140562c584e11f59404e0758ffaa023239c807c2d312e928167618de1140940360358ff0a0173b8410650099fca0622803c06b003a3eb235fc3430d7d401639d8fe8a00714a42c985cf181e16cc0da8fe89faf125c4de4e8987163a226e7c4951fae12dc1c586a10ade373a7e4c2d311bd373e4d887d712ae373c2018dc69edf3dbc4724f3589b614e42914f098b3e16744a64e89896e3a242404efb91d20b4c4bb4dcf937a12544d846bf8d7e12346e74e6f8932125c4d446bf891a3f4c35f80e51f9239ba5c7c9b3132a26fc5c789da9cdf3c247df86bf1e2a3cb477d82d91cdd3bee0728267031201ac79a8efaa00326dc4d5898d138e27247e2c38b1f893f262c582891f913ff644582d310f53cb675b87d108b626aa737cf151e5a379436c8d7d1cde39cc76189b29feb23d416989829df73bec1034eb788c6115c3e646bf9f7e12340d6858d1ffa3adc08486be9d6f3eb40a78153002e065c04546bf9e123ff42468201035a16241fe844f1f7e095c10386bf1fea3adc2278de49feb26dc4d5898d138e27247ff838b093e2b4a35fc6db0dc61a3c27b8fff1fea0b6456786be9fff26dc4c68d85138d3ff62468201035a16347df8f091ff6042478a83fd089e3fcc75a4ffb9fc2099c7fcc169029d3fde05a82769feb1b646be86db0d1e39bc7fa8ec313513fd67798d8513113ade4ef89dd1382265c1c58eb69e2b27744e0899707163c52796c9b71356271c4e58f2d13913fce3478ff305a626044b98d8512f13fce47988e51b0a23aa7f8c267031a01b47f24fef8f8211644974fed80d601b40c64feb812a026c0d185ee9fd33f940138fe7823a3eb27f2c2890516009a322c06b0c893f8e0d181508133026413b4fe1829e054c05981a29fbf0e2c7eb4f319e620eda7eec53b185d3f6e2c985cf051213842c74df3880e12346f94fd987162dba6e7c4751b9d3f5e24a8ec51aed35a62d98d68962f136c2a08aef162d3dfe2b482d90a4611fc0fe8f7e9fab126422b8607185d3f4e2038df2959f010c0458acf1fa3065c1854a4d89322932211c57f0846193279ac48d0b12138426f8f3503593d9e12b8f67041d3f3e24f8c2e9f9b2c147694fcb8a7a155a784c48d0a523c227e4c1d1040d3b2e2978eca9f8f14bc1a482569f8b100c24f8ad308f9311e29d8c471da53f0e24f85de890704242414f3388063cca7e0c28304ce046c08e80f69f7f164c2e7852f1b1d35a62e78027051235a27dec4991bd53eee348856f1b8d3ee62b786909f6f14ac30c4f539ea620e27d4c5cf1f512aae24b8aaa9f6b371c3ed4f879f0e26127d9c5b509ca163a7d8c49f092e2ae27d7cc99031122ce26a88b31eb13eb610682c89f5714b45e64f398a563ce27d4c28316cd37c636e8df098d331a441e4fa7864e2c2a7d2cd890b753e8e2948bb49f43071c44a4f9f8d7a171c2824f9d892e1a4437986d71d673acc6f44f9b8a823d647108b169f3316442e782830b62163a7b1c99b133a268424b8f5e9b8337046f2419d8506067278bcf1708992c2e5858bc49ebf3d647108f8e972b3d8c47946af972a1aba7a7cf4f1ebd3e5e4bf82d311e13e562e78d8e9f270b6452d4f919f063e1475084971d9212844ec86f71f1d3e167c2897a9f1f15042d085de9f1b0cb44244f8b880213542cc8ea1092e1a4434984a10b9210c437b827b0d362bb46f44f89838e362a7c3c2d311ed3e1616988ec9f0725e416988ea9f031a347504f7f821206327bec5710aea143a7bdc3e91ef30f1c1cd4f7791ce0b5c4164f7583fa1a6a7b9c28314ba0b942d882a719320a927b8c2d710493dbe16989729edb12642ef4f6b85ae20d21cec39d0db13da622e89c48dbf083c161834d0dbd3d9e2c58db69ecb16bc3264f6385a62602340c2d311dd13e634084f9020d3d862a089d89ebf204c16988289ebb11dc3264f5b8b3616f25efc32317bd3d6626d85410a41)) (q (ReplayFast.packedGroup 6 0x115c35545c988d21df2148c38b1f39037e06f807513963f0414882830af209ec03a89dd12b613542d289c10802125c2e486910d7a1bcc23e8d490716277c295899685230cac7e0807513ba01d404084d505223d540848a5d03fa27043bf8b4707161a4c4cb84310a4614ec1f489de8523135403a808112b627042d28401092e1c440848b471c3609fc348869309420b642e484310dee06241488b170e56177c0fe8c9913b2277c29b877f0716265c2958575176e112c79d4711892e135416481fd0efe055c1c589df07d2265a195c075161a23da140c40d15f109fe24b8b471da237820abc53b0e56388429140df80ea02044e9401188ba23ac47987130e22238c46f840109aa167c6bd86db0dc619e436984f71de2107413f828106560cbc00881570da2037a622c2d312f12c36169807513091a961ea8c4484431a94586421d84421b1c35486bb16f208747fd4d899b121702320c23f0c813e067d08fb89c3726d44e0895b1c360ffc7c04fc180ea269a7dcc5bb1b1336245bc4f8588c2114c3fa452b8a563e527c0c5ab092a3e126adc38b1ab513c67c084f09f6f07f42934faf88063e167dc847e89472e6436243998bda0e6425140759baa01d257fc2831f5e1ca203acaff00e93dfe2d18403093e2bf42f14f3387163cca7b9c0211fcd01d603a8f849e0b04240a740759baa01d457fcf7315fd39b61c5898895ff03f407c802105163eb2577c6a1096d2b4647a81c71139228e2288f428bcb123c7db44139ff638842f243fd95a2148a03acf9100ea3e0c6ea83fd1ede125c1698b951df60e2c7af8d7711e2128434781590dee1a7c2278ec305f212e21fec973172a3bec26a838b0b46100c6bb86910d2612842e484310dee09ec2938aed1d85041e06d8106837f15a423f407581023dd424785cf1f6e01d44c185cf091e3edc16988f480eb2bbc4798aef15fe228c24780750b5e1644736853b09aa125c20987b111be061c22f8283097206fc34f810907f939b631388e69a93125c26a853b0bca3dfc2ef4aff91d62bbe16988a2949b097c2ac48a391c62604247807512f2125c45184d50a76104c4a3828315de0882209c4010826125c2d2872b0de21a3c3698b4704f604246a448a38c4e25d2110c4d50ab2086411088a31ff50ff63478b0c837f401c73682c91656036c0fe83fd15fe3fea03ac1bf0212173c2478fb7149a3fd4169807511d63f044744a4d930629344bc8efb172a168c779853b1e093f062d18ef309421bdc5ad8ec30bbe0b6429d8fc1120540a62d1853b144f289c25c5001892e12645574075892e01d257dc5a30b4a25320dfc1bf0b020a0c1458afa9f7f125c24c87f2949b125c5264afb9f7e2bea736c14f1cda3f827dfcfeb091e11d47df8f631cdb05a46e644119cda3fea0dfcfad059206fc2088f99004203e27fdc4d50a4510462478ffb1f5a00940108411084a3722595c5cf16563eb27f9c1c70f413fa626d85a90a7214160ed85049f7f123c74f8f629a9335247d64fb99f7210f278cc3db1e313eee5eb85209f2302047bac68112f919f61c5832d1de23a5433e810908623dd416441a5855206927c0c68d0d4d3d9e18f836c9c1b005c0108e0c90a7214c3494f63829e054402080ea9e37095c02581d09d5f371c3d84dcf9b8e1f1a355c59d0d5536de2cd8f1b1759304e12f8da89807035407c4b8f980612da35fc09f07f5184e1b0850e81eb14f480c40818102271c7b3808101ea26f435f899313462e547b98dd50fae26c422f8dce810302044db8f67010203d435f899b0e6e184c4df902d1baa04244d4845107fe1a247f98f7301f91a2634f8f628c2714ec7c18f731baa253c3e78e6f0b4a117c60940818d12184c040852f0682095c27084df2009184e34480f51f0a3dcc6ea861320011a267df80f51b6e1afc6ea86891ee6184c75746899cde3dcc2008689171e184e07e86128d132dbc1c589490f92262439586891b8d2e3e3ec89b312b23eec5c74db79b6e3d9e1a080810a5e3d9c7f482569b6f03d435f90111b6e16042c58f911fea1934616844f064e3e026dbcdb708a2375477d4db7892e3e046db83270de23e3c7c88f971f463fd280ec3d10735405612c855ca02710342c7500b84b236a2801c53b1f993ffe084901e9b6f100433c868f083610745a3832701b604246db4f9b8d7635f458b4eaf930e266c4d1838b1d5d19ee348867b1de13d8e24c84b69e2b126475846cf89ee1b3a777d021008a054a76cc3271de13b1629d8f1085370a6c0c44e0d81d640826f8c2f104cd352600b802120252f2e1a382068c2740542948f670586012c3094b498a963522577c6c70d8a1aec6be85df0bca159c577472b8a7616942ef42bb87a20aea1c2c53b04b63f3207ac6bf070a266c4db89c11f0611744de872b137e14ec7ea89a9159e26ec26e85b306ce145476b8c990a9e2974818809f05920a2c07a4acf9f962c0c5e5472b88ba1cdc4de85291dde253c39589bb1f460c9c1a3833720163f940c482d91af61b6c36c86791afa106c76183fd200626a2395c5990a82136c44985bf03b61b842178504870b1cac4ee8fbf132e0e2c4e586bf134e3c5424b8ea11ebe1a4c4ec842d0709232616989468e5f1374814472b9f7e1afc6f88e0d11921cbc395901b08ba265424b8e788e5714a4777901b08ba1cac4a4902d092e) (ReplayFast.packedGroup 6 0x149a369c5b10c9913c62788d848a4f0e0c29343fd812e0bc21f7c4d50a410e1e1f98010843b08741fe85990b761b6c4d1815710920cb44c9421d80220fcc00883ef043a09ec1fe873703321b4c20084d50b320e1a33ec40107fe2aba10ec01107e60fbc008819907fa1cdc10e86ff0cfa0f9c472421d8e6e00440cc86d30cfa08743a1c3e713291b4e36989be8e6f1cdc62389268e83005c07586748e6f08744d246ff926a1b4e739867705b21ce21f7cb9520220fbc141827b07fa1bfc26a82d311d6237c20086d28dff40441f7828304f60ff44bc840109aa251c369c59f070d0fbe5ca86d320221bfc475867d07de239237fc2d30da6404446489788da73fd41fe86d30dfe3d4238bcaed1ff51bfe73982f70ced1b4e4c0821d11c51a962da85108cef14ec5828de48b7f0c9c5e743fd80220fcc1fe85790a3f004424485cf02ae16fa28dc2a9034d0ff61fe8dd513ba0ff40ab8dd50a3e146a2dfc5350bb5146e1fe81571baa004424485cf154e2994549838b08da0fcc1f085350736309c2ed44d78d521c5a237c5af08de19321fec15709ae146c28f8ac114fe2b541ff832d093e106c33b868d08fe04241fe451f932e19f44e0451b82ae269c26bc0110912173c30c83f30a69104e2d88f5c87fb00442448e0d1f590fbe1f6801087bb168c39585de859716b47ae42218b46127c2018afd0bbd055e1f3801081bf0fbc1ee80a08103123412e407597ae3612008c01100ea02044e14075810200444e782210b1a037c008808105960ff42468075089e118c3be81d70dfe039419a8fe480eb02040ab82210506037c008807487fb0204110827b01be004426c89b9133e125c20083fc85970204110827b01be004426b89b9135a166455585bf08061b6c36c868f0d761b4c6be82cb1aed0ff62cc85bf1d921b6c36c86bb0da635f4165c51f0a360ff2110c22102ae173c3528a5d08260b2c5b346a58102037c00886a50102004406f815700eb26e403a8f3a8827020406f801109ae26e44d6859d092a100c20944d788ae135a110c0df0022020426c89b9092e1664110899e8d4b118c3e944d988ba267a26bc4630fed0cbe16f8f7e82af00447c840df8102004403a89d2802300444e380df02ae1634246832f089e097407281d700220a2419a9004865f0cbc0088f8111d90cbe03a80111395037e06f801102ae0a0c47689510b3e401a008c15705160a242c6807500220cbc24684d7089e09740eb80e509b2118c19a87011fc913663c986aa89af00440ab828300ea27744798fd705a63b444c0432f8022037c197845d13450cbe0ab80df0022166413d8129056a1d0c3a089a3137a3f5c2008de50db61b6433c868f0da621246be841d168e135c26c832f1bd2031c0af8e5a80232efc0ab828b05121634502801108c61bec5db40118d4a28140088bbf02ae0a0c14582890b1a01d4768848d092e1cdc2348b0c940b2efc6b4845d140a239a6b4cbbf02ae15e413d8d6911d6239c24b8f8b1cf20e2c7b04d6989aa166471d8893111e10041c3465784a2031c32b4a058b3235a2008cbbf02ae00447f5828305160a242c68bb71f0628142cc8e3b05a6222a5dbc48d089e2c3612e81d701ca1aae19a80268023055c5df828302521aac00888e68d572efc6228b0d092e39e4169898312ea3e2c1c58fb48d4b055c3528e6f05062efc78480751d6e373a352cbbf02ae0a0c35288eb11d2115c35546a5977e055c1418c45176e1a927dac3e91edd3d7e2908bd709012efe0ab807513820a0c4ad874d1f6a037c24684d5092e1694313899707163d7c4ec8bbf0a6e172414582890b161604072802706d2143a7dac07502ae09ec14184d512b626d42d589c1092a100c36986851f69344e2d9858f09c7138c6894fa18806127c21e415782ae3e844e34f818b323e027d0c15711da3e842cc90079c3622527f3c49f1d653f0619c81ac9f43055c03a89ca9ee7168c3958b5a9d5f2d347ee48b388c6115c3dc44139d6616fa0abc1571d5e118c3eb841302ae3abc231845d089e3dcc80388b31d6d35a670d888e843b14ec10e48b38f96165424684070efa189c0eb80e50f920c9c19a838b116635a43ea4f8988023ace36d86d90d1e35f4759847e9ec323d429588e49e77125c768c5991b9f373c2df4eaf882638840ab4e3b838e3ee2710c4971b81386e26a8f889b9f1b643718d7d09ee37a425c82d902f238ea6a4c6790d112ede22b8efa961b11748074a0591c61ec40c388df1af61b8c27b885084431bb416c826702120882376c5990dd9232633e83e912e51cae379856f08791c4608486908d5723a446f8495080635ec36c86831d5d1a964648f0905a625dc24a84030b761b643418dce8d471a94277441382ae23ac4de87cf08c6224c0e38d8886573b0c35186f282af01d42e780df0b2a1aac39584070656055c52e85b7037a08320abc595080e125c4ee895b0b4a104c084815703fa062416c85e30de21a3c36b838b0c4e265a0abc9dd09aa256c24b81570e22277c3608f390942265c3bfc38b0dad104e4ee826705922cac16c81fd0b663d84209472b9ee60cac3958f55023603da395c6ab01be01d43958109092e26d47bf8ef305b21a4c0c4843103fa1c42395c49704ce0b2416c81fd140a1bc435d871193ba256c26a852702ae0e2c4ef8f39132d1aae03a89c08d23))) (q (q (ReplayFast.packedGroup 6 0x191644a89c3038e23b220bc41702022e1420b880708c2118c3228a9702ce360a579c1c711cd2a5e2ca899c900f040c08085910b2a201c5798a97134d2bce06d8af2900f41a44034af38b222bcc836c2b317fd2bce0cc867503922bca20bc4170b221f6a20bc44f0b2a1f2c3e68419082e41b43e784930af23b4c61e86db1d661a3c3e282b908fd41b62b8857720ce1132835c199099d41a62c8846101ba20f20efc1a90482077a1d8c3b106a1419e1b78c16952f164422f89ca8fd72a5c23187ea900f16442ca89a68c8b036c2eb85950c891c1622e8461100d191632287049ebf0fdc0504ef79ebe0e2c6c6856b1ded3d7e1c58f5e8a0b16a428250658a72155a831c25307a90ed62ca83b49093212436a502d84120b226b4c531047934b629882c2817302e40cf4a25944a009a2fcc2e10b3e31742fc8ed29a1f05c46b44c5d83b640b228bcd0f0a2e3172687cd0f03ea07cc68b4d0f9a1e07dc69645e985f6090c2f44c2f892e30ba830c59d092a370a395c3ff0b463b0c24c84510e55417e2448120a06f123481b40b1807202c282ec04310dd416e2cc8b0aa0b32e0c242846720af01240eb4b7388062dca82ac53b0a45414e2cf85bc9eff14bc1074d6f875e01044374d67891a06b269ac53d0b423712644c06d1efd287e099812b191127de50f82e113ed00161e18004985300c418983a318523326052805a8bbf346c6a381f11a5d06fe24b8d7d0d1a06fc2ef4cbf8916080265ec0c1099d32ee69a8d670a0635ba63fccbd18fd31f665d8c7c9903320465f812d199532f6664812d197932ee65d812d198941460e389d296072c0c2ae504f92a6071c46f4651890a1942826c12301450c5618a83bb06ad3c9e0158f26a0973c2c52e82aea09305d407d5047807a07540e890458a62095a821c0b902ce068a6c9c1751b2521c6421881103b621c2820c1b703cd3f867f0903f82ce053a62fc0d118bd0f3e01d80ea863b0f3c18e836c85770c5c15d503d878a12da29fc52d046d126e29f849b0bbd40ee06480f89ceb05cc07d4265815a099402d4b3b8b5e11ac326432b88ae0caa49cc3ff08a639d420e49298b3615042ef49239676178a3dbc9230f7611743db463d925218f449c492388c61184491451f8dfe147a81cc53d16f915262ab854909d940166c08fcd05b2401281bcd7903ad403621786f487ab13541ea8431201a13ba6d7c53b18ca0c2c1298fcc8e331c642904da39b4636ba45bc3af116d211e2298846a06b140c6ac4dcd84ce15e40c6806d1f2a14cc6e64f4b809a3d2a819c1b903d51c2e0368069046a1c2a070c3bb062a0d52016c02d01c140c6056805aa05f0d0c2988bb48be7168c2f98ec2a05b09f4149443b87fe10ea809c34318593b3e22e8ecea01f125c7c44b03960616f2806cffb038607f411b50078a5a09b42b248479bca211c36d500584a60c1a754c4d30de21bcc37a86a90b8e17d47544fef8b3616f47f1c6e10bea3f2a631c53118c608127dfc5291f6b0d0c5da4665810a1992735c5331cd51d5e2978756806b02a401a4f1b8a623c6a5aec0c916b92b062e78ac09f6337dc0084f9184d602827c5c473099d3e06201810f08fd3dfe0608ea29daf084c11d4de1892e378273ec07d1cf935de03580691aed0ede034806f076d28962238a2486d70dac2a38ed69ec301ac036809b0c624032058c0b101153d4626f833d04ad3cee0b281a28ceb066433a4f2b8b6a145278ec40b1be93c6e27081cd05853b8677082129e1305946fa4acb82aa0544065861695073ec45418aca9dbb027c768c39b000d3b262708d849d2f009c08e8ff09cf316dc809467b8cf63a8272dc2cd11c138c668d8cad043e3502706cfef127137de2e787e09bd316cc74b4dcf80d601b41644d858a520b0a6bbc09501363f8a5a6c06f169935a60bb82669a530f2c2574d0b812a09ca660c5db1bee0542632c2d91b01317e0b680f698af012c12b4c279dba3cac78e4c0b8b1606cc78d4bbf82de37d234ac0210d292ede34686d6966b05440aa806b1582032c59a8049000e2d3618b8026961b0b3c4754afd84d2137c18b820495db09b411e4ad59eaa0aba561c2af18452b0601280211bea38c404f839f873e001a558c2a502e603da557c5850bb527ee2da84470b1d24be49789fa915f0b3c4574a05940a315c6058d0a955703542c74aa7812e0bba512c5b71d2d111e1428a24876701141d94441888e11042c74a05954e2812512c287004d27ee51282e113f52a0e24c8ab094932a0c52449f993f215044fb4aa999822602553c1f703e2317a549cd990f8316c415447378f821cda545cc6f1a8e07d4697440f8b6e103c143858e950f12346bc802701c6097253fce0b111529463e7849f0f99292e12f889494932a1424f8a8a8feb3efc3fe849f0fe928166948c0b18c927a602480ea926b26141668970925f0b7c16e89e8924f122430c40cd819a033c2c74665891e199248fc2b30549232616e8e68901701f40a847f785be09fa3f6cb4d185d1f8624485da8e6f1cdc52547c18f82114c3e084610fc11c5e38b892a8c6f18dc22984610ff11f7e22d87ee8f83292422d87de8f732aa4405845515851cde52884550fc51bfe37f845308c21ee237fc91f08b61eda31bca8708b61fb228fc929125e11543e043878c6e113210ec387043a165428f452783fa) (ReplayFast.packedGroup 6 0xb6429b8ed31072146426084c5137a2d1409889a28a330fcc4ed8ed301be124c37085f5187a0b6423fc7390ab904c62e786db0d1e1004759847f0b1a15e42c0858b050604c45f289390a320d9c4d84b45937a37b412e81d71512426c0248ff0959f16cc1b38f16959714f46c040df91362db44e783f313b62b3c2278b4b13ba379437085f50aba094c36d8c811302402c4798b451326121c2998cbd0b2a037c0cc8aca968b113c7c690ba81bf20e45a589dd0fae2db44e783f313b62b3c2278de50dc217d42ab85370db632044c087450b2a268c0748f8d01ba264c5a18b4501be0aba5b6cb4b13ba1f5c65c883916da432a65cc3f313b62d2c4ee8acf089e32e42988c811302164c6f286e10bea157412984890332176c7258738997b094c24385db16da02147224cb987e6276c5a589dd159e113c479900b113532061f989db16962774567844f218d2b2e0428acb04792d2e23b8acf8fae0fcc864898120d620e456789dd190212144d180e901ba2d2c22a846f136132068648981159e27746f384cf032a11bc07d4b4b8596338a567d0c9130241ac41c87d707e6276c2cc8c811696275456784612172116c4d189cf136232e48574b4b8fae43244c0906b1072166464084cf197a2db486589cf1696430c22d89b1219f0d9c2d984070899430e4de87d71072166464089cf16961d146f28bc91bda075c40f80491512426c7f28ff105920f845e14ded8b1a101c7f389b09697166441c87d7134603a423080dd1bca2d2c6f690c30db615ac4c986a91795433606e8deca19716642c982d711e614c42ed8c818b7a121436d89a3137a19e42308c80a0d7122483547c19b321f0432650c985ea1d147278489099e064c6c140df85d2037a863cc13113543162998bcca1872db441c82d70bb614cc4794ce393b627542a5853d19c543066ea89b0a17f134c28250bd9baa277285dc47313452c561e68b14886b0cb47a1843509d942e6230845b13461e0c4d84b6d9072173c0918b6d12da043c4de50b785aa20e218dc31b13452ba647982cf05ae25b4008883895cf2b9c574854115d52b9e29d853d15cd1bb60ae815b0dd942d62728212a1670fcc23c50b1868230b226bc53b09ae2f12251c4a30aad42be29e85489f53122c0eb431b8b2a173c2db840708ce3ea482c81d7037a0c6a049c093099d0e1e064838680eb0e2c03a85208b8f1b242e38504a15b115c7dc50ab83a607542968f00a153110c62f43d987b2153a853c3d90aa5157e2af85da9b97110c8244bdb9512139c6e58bdaa14b0d047bf4b09976603c4584491385ae0b5448950a3906e268406e87d4a14314ec7fd402d818e00b284fc1510082053a070c47b0f9d00a601480e0a13b032c090509b819605940904f69816632ae0208088944f125c5134b25892e2c9423f4325864a09a2653cd3d1a4a07cc63c4ca181a23d520fcc5bd04be07e25e5c32d09d90d2e1a58c70958b13745e54ab99aa2350415e8cf2955b0d9c6034a9b8a6608f2544c0230032039a542c9a501ba20ea3fdc99b01ba20c23f5ca9b0ff611842318a8487a33da43f5416b80de0f440b5421b843632ac6508217194d1fee54d8ab91536117c544419f833e02fc18347f1955a126456247e7a0022b2205cc16501711f963f288090fe211443fd47e58fca3e143f347e588ba1f927cfcf5909b63e7a84cc26d060d12061c58ad3090115262698548997f0cfc65f50978686078c2c48c2ca12b14c410250938afa15fc3734fe788063f9a848c11d059208ac0a6508f85a624b2846c32707061992845c4531e85241e2b88906a1130b3c4b350878a66004269fc5cf0769345e2c5857d054934461be8a868bd304cc2f4421b843634fc10f8d168437088c10d8d108a1b00fc02e40d781ae0364286508584ce084a286c5090a1a163a841c1f5206142060d88225041941fe11282769d47030c7514055817e015283ec3d70a9941b60de8212849301941248e849f7705d407b4e27842a389a54ac46108c62a524fbc2cf05a62572452c2dd1149278e4fb82df05ba278a31ec7b70c79367e3d8881301ba239a6c7c4031929140e61d8c210a062eea66cc04b06a10ec602285930b2a0c5c1d840538b26165400b805297fb16445fe4a978b2209b483648b5882e16442ca88b508a2115c4d348b58b222a5c22989ca875f0ebc1cb48118b220aac5ff47a3859205bc0c447958f461e52407cd951b3e0c2a3d1c7a3030e05fc40747a3916a05f440847958f521e8c0c18794989f336462781f519ad03ae02480c901d5339e1b78256971b14b45c64cc3812a01a40368279047110761ff84530839322e2978cc29903100406e841c8eb307fc037806900da01ac0398ca519160e2c087875896672ccc64048b9868622e45b24cc389160d241db478386863f4a3aac48508e61e0a3a9c7550ea60e2c3ac462d80d201b43164cb9864e3f4a64ac38b1f7611f2649c5331b1d2e065c08cb8825f324c673812f198531fe0978c94986f30dc63f4dab8b0236aa317c06d00d618ba36fc52f0dbd406629d9018a0f714bc12b4fa58a5a18626fecfa517892d566fe8238904714c4411434f8a620d3c5aa5079847641de05a8088a0eb164c839c531179941c61968bc4a0d341a44d3506f87ae0152834c32d132d2d5e2bc801d00da004c0348dcf16ae1c52403c2d5105d)) (q (ReplayFast.packedGroup 6 0x3cee2038d129e4f084c11c4ed582ce03ea0a9ced502a53c5e11b823b016a09e2747c1b51d1d3c563308fe09e1305bc7fc46b38d761aca783cc3904392da624a8b688d5f43140ab4619853a39d22b4c5330c3113b619685af0ace15a435784ec8dab3e3436a4eb588c23ad2241c0850cca054c1c184829e0b14cc042823a9ddb17d4831855897630e2c5d84eb59f1a3ad2367c6cf0aad3b56784815486730ce47d4414793b6051c07380e9019e193a352c1e50d493afe06480f69d67124c8354d3788ae418263acd1f18ea07cc69b4eb184a62c0a749c4771bcd10462a084109d0739342fd90829cf3022c0a64e678a620ed2728c59b1ca1396629c80de9ca314e418d4a9b88ae2da232dc08515350bf632d82fc9c9711e467f4429885227a2405c1f718c1065e0cb880a90d33dac477410f893e125c08788689c8b162c2c085870b1a2f9428a4c678a5e0d242458c669c3303648104ded891a0802373c57d0afe11d4373441d81ba10726bfc5930b9e3f6c74c4c878bf223fa5c0c4e1035e0b0a097c12f170121b6436849f10d104ce0358e66825f04bc099812b190d323e7378d7f136d250e0308067191d095612a825f128528966bc81ac8fd739e451247e58fd61f92571cadb15c62b845b78acc8a1301441e18e8286c3167485640d786c2035c01345078d960dec0d785090a0e411a284c5091c0600f46f686ca8a131b2c1bd81af0a12411a6f6c1af1036075245dc8dd110a096c45d4c9589b614e464a4deb8b7a1b6c35d831b042e148a6f1c04303a936fe168883c8fbf114c3ef4d7f893e26aa6bdcd7b1afe3c426b8cd65206a34ba542ca850fb10bb61768fe51be1338e0b98167061238da664c9c7029930fe2988c3f1e362e9a65ec0850a663cc265cc40b01cd178e2d084970bc5320622e8dd898bb01a411a4c3f84ae1b0c0e7820e877b3c6c7a3439980c611ec1de83988ff71fec3e74c198f8a03744b049e1880e278260ac7db107a03744d34c0784f208d258ac0c116292ef62d18f6c966b173c59a421d89d208721c8c3bb07212c8e1138ff695db142c83e4ae989163f02555c0a51e4d14fe136853e916f00ac66443c7878e22da40bc469102d24e600f893893bb14b457649db828e3da24eac13b2135273e2039058938f05b470c49bd8b0615ec28885cf1ca20fa41cd8e59000d264e1438aaa9303168c7d0493980263d82424c2851f65203e059868a8faf02cc591469f808e378a34ec1710196050c09045e581ca038c27145af865a1174424413188c636fc6f540df81be271c7eb813113ba037c4e389390b5e037c4e384b9026236fc4ee45af8d3a260406f8bbd138d131674985c08263430434f89d5101e1a744c080df138e126409884c513b6152c29e8f151ae21bdc23a84f7134616bc3eb44c581be271c24c869f13aa168434e8e4f13023bb4574880f0bca14b43448993076a26f433c868f134636ec4518ef3064e273c0848c15185a162c262469f8d3e30625dec1870fad2c1624c8c1485b714b41da429585b60a524d8c9b1002128b65e3857f0b8926c62998f94901f2c14860469d81be271c5de89b1145a1a7460389dc8d3b1a7460f89568d3b2ef44d8880f13b6037c4e38499096e1a746be8f1513aa1a842b787d71b8e0ffc60cc35b1345301e06f89c7177a26c422b906113792ef606f89c7177a301c49c89dc980f2ef42278f648b5316a462e4bbda17a037c4e385c10dc613dc7eb84b696db07a436584e105852da676a8c3e901f037c40789b1138e126406f8ae916d2426435b8179101e26c458289c709721a8436e856f187e277415389570fae371c20189bc96d326f440789b1160a037c4e38495096e203c4d880df138e0b6434e8d7d1d85203e06f89c71baa277449c880e969714b413690ab15d9203e6ea89dd01be2ba44e385991fae203a34fc69f0fad2d162d68c071c06303a34fd0c101be271c24c83ff01be271c22f8b45139e12dc34f86a10cf215bc6dd8dc7064e255c5da8c1f0a622e525a2c0df138e117c5a289810b5e1a7c33c8b691e860b4c06d80dd132623cc41c848f010a28c41f58f3b02a52d161ff80df138e117c60f8b8f12ad2bbe2b78aee960b037c4e38a2d88b21f5a098c0df026210dc254496d85c209f42f9413182621f5a407cc19200d04c609880df12da28b4136880f200d28b606f8ae892db26c406f89c71baa277415984630886358225dc4bb0d6d24e623187d687b313741ec850e8b5f061c22f84b8826326c44ed8d3513aa16bc4d1813101be271c3eb846306b627723a2c1e5038116be06f89c70262117c3eb413181be271c6e090bc81bf04c44ee8f5d026227742d780de8da714f47548eb0852b09f414a44c585b20b74133896c81bf1d1406f8175098a03ec09886d313b9131624480df098a42a478380c9029d1d1672780df02ea03ec62f8f5517911ce651686ee8a333b04133447f8a660ed218dcb050b7904c606f84930e8a3b4c61e86db05b21a3c098896d05ba26045de819906160b3c15c88f308fe3e44253831a88ff037c24984a5063726c46ed89bc8263037c2498c3d05b23b4c09889811d7e42dc14180df09261d142448267031204744de8fe71d6626c4200831a82630fcc4ed80df09263b4c37085f5187a0b64098819908fd130606d8f0482630fcc4ed80df09261fb429e89d5187a) (ReplayFast.packedGroup 6 0x38ee2cf85bb0db61aa45e28327225e44847824295852a238471d8888a24314b4899508b8b720ac4845897d224244ac07488290f8e25d489fc0dd19b944ae2cf85bb0db61aa489a852d2256068441487c712f644f60bf8802a243167c2dd86db211625dc33c9121083b20a43e3841d12e944862cf85bb0db61aa45e28327226a14b4899908b12ee44844bd8f4712f1422e2cf85bb0db61aa489a85b90562422c4be859f0b761b6c35491350d7613545bc8bc503860c9c2939137227711b489ccbfd17f630e289bcbc5064e167c6f9897b12e616bc4ba513592fa2de4898c88b038e238a845c59f226225f429685bb0db61aec33c86a9178a37f4193913312ee25cc8458974a26719442c28b64a26316e41589113225f123478a512d85aa2092895c65108ce2fea2fbc0db0bed38ae7158f10a253167c2dd86db0d5212347e98327178a2c427dcc0f901fa39d40698021210937f67dc84d51bfa449e0e183270a4d42e635d8fb909aa37f47c681c3064e2624293821d217140fe07d80fd207640fa73cc0fb01fa40ec04b81671cf1302e07d903b02ce302a875c38b0f9d433629389489f3f123483a4e45a1d63d3a712c01b1c8913b622e84ec8d5f123c35746d38b421b4a36fc33b0dbd024e0798092966b109c86646a589ca1a92574c5d316690cee26f833a9287018c4a1403b88122ba201cc0391c4900362e8800d047500e600a81230ba6173c01c803b02a53a662e78e989a2315047cf403f807e3442848c0310051093e1459090805b040c0164005849e0012804cfed20113c5681d8f14a24b0b343e251239eea3c1610e89f68a4f3c142938664a243390c41487c702fe25ea721c2d51c8620ca588c95313a21e444be49139622037a3d9c2d3059a1eca42ac91310a9447e29782c2a23b14b4328511b8032020c0248f3086330c6488cc04906a1445e7698eed0dc144560e18fb8a22711e46b04e1986ce16cc2038387102903362ec85d10b1e033470c46ff8b721bfa888c62b1d8d1ce62398738a21f11cc40f510d80224392241c3270905442e330818ca213004472d4b6993921f644d9818716d226fa883c983059a25ba857d0af12f935ee29d8bbc8f2314ec6bd478d8f221ab43c64e2b9c56037a52fc22f14bd207e07c903b0816207a867c469219d440610481c09aff35fc8808812a20b225422e888ea2071edc16b882d08ba20ca880c2cf104d042e085872e9f0b11747c24ebd9d7a211a87fc9b308b61f6287ec2d5108943ee23490cf1b2643e624290e68fbf1f7c4d94f618b9e3d8287bc469102928961a1902484030d14023820087fb039c013833514490bb601180151d2e0ff417650f5808e0532176c023002a391408e828b05da0b240b4822b02a12ace1b38ab2a1e73c844bf4e45804600547f8811f014133a678d8c7f83ce2ab2559cab318fb15e47224ab382e619841334a1f98fa287c63f8ce88d731ae418547f18fe2125c55950f1859e25a2427c39709560e02410c84f10420b44485484f85ae0b3c42750ef8a82037a4ffca0f08ba27fa54ac80d05ae21ea3f4ca950fd143b624690e6a1d700444fb50e9928a0b3c46f50e78b660d9c2348407070e172237fc6ff05a61cda72dc969059e23ba4fbc9f71cb6238a6bfc2d705a22382556c5b31559333e16b880c93c3333c11b40b3816608e232ac5330ca90cf626e85b3080e119c4e789e1067a35fa7e3c4dd1f8d439647a90e3859e25ba049c4a701253cee2ca8f3a83ff0e2c0ff8073194943862cc85e093cf241416789e6a1bf0b7c49550dd91ea0b5c41d451386de144a83dc19900210cee19d907aa1b702d465550d98086011c0aa50d78a6237da54cc283162d1fbe47882cf05ae25ac00888368e0b1c1454c84630fdd43564ca80df071626fa869c3f51c11235e49588d70bc13ea67d481d0a1a303544fd4fa989ba3ea21ecd02b06f20f62866c0cf13d10f6660785d92056133c1b783d89f5307947d450bd85ca0aca689c207041e162468943bd8a620ef2633d07b217a319a865c09704ed42f606480f702e642f2864c4911799431e06182769ba72c7c6e983fa9667317c59950c385d63d7a860c11d187d42f627090bb83d2345a85cc977059a258a667cccf047137fe2db8407213531b616c82ff1e8a37fa58ac58b1629302e6368cdb01fe33fa58acc0b05850fc68038b1521310f7e1f883df01413c1e2e78f06a16f0e2c4dc50af859a25a2401c46919fd1fa6401845d0fd142b619a8a86a1572224167887aa15300447fb509f9cde12da84dc5950b1e174c12e508387e612a27afc3e31ebd41f633c88a2a0c70b344b050618a3a037a82cc2eb0141415e0418f30909b072411d484b9096127c4264de3846e378c11c4e37952e38da823c0f101cd408682b825c9ff33fe43e5845b13313fe622984610f9928e61678a389fef3b047aa4fe185063f6e62f82669faf07947954fc181c628927d9c2d512f92cce0648b329f5316d42888f2b06ca153a4c9c99315613e8617480a09a2717640eb440d881a344a758c5991d660b647588ec69f2b11848664093890a024a7c8c3271edb119c4f040939706119c0494f6b891206643778c2305e605bc1f68151213e21ba39cc2af0e713da6042848f02a13bb629d8eec8e7306645ba873920d53ace7598c3c8907123c2414f6185b600427a3c45716d1))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52c127845b08420b4c4744495a11e0d0c6f982d505a62072210c2ed0296118c22d824f084219dc246885485db167c17685bd0db235f436d86a9092a1e447b68327178a43e4788854113991e460a5844f103e12561278e4485db052c231845b049e25ec2cf85bd0db61aa44bb8f6d064e2f147ba42ad865a2ec2127c24f055a1252127c2ad0296118472a82ed0296116c156824f0f2214c445c47918b3e16f436d86a9100e3db41938bc51cbd093e176814b08b6093c210c4850f0625da127c2ed0296116c2cf824e85db052c2318e65055b167c0a5844f05da16f436c8d7d055a10847fc8b5b1e22124c29b8541159e1f52340c7cb08ba1f42210c59f0b7a1b646be848d0d021bec3c887d30842437c3ec4791889e2c2c1938ded1eda40ea340c59f0b7a1b6c354844f1e5a101c0eb8343064e2f143e942ad85da052c2308681059a2584156859302960bb42cf85bd0db21a04399848908c235f47d590df13490ab60a582ed059a1a0423085b9055a1ccc4b084610b3e16f436c8d7d0db61aec2e7899f09aa2c2c6c5899b064e070c16f892b0a4e26944c38f7b18720e2c5fa473388c611844ce46818296116c227848d0d021a8c24687830e660d0c3aa8b6501ca162481b81cd21291a8e3c18f2c8d0312340a5859f0b7a1b6c354844f0d021a8c1f9881f1eda43e41938bc51d4a2df44b446a382961234340859f0b7a1b646be86db0d761aa4227881f1eda273c87c8327066a24e45e28fe5162e2732340c4630b3e16f436d86a9089e3cb420381d7064e2f144e142ed85da1f1a20ec46312f50bb60a5846112ea052c231845b091a0bb420e86778f06293a176c59f12f6093e4be89771f222c2a0a5c0df049e1f0c0a5824f05633f244a3414b8f22052c127912c8297052c3c8824f0ced052e2dc868105621e444458feb0842170436d8679049e0b344a5894517fa052c17646818f22093c3408677910e256412f86768d03093c34089530b821b6c35d86a909aa1a8c5e2894b03860c9c7c690cc8d0316e4158824f0f2214b42e086e309ee1a044a8818710a2253a3c8c24f128d107624284730f06207a14ac2d30f61093e20e8791049e3fd420e8295049e167c2dd86d90d0635f47158b1119d226ca588c981137d107620e859f12ff16ec401c6e10f2b17d4789441d849e260a190c59321ad0a561908e5f06421254190824f052a1e4473842959006167c2dd86db06420a5433c85b9056220a420e80e912ea25dc06e846d19b50c861278b110b3e16ec36d86a916f20c841278795038e200c3c885bb0db61aec47a8b691349200e2cf85bb10060a523cac29512fe2f0c3ca8f049787167c725497f8b3e16ec401c6db0d522f141938f6d221d0c864be82950b3e16ec36d86a9178a0c9c5bc81c309aa122435d91350a4e25cc7c689751fa6443a14ac2950642125668087c6864316e4158829503420c8485c80e9034225ec414817f12ea03746634321852a0c842dc82b10342390c4018c0a864306842dc82b1105225ec0bf82d119fe11a424a8976852b093c14a83210f42304c3ec432186420a541278e4512fe304c2cf85bb0db61aec4d289d116d31b546fe899492ff44a46098b6886430a542cf85bb0dc613dc19047958b3e16ec36d86bb1bfa225a190c6d111290a5614a859f0b761b6c35491350d760c844be8dfd226d0c86190897c852b16e4158848d1ac211a478a424f87e6093c14a8f4f0b720ac40d08d030f2a35845fe8bc31c8625fa5e1cfbf19d211e24bfc5b9056236b44bf424f852a14a42c985b90562093c6fb89f71117164c6008c388e47039407186c2849f391414a85b905623fac127842111162ff470585b91ac211e46748dad0e463c82445c5b9052a3fac21082b117fa0a542dc82b11ac211e46748dad111625fe391897e884312345128c3f06863c6c0e78fc0849f3fac2cf85bb0db619e414a85b905623e7c70a82ed091e2f0c0a5c48f1fd62fec12780db029610846ec8cad0746262a70ac5b905620a545fecd6106f240925e1c99b130e0e2c5fd424f839e073461f8023023a0a2c1278e9705922fb41fb8bc297f73dec6ae42ed839a30fc08e828b05da027c6f846818ca244cc5fe8bfa852b0a5472f829521161a043e9859f0b761b6434185b9056238544d68fb92276270a70ac98113712ff61be800a852b422c2dc82b1052a38ec82185b90b3e448416a8e151caa173c36a882b08da2ff431951218562068485cce431a05410e2cf85bb0db61aa45e283271eda0684721880284cb07dc1324e3ba246422c71d82950b720ac489d859f0b761b6c35d8dfd21723ee482150b98f961b543e45043933a1b544c64fb98b3e16ec37184f70da1392e44786d5111938ee14a859f0b761b6c3548bc5064e37ca14ac59f0b761b6c3548b7921160a5471d8e4b05aa3232725c59f0b761b6c3548b79038616e41588e4b05aa385472a8fb90b9e1b54319882a9c9706847218e4a9c77165460584851c2a3eac7a74c0b8b720ac40d082cd1815340616a87989817390c403849581f203f473a904901a6099c6808965092a259a14ad08b0b3e16ec36c864b0db638ec60583212086087414a50438b720ac485991389f7314b454b8fb9046d0c862cf85bb0db61aec2dc847906421f2c36a8f051bfa1f22605d0b913310c862dc82b1181603f481d90430641) (ReplayFast.packedGroup 6 0x1cc4f985310b9e0ed44628073110627bc4f9814b0aaa167c2de86d91afa14c41d590952056162c27084df1b9e2c0c129823d00fe3a5c16c88d711a2378446545f78bea15721d5c5bd0dc217d436d8543064e17dc0388557075614ec45e45f7864e1554298823b047a01b4104825306362e9c1a38337181e047474b87a90f2e0c0c23085f70299231644189ef13e6052c45fc9f5118a236445f88cd2036234a4fad02711a91ed644c90390f6927ce4f780730022220c85549f181be41943f749ef9156220c0a580df117222724f5cdaf01bd273e24690950e46318a48bc53109c21b0c03f8ed6915721f403948838b3e22ac48b89cf0b7a1b842fa80df1e26167c2de86e1085e40bc44149cf922e01cc4e789eb0d47123435149ed868640aa4f5c0731156245c4e780df221a0e741a1902b201623c24e7c073029616e439c49178b3e22ac48b85bd0dc210bc2fa853101be303c789888292ff435475089be925b14c42c987e10b0634b248bc8ab00e6167c48b80df0b7a1b843ca910c922f22ac039814b122e052c0cc80df0b3e16f436d868f125a25541fa8bb91ffe25124aacdaf1349130680f84c11bb125166d789be85e70abc179492d91ca40644ca49178332164c3f0858315fa08140038ae91c0e2cb2455d027029622ac46aceab200d22ae039887d204e220606f8ed30dc21fbc217824a90fb14a42c987e10b063612401d08911d919ce2cc897e80e7200c33980731d92052c447887d1eed1a2e1fb868b204901ce0398803110e3b240a5888110fb2774338826d204e07ac2dc887c80e7167c0a58803204e3b240f588ab00e616ec36c8d7d0db636141fb90250b161a2c4ee80df0d761fbc58b8d7e80e7409c22e8833131a22544e283f7204a076c34589dd194601cc47648bb8ce221f2455c3f31007200c4ac8803113a037c2cf88ab0a62303c86a89d703b63442455d0dd1007200c412894901be22ac4a7838b115a36dc4aa48b98b7222ce29d82af200922b62988c0e9007037c2cf88030b7922ae16b88de91531184452c7c505a21e62444c80d05a22222445c8eb05ae20c2339c343181219ca441c24b13ad21fe44e80df20ca2262339c673068628944408a95205621fa440cf7111bd21fe06f90dd073a1fba43ec2af140919ce1a184731a25066e41b8073132101e62988593179a203c0ca819b06024254339807890ef2184419487390c611847bb48638f620b5c3cc486185ae23b242dc2d711c905c60b880a090ab16cc74c484396623c5a420c5b70b1e0a74003483f84261e9a14dcb310535207645288b09017125c098480988b23ef2403c5f911f51afe04b86be84ab095445d47af91aa1ebc22f88c68e1701b4034870a900b01b40348095180d1c2e10d85170e151f9e00e801f09cd116e22d8e0c8fc707241c482388f7308a4763425584aa298412a87b88f7f29dc566838b15c119760da865c8f7b010c52f47bb910621f443f845311011ee612c89168f5b1eb4430840310c51ace5d686b31fd10e76829839d1fd11ed645688ab20ca22a23d9ce7501f6059c35b47ad88020ffc433445b91661eec22d892c8f0f2b6c43b818314b11d7612c831a8d9f2ad422d8804897b1b3c25e4759891e32f2384c7930e121d7438f876f0eb21e1a278c32d09e11e8e1b183fa8d9b1344366417d82fa1e8c0c388728f471f8c0be885a841b08343d1441f865a107c5e5469d9a1e1a746f847ab83121e8c178479f8fbe1ee23cec79d0f3d022e0a9808b012e37d23d4caa315411e9e83c823684b7147c12d873682fb05fc0be8a528f3b20240c187e28dff12a45418d5e84330864693436986d231f2253cd6b0dfe350a252c4a7094a09c2343c2e10f3904be09786868f4b141446d440d9bd2103401347978f2e1eaa097c12f03e6287a1f8c3f118451e5e3d487a50f5a3f643d3479185fe08340c446478f22191c62c81f51a291e46695880b1a1918366cb860c87e32d3c1f846ff8a3a35ca33bc3cb099d171e6ba8d450a3a35b2251c53b0945138e80084e28a0b23041c588ce89c72adc24f87e6892b126436942f3861a0c2486582f28907171c2ab424595f2138c4fd415d8aae12f425b855d207a09140ae8e1288a7114c36a44219bb23bc406d8482880b01b4034823a87df1354585912716f1092e26d85410a0906ae20286ad07de1a6c12581aa85db3e144cc845713390a56144820905921e8c84e424f85c239ca0a5c0df0296093c3e1414b849e052c230829505da27b416a883e85db0a540a5846308b6093c1768677084216fc24a467793de27cc2dfc4850f050bb614a814b08c6116c12782ed084212547b683270b322c2c87e449585aa210a210c45b05aa2102176c9ef13e627d47b6862721f20c9c4f589f9176227c214ac14b08c20a54127894a852b052c127845b091a0a543c1894c852b052c246824f08b6118c14a82ed1eda0c9c82d895285db116c4a64295941a280c8738fd30b7e283a127c24f092a0a542108676852b1254127859f0cee16f436c8d7d052a0bb41698f110a6e150439787be85db093c24a86770b3e16f436d86a905da0b4c3de84d517961ed40ab87b2852b0a5412786ff029519de24a87c684b7096c3ef449582961184176c295049e404214ac2ed049e0a543e3442185aa0b4c3cb42ed849e052c22d846305da108424a84850f06)) (q (ReplayFast.packedGroup 6 0x3c48894321811601e4722408b80f6122404584730eaa1e0c0718b5d1f76133a045c3d900f6122403c80730b720e145c9832101160d1c2ae432180f60c841c2c07913ee0f641d5807900e616e449c83850b6e0acc57f82eb1b050e1631b87df0e6e0e1428f43ab80f201cc2dc84c9075617c4045d09509c20acc045460d842608da2f8c07b0756132403c85b907b2122403983471726157669686c31a5a14c415988431a2e03bc17743ab8756132603d848900f201cc2c99073099114662988283068e2e9c36188432201132614185c10db235f436d86bb172a2c5c7cb43d990fa01ea1d5c07913ed0c6e166897285d3010441f407b80e601e403d8ed2811707a47238d1680f71b6c36c86bb1afa393c5c48a991db501e6039807900f613748158ac5181e34b4174801101150c0e5c983370b26111c0668ba6811717642e88337068616d426e8593172627ec2238b35019a022c77742e98b6a409c0cc83d880f701e403d834305d214c47cf89cf003a01a476b42e980f60d0c03c8df3144a01cc18182e908163cb431e430380f60d0c03c8a2506062cdc05c8206860701e4763807b068637cc796807b00f23b1c512863c817316243918d6680f701e403d89f50172094c496831b00f201ec4fa80b9125a1322075c5c10dc217d41d540b980f601cc07582e5017103ae03c807b0a620c0c075826d04a60c6c075807b0a6201e4181826d0993170437085f504a60eae2ae85c10dc217d436d868f099225fc4e443038b261a8c3f040eb80f201ec2988237171608f403f85b91d8e27d459881fd039201cc075859908f21f942dd86470a3103ae0758531058603c448b40eb84123a5c1da84df212901ee03c807301d60b9403d83030bde431c1fb90251d922cb45d380c9199101ee03980eb05d20b9403c807b0756102e5ba8d8281d717c403c80730b721834075840b0fca18f2205d0cb013216e40cc86ef081627ac872440b87ea412a075c5930a520fdc812840b1f622cb418280eb199118362f8807900e61834863431b8b320f44382853d063518362c9852907ee40942058fb1165a0c1466480f113d117c603c8ec7025216e430684790fca18f417a83f7204a3b240f48d4b1a72348459685f1196d183603c8ec7002218341d5c3ab0c7918366c2902506160de41b78d951d99146636d889b0d76226479a889c89931ea42ac89a480f301e41a18c09119501e603c84c904a601cc17288cd00f2132417f807305ca14a4345826d1dc22312264c07300f20b946bf80b98a62234203dd0251d9207a47af837b0e1501e603c834300e601ec60488211afd01ee03c8343181201e4512807b00e6432c6bf82831eaa1e44010812080f701cc7fb80790686164c6bf8531046e42542c485830afa41b203cc0790b7201ec05c902702161f9214dc53d1ac902e603d829b00f221cc264825301722332264c5990b7a1b6c35d85310e0a0f4411b81fd1e6a037a14dc07b0d162774439407b80e6255c28c807b04a601e42e086e10bea01cc14d85310b26432426440b98a62164c864407b860e01cc03c8519053614c45c5823d0b7202e423c8d2d01e203cc361807b1c510a6e2e086db0d7635fc52e90dd1ea607f479a87ee817314642e086e10bea02e4298823d046e19c4598864710fd02e603c80731afe0a0c7aa829b152a191c05c830a8a3301cc2c985291b0a1a2c764840b0b1627746bf87910c1913262ae8e328817361476490ba80f301cc03c82e909920d0c3aa8b6508162362264c07300f20b941f984c904a62332264c07300f20ba42648531046e01b46c1407980f20d0c5128b650b124254469851900f1255e26e8d2d0f6901e6039807904a60fcc4aa88cd9792400c71948c581d238c4466407980e60fcc264853100f208dc11e830b03fa203c1028ed309a21b6c35d8bc920aa38ca264c87300e613241a1875516ca102c46282e911b3039c0098d82918b13241a18b650b12425451288c511a7432c59b8d82918b132428cc34316ca162484a88c500e5132603988d311b214c41368c0f12ae11b469685830b1615f4270882303d2132428c82e505fe084c55880150f4d146628c89ee92af2364469826d00e6255c172830313dd255e46c853111a603a4607826d04a6255c4f78305179238cc66d8e51214527be5e48daf1c65255e03989558506146246cc8d300e60fcc6bf862f11af432c6c148d380e6232c298807911a33b8411b48cd9b3e3372465c7b500e523166bf8f5519420c2c0ca812080f314c411e82e5060e01e41854153891a005407281529107001c17f800a8c7b369c31e487992aa037a410c5cf05060b9457f88210afa2d9a410c28305ca3f6a3dacff71afd1d1614287448f2f164c43c82c28c1b173c1728f550616059430646a395fa001a31ec9f12219167e86e8fef10410eae1e8859b0e0a16e431e90ab0a7a1d72039c0730b720eac2cf814b144a1ce44ab89590d4619ca2cfc3ab0f6a1e5c298859f110623146078ed31fc627fa462c3ab0b3e1ed444188bf8b8222f637085f511573c4c06f4883940228544fe8a112036282a3dac14b13ea1e5e1d580730b3e0044874459f915601cc0a58199075627ac4ac43b5868e0cdc74b43ab910627cc1d5859f144a14c41da889c8b3f0eac0a589f313de220c29888bf076b167c2de86e10bea155460787b48757) (ReplayFast.packedGroup 6 0x1b8c87b861b07aa34047218106883b01e420e897708c225ec22bc45709323702230c4531caa16547a78b89090a3eac7388e4f09aa14ec4bc845b893e363a229c59d08a5107603c843f12f613b472a85b90f8e20a420e81a1056644f221fc0791c9e16645858327065a3db472a441d883a1f1a1eccf6d0d9a2d9a1eac83308c61e621e8c82d09da20aa1ccc8e905ae20ba1c2c4e50e890ce6204833886531b9c2e243218692319a06bc06b01ad05860b08398860f443486e41478082051a15ac5a31609098609487fa807f0cd401f41c582a205540658bbe830b2aec22b84b6827334fc17287b914b9045e367845708c61fe2075cd0f095d01e607580791da61b842fa8117038a098406f8139056a3b4c36d86a9178a0c9c35d86ad0db21a0c6be86e10bea16647898329139237cc75b89b30fb22ef424c8a9b0a82151437681850a1210fa09cced30dc217d409c82b59e262652130c1c500f203ac08b8ed30db61a3c354819909120ad413080df178a36bc1938f6d1f1626cc2498b7312890ad603c80eb022e06640e289eb132909860cc8ed30db61aa406f907110f1071603c80eb1da60e1437041ab855e0c3208bced30db235f437085f50db61aec3548599042a045c06f8b79064206ac4468727105626344ca81c505a23abc8509003093609820d5c6a901be2f145bc803706520c1c15a8f1313921d1c06f86bb0d1e43544df81ab175d0c8676983210dc10eae4b582d1106d098624e82610c810e1619080de82733c4c09c43218a5a0c0e1368f4507a904e64e484ed1349045e76986e10bea1b6c35d83f3022e037c09c8303060f3c4c719430381be29740fe90a121aa1a6a09cced30db61aa45e283271eda22e44d98e3316ca1634183411787e63b4c36d86bb0d520c0c08b8a5d03fa037c8508138822f045c2cc8e2d11521b52181c3f31da61b6c35480df117204e64ca90711349045e41582d112bd03ae03c80731da61b842fa80eb131e04e418180df1e2627444ee82db039226e47bc838b022d0c0e09c8073131e3b4c36d868f106a0c0c4e180df05a225a47aa89b902121dfa181c5951da61b6c35d848501be0b444b48a5d1f5607f44e890b70a4904e603981390537270c3f48e21137104e609c807303320fcc0bcc9eb13a104e603988351da61b6c35d84ff02720b444b44139906a267c2cc8a5d03fa037c09c89d120aa15ac7ca87d282733d5408482e513ba1adc038817917aa04e2075c0eb1da61b842fa807900e6270c14d89531da61b646be85b904da096c16c8de113710a6e45589d081d701e403980eb053606642dc8ac281d701cc2dc80eb0537274445c80de81d7225c136853f13ba410445d408b96f2037a03cc0eb00f2022c14d830303373b4c37184f70336225444984970f42118c25b43079fce26fa181c08b00f203ac181830708e60fcc758889c860f0a6c0cdced30db61aa40cd43038f6a01e214dc29b11da0c8424687b108c6037c76986db0d5216645e283271fa623a424c8dc285371ed423983f31d6223d2075c08b00e603ac76986db0d520a6c0cdcb7b01bd03ae2cc88e511ce1b5423087b0811701e403988ef10d2066c44b808b01d5066e76986db0d1e43c47aa898f133e04244dc901f01bd03ae76986e10bea066a045c4731d620fcc4e8407981d6022c03c8303152a225487688911a6e224a181c073011603ac1c2859906060c1a1c2c079011603ac76988ed0dc613dc2dc832121da116c84f432191da218c409880b11d50c1e44b8ed30dc217d44778869033740548788f6113a103ae045807301d6225c446889509da223a075c07301161664075830300e63b4c36d86a90b32239447385af065a191427940eba212066c477408b811601cc075829b9da61b6c3548897111e223483880de811701e4045847321f2207a045c073011606642dc82af061a0fcc863408b9da61b6c3548599033623bc045885b1eee21cc36a419b9da61b6c3548869173e0b5c7bb832d1055022e646881909e501e603c808b05362a52045c5991da61b8421780730336022c181ce1b01bd022e478808b11bd066e76986e1085e27344a9808b8496037a03cc079011603ae2dc87391529022e76986db00f201cc2dc82af0e720234434808b0d52071c6de819b193d022e2dc82af07e623d4802853d11e101e6039808b00f203ac14dc0112155096e157830681d7022c0398079002222048744079a20616642dd86db0d5201e44348f77065a216c6468a2310b9022e2dc82af01163a345ba83f311ad022e2dc8073055e03a42cc887301d611b404581ed1a363374697904f03b6428a075c07301d216e41578d1900f6336a045cccf0f7501ee6cf82d7191901e62dd86db10d21aa461284f3191a0b5c478407380f622b403d89ed00f6303c562902b00f216e4813807304ea0acc6a3808b0216096a045c5b9056617642da84dd1ac20dc479581e506063d3a03dc07b00f2022c19080eb06863fac4e740eb875601e4075808b0b72152c38283d105660a6a075c3d907560c84298808b070a425427080eb04a618321c2c32100f216e404583ab00e60d1c4028d2d070a1b0a1ecc3210a62083c045832100f601e42dc83ab00e618bc28c8021076a03c423c829d1ac10eae190808b00e616e43168c3f075603c43f243ab81160c843168c3f00f201cc2dc83858566))) (q (q (ReplayFast.packedGroup 6 0x2d4c5a885da89af135426b48138b2226c2321c0ff0c8517ae22385ea8f77204c3cbc5830a620d0412b46658cca123c29887bb0f2d199603786648f770cec36f87bb1462032c7b447bb891e164c2988091014e176a332c3410cc91e9676885da8c1b05fc30646e788b21b9a3cdc5a30a763f0a303c4990c0e2ef23bec45508a21f4239bc7bb182a3f3454246878d0e227a34dd0d903a11a1e82888f68c83404c23c461380f21e921b4c01f06d210322b5ced30db61aec3478497071630f45d786d705b215ac0848fb70319183622f87368bcb2ed42d4c3711689157e0e180788a8f0b842d44427a23e01ca212d0130fc910260e781cd004d0f3e15485b1056509962948ee704d108fe343879a842f30b426f826880a3014403383bb1d0907c612081f1188507960aa815101960f3a0d6d13112f9045e238880a81cb039450b8cde81cb04040828c4a807f13cc2da803e80fb012c0228ed6807f01f4296803f091a165407285c10db61aa43348327155e06b2072c52d091a165422780811bda1df42c283270fc2416c08b407d807e0fa42ca84e903a601e472289f7172a3c1c2278ded0b323e9a01fc0e301ca0fa4279859509d216e40f28427047e01f4159803f137a21245a6821319da037a01fc5b909d213cc1f481e5084e01f4159859501ca038c11f848d180221242af81d5007e346c6a38c6f03ee29fa01fc0e500ba025401f407d81c603942ca82650a8e01f20f2c3e909e6123427485b9042e075c2c281e500f20b6c0e941e5891a075c20484070b0a038c072859505661a6c0f28a871b4a025404d8bd0842f038c07283e909e616542748425042e09944de88490c1a179430980268c1b165407280e3084a08fc00f809d103d0996071859500f21b944de860c842f165427980e501c6109411f83e909d216e42a3807d042d08fe2e7862f0c81085e159854709d2207c01285190426085c04b84691d7d085e072848d0b2a155402e800b0abe31bc6ab8d411a36351c018823f042e099240fc425091a207c2398d76903f03942ca85e513f6391c1cf407d80f21b940e9860d0a322d2c1cf807d1f412066236906a87bb114424c83ff07b9204e2c987f8901703e407d8015012e0172404c45508b2230a13cc09704f118b604a8d0b0c5a09e2402cd1d18e607cc69847fb9a4631dc0f98d3a817f02fc13c420d9b92078a090c20d02423eb23fcc52f1b0d1f7e026805118d51efe1a48f7e8d3715fc34d47bb950a14f4851479380de01b46768792854b01742838e0105491ee662f8b5d16b11ed63df8ae28f4f08141a78b64870b08241c2477f81e22e9a05cc3430172095a184c4751bcd067e0cf83088e8f137c3a34453892e114a36fcf1b004e073c36f474781e2009a102c53109c20734102434f8b120d3c6bc40b38166278239bc73710a11d162498dc48e6f37746ec47338d2a1b0a393c34316c91c8e29b872e8e3316ec37085f520c91c2e4be81870fa51bb612b82c300961faa373cb291de51b562008b2489af135c84687188a8b28846ee8808838f224c0e388ea84bb16341428287204209742a280e68d9f3fcc3d8403b951200ea366cbdf04d11ad623485450d4703941a28d668d3716242c689928d1736fc4b8468391ee0b3c4b84681837a1e9a338d0591c4919a65e280de8c8f127c7c043e5818602841f282768c830a0c122463d9d4a037a31bc06d00d208e230dd0b51c823caa2e3c4a90b8d17c6104901682a701fc0a9455d80da31722a2d0ad206d13fe3278cb9197d13ce127814a88ff0de46b042f3946e0b3c49d424f8a3e157419f81350aba147c12786651e7e0dfc053847e849f147c1f4813505e6157428f824f0b2a173c2478199210e176a127c2f3026a147c0cc855d0c4e3cb406f84f309fe186c12788de85e715742ca81350a3e16e42f886af0a8a0bca30dc4f311e90bce2dc85f10aba04d42ca851f0d5e0bca2f8c51f07d217c406f455d826a147c247855d1726064478c460d8a321a7a2aec1350a3e15745188085091e054406585331e1a27a4798455d8aba04d400880df0b5e186c30684f309fe093c874461b87d2147a306d10d026917c66d783068b5f1ccc340455d87ce147a179c19905e515161578f6a8a3f107403c4519804a39fa1eac1c307a9057637184f70dc217d436d85430d6a0572230c6691922053a21fc1d300f104d609a843f0a32118424585331e6d118621f8ed30dc204d406f86db07d214cc77686e309ee1a3c33c84c91da6037c28c8135087e121c2998bcd0dc23bb41f485b908c1146609a8ed30dc210fc29980df1dda38cc1f4843e826b04d476986e10bea14267a98f1321b913fe76986e10bea3c4c48744f39da61b6c35480df09aa2de487285990a7637aa09aced30dc613dc36d8679087e13fc2798d7f1e72222c4308f77220604d464044f39da61b6c35484f289ff0fb421f44f389d232345bc8838826b218409a8850899320ec4df89a51392117424dcc81168e04ac4284461855e03a45428b4288a71264433443f820e10760e1859912250f566c480de87a316345b24107820e01cc72b807900e625f4083c079020e3d32174c2e91dad041e03c841d05aa041c41783d108ae3a2a1e8c4531caa16547a78b89090a3eac7388e4f09aa14ec22d8830820f01e420e82d5087e3a2c1e8859905aa393c58585bd064e) (ReplayFast.packedGroup 6 0x111622283e71e59111631383e70b5d11068208e03046d10ce76a8e750615108631590590295103e2a0824b201a3c421ecc29901f10f5662b82c287a71e5c41143bd813a154a1d9c2e706150e962db891e80570aac01543838d9e1f4a015c02b1a5d0df629d84d686c340ec6018c70867b116424c9028866712343c1428181ba252a10bc95903b62272108c21b21ca08444d28217050214dc31e833d064e211c39789b285033b4c36c8d7d0db61a3c10d896f137e08444d28d8116fa30bc7e782dd12b227244d9898305020e0c199869901e212240cc81091ec50cf610b8531176a18f2140c2170a62164c6c082d9000e1f84199421b81be0a0410d82110e0a170436d86790dc613dc3478217060e199426442818422086c4e489a5137e406c4ca421b937e086c10b8ff502960a0c7698fe713661b646be86db0d76173c2c98749162e39c44eb866509ba37a4140840900e5086e10d8489066720ec2cc8211134a26fc74387d88437085c2c985cf0ff243542cc8995042226944df8401043606642de86db0cf21a3c23e84c10926113c835421b8b26307486e4217842e27244e88211134a1f6475a8742842f08444d2845d0966274427685c1132a1b6c37186790d1e1aec27b821704360c9c06f84d5060e149c264421b8422269422e84c513a1085e10889a508ba0f544e842118422086c10b89c9132a037c719856b137d086e10d89d1091a0ccc3c189b28667085c4e483071faa40bc31e421b8422085c4e4821b066626cc03c81c306c2037a199c21713921f6423185c10db61aa46f9831f864e19a210dc2171392260c10d89b30fb2061c23185c10dc613dc25c84931be6433c1938bcf13ad086e4c1821713921f640c38f47137d085e10b90ff043627447b683270b32091e58580de843716fc87f8217937e08442cc821713a23794279821b220e01e488a80de84371b6c35485cf05060f647f389b2842f379436d868f0d7608444ca874901be43547ac89d7205e23d4871833d1e6626ca108c2110916165486e90c51c65084676986db0d761aa42cc80df042227445bc83ef15a108461f38665060d080e06f8e1b0f4103863e3912502961f1c06f8203204e1f4c2dc82b309aa3b4c36d86bb0db235f410385370d4a084416c8c3d1ef63574676882101c233ca108c6fb17e605b47af4207a1c2042c29182d90f8a07f452d420381be070c10187d309aa398a101c5b905662ffc600814b0b6a1f1c37d84dd1f46012c76986d91afa080c29b90e102160b643e287291fc20a0c0d7840c84073e8c26e85b506de143a0f1c25f0f4107866688cd503e631320eec401084106b60568203005e182a0c5c31f0899058603f823882170b746c040d59d7e03dc06a81e2816302c40e982b31a3502c67fa81ad0162097c7fe40b19f0e3fd4021d00301bd00ae41c89d8804b1f94619400f8056042c697828f016231bc012800f195a062c6a0402b8162002c03a816101e216dc2c980430d860ef46fd81d1088e06d4220844907660e02007c025016231bc0858aad00ea0584697828f09d206c477e877f195a355c01588b7210230a42fd85fd1a8e3574726838d048207840ee800f06660e8410b839707a620e2012c0f302c23d7c08580b1151605841038017004a3c6c2f58099018618fa103c16101e201d410381cf0e8e0ef2103c10b155a05843bf8d571a5e02c463781f5151601d46ea81d104ea026402180470aa2205c66e8d650e6e1ea433a84191ac2111441c87ee8317062c45b41618162042c55682071a5e01b46a0824718de01a465680a500d633cc0378d5d009e375421b821110721e4c676844508961c046b08d6308c60582108c09d02162ab42a9420780de01b4387878f151619b4676410b80ea02c40d782070a020d9c63f87df021601ac036806900de32b46378d411aba356467980a5062a0eec74082a31aa2057c124410b8b26081c26e8075035e31fc058800b081e2e9c7d1810a840f1b2c03ac075204a0de403a902507e636141b78d931d9901d685280731baa164c108821b11b6237446088850216276426d853906fa081c10785890b1615f42ec8783118e233c200807502122cac457437d9baa4294039821b02162764460832711b623742828bad0d8210cc1d2421b821642940398dd515ce02c41be854b04350df685280731baa08440588275013215446538c9903da2974341421b9a9a31e40fb8d2484233754852807301623c6c6048d2d064e134426e89d903d2086c038821111b6237446085050a721bac290421b8a623c6c69684dd03d201cc4ec8d690476094c0fe821111b6237479a85390d761b1c2ad421195ce152c65340d180d201b459b821b0e3d02c61bd80d11baa0acc75d820f0bb2429460480b11baa01cc10384e10b16034405e805d1c121ebc1808843002a0df410847af82aa31a21bed07b024109de13b830c81a33aec068837b040e40ac27081e881a3034475d90a500e6375405e850d181209dc2ef889e81a33aec85280731baa164c8128d85204e28941a3837d0b12160c2be8d9b10521b0c07880c901a240cc15781c900ba053405d8c150bbe0fcc3d78cda90533aec294801b105120fe0a582ab107d210e0c48682907f24bc6a84839a06a3592414c20f05860d1c28680950d8503960728d0490430b0410940cf81d2039c06781d6903f)) (q (ReplayFast.packedGroup 6 0x15921f8c3f111a9128e00a83cd04da1adc71281491e4d0fc61f885311f460abc1b78b44886b0abc1f8441b873a0bdc4e4810b086a135c08582f7139209b4296873b07ee30fc00a900700ba14dc1f180a70836208c35b8e2502923b845c3443593860fa4262441b873a31944e5439d89ae042c17b89c9183e37543d9434185b2096a17bc0df05ee042c60f8c4713950bde44a89510682272c17b89c3073a271426b85311f6a0bdc4e18341139625441ce89c509ba135c2988257064e414c36d867919d226744d582ed1b750d0626b82f7138614c444a83410b5a2ed42d4864c868327141a0898d083625421a0c4d705ee270c44a853112a2155478d8341176a27140f5853903b6152c69e434185ee0d044e142f792a2042c12789cb0b220bdc4d585ab086a128c4c6835b138a225420dc41b0d65128e26b853309162f344b382e1094510d64d58435131a26ac4ce89b7019e1df42828685130114164ce84d70cf213d45d18832886b267426a877d08690bde085824f1baa272a085c97b0216272406f889504be400c4e58dd501be0bdc4c689b70716042c4e489ab191e2b4c5b944f58cf21a3c0ee42f792f6042c4e484d701be3a2c332837d1385042e06f810b138a0bdc4e18505135613d40ac835b089e26741f489b7191e26345b98dd11e8513d626b810b138a14144d585a301be0bdc4e184d512f613d44e5450581be0bdc4e184d509ae042c4e2897b1baa272c2cc84f59da6398c12386db03860c9c35486bb09ea26342938e8a89eb0e845e58107007e267217bc10b138a135c78d82f7135631fc264cdd509910bde08589c509ae14b47da899d1f460c9c42389cb06f20562085c2f71396052c17b89cb1da61b6c35d897b01be136c2a08523021636040fe8f9312cd0bde280897b09ea27242828c41119239a44a889670506037c58b86bb0d8e0bdc19945058dea17d427a89c90a0225ec06f8a4b066513d64bd84d709ea17142bd82db1d1513d66ea89ab12f626741ff877d191e3dcc4a88f1f0e76430c7f044d790ee0044401421984323baa262c0df09aa272c25ec55f1cc5111620386b488370e2c4db433b86761b7a1e7c1590a5216a47d143bf83b607b469743498a7a3f32199cea50ab1078e29d860682bb39644ef41378eae01ca05cc5290171033e1a487d903c60ccc3ed80e10fa60efc0ae8137019d0efe222833386662cec0f1433383c60ccc19487d286671e841a487d906661f5452886d286670d6c0f1413781c21f4c0f183490fb20ccc09b41e3879e1f4c07087db0f9613143e4832d06921f643d0841b05961f542d0853d184a12f475486a70f8617841df8e9303c61f1a20dc3cf0fa6038420d87da879f1e841a487d909ae1f1c12f83cf00861f6a1e7cdd504060f3a26bc4d708361f2c26b87cf08020d243ec84c50f9237541658a510faa325406f44d78f42135c2278593098a0d243ec86fb0fb616640398ff90b5e11f43ae87ed09ea1ec445290050926073c0e685cf055e2c2414185890fd513d63a2906a89af135c3d08dd5079e0b2c23b8f5d0faa16c43e181db03da34e226bc7db069222fc3ec44c5898a0f9c1e744c59baa11161d083490fb21f6c07084450fa513061f9841b9baa0f3a1a4c34907e6106c1e743498692106c26087db01c21f4c1f98fbf0fea3cb426244c18f920ca42604349945a1f6c07087d307e60d247d187d51da61b646be841b0fea24a406f441b8df637543ed80e10fa6164c29483f30836113c2d78407212e37e45128f512126032434f441b9baa106c3ed80e10fa6052c264c2b3001d106e6ea87db01c21f4c6f286e309ee0fcc3e8852908360fc41368c6d0d71106e07087d30a52164c3d88863059e3ec43e243cf8f961f443e6877d07fe0f3c26487d309ae352420d44d7865a0fa43e444c98f9a14a434486791b760c9c5da87d501be150430344c58faa43bc67543cf8fb21f2c3e6877d0fa211f430342039eba0f3c2e540e18b72038406f84d504061f6473181c307d201e2101c5b901be038426a82031cc6070c88b853300f1081e24390c481c31f6c3e384c50faa037c26a84f31da61b6c36c86bb1afa081c29d80e10fb1131606f84d50fb613cc26287c71eb61b6c36c86bb1afa150410344c58fb63d6c37085f50db61aec06f84d50b36362c0e182030a82148c0fe853f1f961f62101c7db0b32080c3d844c18fa613143ea84d30742037c2a084c90fb6130476984f30f8e1b6c36c86bb1afa081a264c4c50faa037c2a087d309a637543e6845b0f9d131626484c50fb113263d087d309ae1f1c12f80df0a76400c2ac87db0d8e1b1416586a91afa1f445e290711af60c9c3e587cd1be63402262c7d30992038426287da89930e8426444d787421f4c264c4c1098b0d6c1658dd50f961f443e687f50efa377c45144c18a3e1f6a25ed0bf143a30920f1c2dd05be037c3e28a990f8504de3e488630a621f443cc80df0a76078c2ab81370d9212f436e85af1eb63ed43ea41e38a76155c363854321d60e9a0aec0cf066601cc2c984851eda13d45e688a4819f1bec3e6859d019e04a41a1815d0f4e1e843d8847d0eb905763e6859d0f921be43e88f2d0b76057437081e30bed033e3e68073019e1f4469b87ce819f0d0c242875508e6011c067447d8a76037a224c19913d511163e48ecb0faa166c222871901bd) (ReplayFast.packedGroup 6 0x123403580f3138e065c70481e706c602820f3c62700f2079a106c469008a16dc20385d10b06174c84d81d72042411c0718e7d1c1207820d0c4690c4e01142db84070b2a433c078820d0b06426c80e8841000e06847008e08841b11a420380f10c4e01142db859515f221241068217088a091476090211eaa1764041421781e603c48678013013a039c20584ac841b172487b85d9068a101401341e78a9627645738d711976329c30982b283c3068418b8da28107020c17441a18016387c003419f8916446a0c8c817068637cc31d83431be6205c313800f008a06445b384e10a6201ac17490bd12a906462e9878282ab139c32e8083802e1a02035c46b0b6e1932022c06b008a0a1c142828308d243dc6f9819101cd01ae022806b050e0a14141808318a2039c0f08f68808b011414282870d560d0c1428287008a01ac2f7807d81ce079c2e4404580d60a1414180830092012c022807d032217642358155033d020e203853301060d2c0238ed68323101c81085d9091a01f440a82c505d101ae035819108ce121412e4191850a01ac0c88445034106460c8806b050a1112035c5870caa01aa0f3c5d903aa1012035c28305420a6403541e1850e0a0c0798df4833f041c345419181e60a8414c819e82fb0cd487b412f820e0684159812f1a5e33ec67a8c5519fa325c0f983a3118104be0be879c80d701bc036806b15721d4c6ae40fd8be20042072c36702dd02660c8830a806705642af8de7086e202c01980e503ce157c21b8de701f610cc04f8b1e812b1a5407c40339bce157c019852910b210dc07c87b30d2900ce02e81e70abe10dc6f380330b51017602e85eb01f9017609780fd091a379c32684230b0215f42d689070102408404c81c90a1a3b8c7728335012a3f445ac81ed150e017416081c08133379c12b812f0c9a16b419a856d01fa123421190210c9a241c2be85810af604bc07281e71b32379c2c8830504c2030c2b185ef07f602645438229038106ce0d981b11e8236e207ec0fd025f0ca42d540fd8abe03f41068a891c1e10dc0ac860e81fb0dec6f38d9903ce085c130830504ae0d1483b855f0502056407282ff086e03f481d83d304ce04bc201880503c208fa201c437093221b20f0c43718ea078422c810310e215ca10bc2171bce098210bc37b042d0a062af8437095203966f3855f086e202c0728403090a176416583e10abe10dc6f382810b360db2140cde703ce157c21b8859070200ce01980f8842f145c12b40e58806132c2af81e7080612fc12b8de70ad20c2c21b80c30f7a121424485d905960fcc1f0907f0aa214641f982cb1b5a03a421b864d0b0215f40c48ce701fa03e406780e50b96171441b821705020b84425421781d2085c2c445cb81d2306c8518ce48b8b10dc5998439186d15a66cc855f086e1862201cde70abe10dc20141e787ce157c21b84a903cd09860ac81ec83cf157c21b8de71016157c067841b08b2098412b84371bce03e40108695191e079c63a42618ad2123c24583e704c2368432642618abe379c07480cf0836116421b8c8f19c20a0413085048ad3157c06783e70836116421b8569191e12a461844039daa41242674261886e100c13087ac8b3b115422c899c8adf03a40e48ee503c90d6e0e48ee51dbe3c740a8425784ae157c067856f08b20e741ad88991126127c69a83f3113915be2b7855f086e379c81d456f8b8a095c2b7855f086e379c601861f0b3917162b7880c84af15bc40685c50abe033c404856f04ae03a46f380cf086e106c0bf8ed519951716067856f0abe10dc6f385c5111e221c4068b63092603e407d8ed50b9516762af84371bce03e476a859d1665172e59984cf002a025c24380888b8b033c2af8455111d15be2b7855f086e379c2e285ca8bd737245f745c581f21ecc2e245cb8ade157c21b8de701f640fc219809f09122c7a2e2c0151cf115be2c8856f19261abc855455f8abe3d9444845bb87e612422d7c1db1a7916ae6d88dd51bce03e22d4cdd51bce166c307459d81f210cc00a90768b37008c07c4589819e16246244217842e076c412853d1909085e10b89d68b13334c0828cc485031f0c14088248ae731840808ed518a515be2bd864c8abf3d942af8159135d15b60f685168a33146466c860e8ad70724308823c8abf3d942808de703da366430c8de7129a076c2af896305c234ca2afc64d0b02379c07e8266856b116415a455b81be311c79685438b720fcc093425984b2097c48a4387880e0e1a291ca930b8914860bf833c8a0b11645c7405d9c0a0172260cb7907da157a228c25f20050d36170834c84af223c06e880c841f11446a4419d913a1304227825708ea1a2433c819d064e36ec447419d8b4612642948437041e0ad430384b705b214dc35085650ade317c840843d033a0ffc40e425788ea14a4260844f0d1219e428285211b760c9c12b857d0a35148645082df1161141622782b48983113c1948c1f0932221c260888f07fe2e3a0d6c1f70359139606e860c87b30d0c3d343d381a60f620b7c4e51fad049e10889de824715cc09185d10ba62b0434d822f198205bc09381d507a63b72190cfc70641135e2348e1887cb0b947aa81391d8e046c1f2440d8be615b47b943698b9e13742c985311e360f5442a840d05060da20f8c02f1d0607c2262c2251d56)))) (q (q (q (ReplayFast.packedGroup 6 0x417464c8ba519da25020a1c1430e5e053a0a1c1430a6e13742138ecb1e5605746b08379208a30b46ab90c720ba32645d28cad0b8237ec37082690bea35742ab83a312390576007855a8287003c0a1414f9036050e1ba8142828b16d42a7850e8287156c6b0414194da299450c8a72827f14a4770412f83fa02ca092c417168504060b38c8881cf0dfc01940e5879605c2065c2e702360ecc0a781511b9a2c640c64083891241ec5ba906b0cee12941fc911081030cb4429901e80fb2f5c5b0406b89ea1ba2033c0df132e20f44e0897103fe23da031ca8318362762030c17b093a12e202fc05f00c216f42cc805e80c3018403140659eaa0b9435b81651ebd018e02f85b9024e0fcc36d841b0d1e018c03386d70e69018636d80df0d760194033852480bf0204392806b0e960204041805f0e4a0b4c389405f8196204c7bc807d00c20394641806700ca32944a182c1195e017c5f68c9b01ce32cc254810105f21bf2073c06700c217741e68cb480bf01f403080671286019465282c1195e046c2e7805f095a039c6598fa5181a04fc6548c9b05f61d7c24b87608203019c0308101088632c2073c06100ce153c2568cb50bba32ca072c0e70b9e01f44a181430b220392073c5cf00fa039c1cd809f064a09a41918be31f3204940a8848d1e1904960a18fa5028a057409740e797da0e6a065c725059a1c8203ec0cb024a0214031806700fa0b6c0a080e70ed21d9c3b286d70d2610c4356876a81cf039c39e41418a5a018c03380651ef633bc115885906f23022073c06300ce0184073877b133a1a64196885281cf1cd4031806700c21b5c349842d08620ea4356832d0ee101f60658141010a0e74033807d01cd050603180670f161d8c3c281410dae125c34984a108621bdc5ad875105062fcc16482d904561e342f188ad0e7d01f6031806700c20e9c03e866f176e1e020aec17d02ba1d8a0bec06700c20e9c03e866f0d1a1dd20aec0630f0a1d441978776828b164403380650ec21e243c5852508621bd41668ec512ce1d3c2d882830d9905063b182cd0eb504be033876d01cf1dac5b78764819705142c880cb01cb1ac42ed40838106032e0928ac10b9e084c791409388ee00ca041c6b1124d02063a58735010200cc23a872c81031ac4019844f00c6019c03286991d2a1a4c193843101be1ab439e8e11176a1cfa03ec06700c20194398406b85aa1c0a02ec85f148e060c539404b9e06196a022c533033d007600690fb003a17240418345008a039c065800d00ba04bc025824f13b2168419a83270b2a1a2c7d58ff115ce0b645cc824f13b21a9c612401d803a011402e800d025e012c1278083068a0cd4035807d004e06cc345406b8bb2003402e812f0096093c02280830c4e01ac11e880f035501ae136806a80fb00840418343068a075200ec04501060d141a1801d003601f2022c04505b60174006812f0096093c035cae70a960abc6b2404b825e0174006843501060d0c097805d068a0cd42348627080e024c03585c9010217643da87d3020e388c4e1846301ca18dc7f28db1009503960728d6080d7152c097805d01060114313800d0b2a10ac03582af1aca2b9c118807880d7024c02e80830686189c3da8083028204bc1a28335008a11a4313800d080e1654035815d150e2d0431b415d836a01e20aacf01047901ae0a0858100d6189c049805d001a04bc0aa825b1d360c046e94155825e017400681aa80d7038c097805d01060d1419a800d1b9e01ac15789d506190506041805d0686024c31381410f69024e04183451706024c0aa80e70036360a0aac12f00ba003439c41418b9a041a097c083068604bc5c6805d001a0d1419a814102aa111449a8fe504121eaa0aac05d1d720506006814a825f01740418343064e0034097814b13a504be093814b13b205742a4405d88d2003402e81a481cb089417f90088107020c87b840708d2011c0648bf08107003407281a5001a135c7e985d90c4e43dc6f9808321b608ec0f78f6d01ca2a2413490db1dc604ba072c0830c4e43dc7b6846904da09ac70487a30701020e7e985d91be6189c87b800d047a32ac04b8e2e80d7009c7f2902c8097373c0d98026808b11a400685d31fa615ec20385870b06426c1c38373014d00362038045001a189c234806b066a020c1348007009616dc07881e1053a0a92041c00d0b2a064403585b7080e3a3a035d0f71be6011c823400d832201142db84070b2a0394035801d00d21f9c006858e80d703940418df3066a101c351815501c6065c03585b70b2a009c0a08b3103720acc2e8884d0015050620380831be611a40a0836f1765050631380831be60aec20386a3066a05540718027032e11a403580450b6e1654079817d037a16dc48f82ef059205041ca823482fb173c0f08007154e3822072c0831be60cd420386a302aa038c0be80e5004d05f60cb862d0ab9020e0aa8469080e020c8109046810705542348627032201142db84070b2a17642e9848516ce020c14a817d09ce364c0c5417d9b26433a0aac4690c4e064402285b7080e16542e4817d21ee37fc04085d90ba60d1407884051e7605520cbc4690c4e064402285b7080e16540d0820d16ce065c2e4817d010217640aa41978b2a08342db8627008a1b3420381a103222d9c3f38bdb088a06f429f8a5d0376) (ReplayFast.packedGroup 6 0x27c02a40bb8176027c02a80bb0b22175c2ca85d517fe0abc0b680ef1ec603a460a881e817716440618593024a1a1c54b80a101760d941e68f7c824b019c2c98ba11b6203da07fc6590249019e07f818300cd03fe0be80fe830715d481140ff97fe164415740f39c6e09e204ec5930b2a1fa40cd87b680cf027403380bb8b22152c5738c3a813b019c2a58c3b04a643bc04e804315c902762c88ed30dc217d4199812680d301b4037809d17a630ac2a690611875019e2c98a9700ce01b403486e517422f4c597821f077a1c7438d85411875019e07f80bb1c120dfc07980ff030610dc2b885790b2215dc1bb844d079618a4138891f0556019a0cbc687167103ce54b859101e60abc67140ff81fe2a5c7ab40ff8b22164c54b81d30306175c2ca8197033a033c3438af717222c745b880ff01e62ce40748b931ebd067654b859307d210fa0cbc5910b26074c1578b01172234bc34381f3049e225a0c1c1ed02fb0a7c5ff417788be01aa03ec07d168d058606e854480d7125c0354149871619ea09fc4970802248a097c1db19ad047e801853b1b5e3634129812e81e314ec35e86f30e2d02a6054822304c5036620d90af1cf613b40b8401f89122e4a00dcdd507e612a41f1801f003600cc60f8dd5079e0dd40f683f30aa6323c60d87ee81a7067c697401f803614a400f8b6d17022ed4813834703a1007e294801f176a13740be401f803614a400f827317d2065a03ac45310d9007e00f806380661f0200fc5290aca0f341bc8fa30aa5006e00f8dd51cde033c03185830056208c0098529027e01d42b082390c3a05840a4801b0afa3754326837f1e3613740f4819d1a12313c07f8c7680eb018c26e857d0c9a006c0d0801307e637541ba8f1b03d2323c60d90f280c70684822806305520de46cc4063a08a16c41bc864c803f0fcc20d401b80263c6c0d085310036007c04d809f02ee420c77480071baa20fc2c986ed074a13740f4402b8342004c5c4401f87e612a41f9801f09ba0dac256401f80ea0fcc0d080130036007c2568def0d960e9441f401f88863d9200dc0131e3606841f9801f00360364264828c803f034c61f40139e3606841f985930056004c08f802b1a1e007c2c983f303423c6c009853106d20f2c60685530ac9007e1f9802b003e343c694401f80560fcc2c981a11e36047c009c06d0026007c317806301b3026c04e84ae8057173c78d85310b2600ac06c862f05061bb426f818301e210220c1c075005503660158075005603645c583690a6213145c581a10f56047e1458c3e81b306841128c7b2215018e3d5858b0b023a64804809b05e100ae298802b07aa411416185cf1e360cdc031811f1fda3fc48048c3f1fca03645988af52081047e0f48e031cba003a031c06300560fcc80990b10b2612447d5406380564114031811f02fb16b40ac83710a29047e82281a112723c6c1da83e307e6047c04b82eb08420aac21286410dfd047e0d0817d05e1018e0159045066e14c41ea82c30342018c49c8c3f1fca047426282c880c700ac8228337202642c429883d51e3606841f9811f03663cbc1b682f101363f940c18062836718bc01590c3023f411419b853107aa3fb47f88c3f023e3d7a015c5310b1613740158189098a00ac0d981b50342289485281831d7106d60d08955029506ce2c5802b04ce373c860402b8056027c2c58dcf1ebd00ae2c584dd0afa173c2c98f670055018e2a98dcf012e0bac21081eb00c500ae26e858b0aa6373c2be81a10a6215941378b6d20b2108428d802a833b0fcc2aa819d083506ae36c8d7d0db61aec76d8b171c9d06964f08213002e02240aa41a187e22d3c29885931e36401c1e68c3f07ee0fa47d084a30f49060e2e785bb1f4905be0c184dd050618bc2e7859301ae05bc3f5419f8fde076c874419d833a22420cbcf570ac906560c1834e83172a3c29d8a90830707341c241379eaa2f3406c905f032a2d5206bc4dd01ae404c81781371f6a17642ad8ed30dc613dc7d4820108e605ee84f841a81af3b2c06b41718636257a06bced30dc217d406b852901be3c4c10840d79da605c4176841b117a08447d1832709ba0f542c985b50db235f406f817b1d863f5416c853704ca206c3528511000e035c1b88bf7094d05ee76986db0cf2266477889a882e305ec0b8417d8566003a0b8c3f304223b4c36c8d7d02fa05c41cc84491df505f61f982111f061124445417b9da614c41f982110db235f40bd89a913323b4c36d85310cf22ed41938ff91de105ee0b88ebd133505c63cd80de82df073c735807282bb0f9c21f405f80be3d2a0a7c05f1635050e02f835c824b017c30a40d180be17b2066c05f1d09023e02f8e1680cf04945fc400f9d9613742c985b51802050c0ae816f1e56003c6c28b9b2056303c5628d2d066e32640688ba7088e27ec06c80cd1f5a023c3668066801f13740ae8f2b001e35640a781431d9614042838c6f079a05c41a1837908fe2f9c1638d5d062a1964302817b00d21de43b98cad08aa2aaa0bdc15d029e0f340b88347066e13740b78c010b2643445d3417189ba30b40a2415d8286053c76583971aba142c76584dd09d20dd41bb836f058e31bc8159045185a355c82e8cad18520e8c545876f21963a8a0a7c1431d9613742da851110360e5c1ba836f058e40ac8228c2d218e)) (q (ReplayFast.packedGroup 6 0x16440cb4019800a00641bf8c328033009c29b8ed30dc217d4014844f004e001400c8091002a15c42c885950baa15dc3f2809d02ce113411e83d70d2d00a622780050ae216442ca857707e60ddc22685570f3d009e29b8026803314dc00c802789261fb200cc0190b2a00142eb8054804b07240024019800a00b41bf8377003230d46198c210872105a00cc5d70baa207a002c0290aea15c40028515004a429c0174005800a00542ea8565000a0fcc1fb8025079615e46c8802700da0062013c0250a6e124c00a85d5004e08dc5d085930b221fb43434029804a112c0ba800507e634a2012cbff161e00140128c35002a17542b2837906ea0fa41f983f70b2216548598437006200d45ee8be117b20c441e0816306aa198c7408e49005202ac0438b771b3a04044ed8129027a2f0459f8b5f057a031c089402982c6013400a824900522f0414f9040806b01340568c210782305c608862502c6090c07f402f802a00142ea8564804b15dc2b8802f089a165400283f30b220092017c02f186900c614e8b3d0c4500be00283f3005e001400a85d50aca0fcc1fb85d70b2a2e146ce8b9320dd00be61984b5083500b62ca80e8805300540b1814f019a090c5d44027802a164c2ea81af01e500660db80e521090016002801500320dd41bc8031182e2c3c5f58ba1184200bc2fd8e3f004e10dc1ac86250a020f041e180ef1869009e00c8b0f000a0de4018801517d62e8401785fb1c7e00b42c88595004e130c23c402786ea30841bc8c17062230d41e083570a02152c0b985010af2140c151866103de327200cc5710aee00641e483cb07c211340338c32803330cc58780050032009c014402f83ee40c2014c01517d62e841c08c2103ee02b4017805b0bf638fc18a84ab1855009e00c8b0f005a001400a836f17d62e8401881f7015a016c2fd85fd1c9a18240ef8bbb00522f4c0d68aed004e30ec28e8c2a80532e8400a8beb0baa06dc01480c1016e2e1411e8b2f15e201640968b6a805301b431f4027802a2fac42783af074200d45974019961e00b400280150bae1754280802906de419c5f58ba1006207dc056805b0bfa0e34013831d06da30ac00c830f006e207c20c833107420e8c59780b7011221bc7848f0b046d00de2ca8f0c804f0014014836f00622c3c5d0801517d607dc056805b0c0619242fe860920ce1404026802d0bae15d42bc85d5086e01a41af8417103e014405b8041009200dc6158bbb062609040f881a902860a3c0628811004e0bd431581c11c4e098a028cba1002a2fac2c985910baa08f459780b10d0e10fc1d08034809300545f580ad03ee00dc5dd824103e20a3c40882f504c602a410a8d6f165d00de2bb81e900422fc2014cb0f000a00542eb85d517d62e841c08c2103ee02b40178037086e105c014881f1856012405d40378702140403383e700a607a42a88502805b2c3c01680510a0200542ba8571006e0dd41bc85151842305c5f5831103ee02b432f85fb0c0638fc3248357062a0f046158c3500de043402e8b84806f00145d0402d800a2e84587802d184200bc0288501002a015c5f58c1103ee02b412180c900b600dc06085fb186a38fc0b583151855015e0168380806f058c02f402d80a200145878c3306de419c1b38067174200bc00a8beb015a07dc02d86030c9218041c9838f0bfa182460885d70baa12cc1f38037103e10640818465020e04a402b8059005a2e14597813d16d500de06d8b5d005e00545f581f718220c2c01b8b8480bf0f0402f405180a2152c0028015161e2fac5d08c11186a30ec05681f7005e090c0b183c500bd021e00a80ad014a2c82028c005002a15e42c885950796014404d855d1b9e12b41f3801f020e1c22028c3cb0926001400a80f70062305c5878beb1742304405681f70486021c06084c707f60e8402d85fb0bfa17fc71f84fb0c120e3401a8b2f078e30ac1898331011a113c1ba8c2100a2424418a839102be169c7d7408d8bae17546198419028e207a043c01517d62c3c0028ba103ee02b460880f70062164c2c88b850616016c3018649010e0854058405d802a2fac60882fb048615e42f3808701522f4c10a8b2f041602dc0728266806f041405685930b221654121815b05f6015c0c78975015204a4259845d006e1e1c02e841509d6107a01bcc05164e015c0438129042a0232018c031160e00dc57b40f786de00145d08c1118420434064cb0f005e00545f581f70486175c2c985950baa2e140ad80c9077630ac1d88317075a2cbc88c85e9103d0326587801517d602b402f40058bae16542ea8005103e032430b4005800a0dd46198417086e2c3c08185910ab61f6a002cbff161e001400a85930baa06bc14f904101e7378c0e94005802a2fac0568c210aea15c428a8bbb03ea00143358c3a81df188461d40c3851e0bd415440bb8b26165418b83ad06a100c6018802f172d00565ab801480cf16442ca87e480ab07240f240158b22005477c8bfe802b2ffc02a8b850b220acc17f8c11055e0a3c03385d70b26175414f80f71d7e2eec00a8db1103e09346d98ba1161e02ac32140558b2a02ec2c8806704a6175c2ea80f300aa2ffc17f8ed318222e1437085f5018603a440f816d02ea2dac61a812b0bba01d42ac84cf21662a12061c5d70b2a030c0b68f628187164407782ae80ab) (ReplayFast.packedGroup 6 0x9433380028177174c2e885cf1dae2b040a840ad815a0e242e985cf01220c2c0e481c4815b002c05680070176174c182822f0246054205dcf790ba6173c01d8085184e2eaa056c5d306021182053c0a70392434c33a40a7814e024c7638e8d16ea0fd41f08fa1055d029e05380ac816f407444140ad84d62dd40cc8489006e08cc0a880ad01ca41aa056c489006e08cc33a846d0f7102ae23880328153125c01240a59cb6003426c8672813b2af42ad86728063274401889a50b9e02747338e70813b18bc1ec8329007602740c88a5d1eaa07f4084802509c602945408ae71ded0296271802505063b4c36c86dd1afa02947c7838b14f5029601284e31f3a3e3c56e403195be2a941948191157e2bac76982830061027631782830b9e065457a409b8a66121c01b408d9aaa354c23d8cf08113096449f4005800a04da043c0050d9901ee002831880df00143574069800a30e2033c0051925017e0028fb080bb00146fb405b800a1f8202cc0050a55015e0028faa80ab00145f2404b800a163a022cc19104d00ee01d833f0c4e0d8201ec005136100ee01e803b06520acc022403b8c4e00ec1f4803d067e02c45e384750b1a317c06a817304ce27da01ec03b07ce0cfc24586270612012c02a81d7197e015c008835b004a074c254803d0fb61a1c5418c5b1a3e04145ae8cf6807b106c69b803c80af00940e98c6900ae1914646849702620e0a02bc4a9191e156c68f4055861200ec1f3844f2152009420d8e210d05014e14b8daa80971efc00283eb07b6322c7d0852f0076122c6fd839f0bb5011631383208077001401d804506fe11d4159800b1926122c29980411711011619f8cbf0096011427f404b86721d6201dc48b067e00ec025805303ad00ee245833f0a660edc1ed83eb1eaa19c452e82091e32046c01d905707f9012e1bf844f00aa14cc18483e907ce189c02b808502a6016454184e31b52094c02540598952046432a405789160cfc29983b707d60f6c7d0803b073e195202ac3e70612122c299833f076e0fac1ed8627040a19941a7864f089e0cec338868b1da61b8c27b817a80a7161432a4041800a2f3201ec8e9033626b201bc0050bb500c67f3802480533884012c0311baa00c40128329006e307c0198477135200c4019844f007a00a4303841a805300c400d8029159214ec5634029806200cc227849915de1264018801b09d20104029853d00522a4433e8dc680a728246eb8a8c808314dc2d1803100363a9c1a9843b031500f6018801b0ffa1fcc40081e30ffd0096018802508ee3664012803108ee00cc20982a8804b00144dc8031004a00f401b8033089e11d44d4839d191e266c57d894f12da0ffc4b2843d0d5e1a1483e898a806f00dc4bc403d806e25e460f8030806f00c46ea8037137200c4194899b007a253c16f801b137e0bd44d4872b04060bda01ec037006200f400d89b8807b00dc4dc80310652037c4df80310b62266c29d8f5d1baa010420d4037806e00c44a784131e4a001401e89bf083600c4012852b1ec2262c4cd8dd51352083c451403d912611f452686c70d8a1aa46be82cd12ca014c17b8bbd1352009406f801106fa2f1400e803d1315014e01b894f112600c423e8a4d059a25943628d7d0d8e1aec06f8a99059626ea020c3dd135100f6196899a806f224c01b840f01bd00de4dd803101862e6a018c9c10062052c0188c45006e259401882cd12f100de01b803d00260102028c0050a5a021424782830c5e173c2b183df1756055408d82eb2109010614189c11da61b646be86db0d76037c58b80411375012617c8e76808326e406f89c11da61b6c35d86a90b3200dc012803f07de266c838898a807b001406f89c11da61b646be86db0d761aa401b8025007a24242e782831f620044319852912322c5c4989071126600fc490403d80620b34488403781be26fc62389c08063270401b8fef137e0fa4018803709a612f44e04037807a00dc4e080311da61b6c35d86a90b3200944dd89bf007e266c0708eb513160fbc06f403d938200c476986db0d52071c0454031937200f40188b0c807b26e401889c1004a00f402080111466229c80c8908808327042248024807b26e401e83f3137d00f6018802500222592018c031006f270401ac8bd1da500c60d089be805f032c794402d85ca00443778ec720f60a0c52e8f550f222c8c08e83e50e8100a6503801b1415009e0028206804b037c418888b1dfe259416a8979004e26e401489c1034226fc01288b2805306844df8c1f0052253c44980df0a9626ec0f6853b0b5d009e41882d512f2009c4e0803308ea11dc23880cf1336106c0b089a8804f13a477f8965004e04d2014c5310bca00ca013c83111163b4c36d86bb0b720b544dc897914ba037c0fe8ffb214214dc8038126804b222c76986d91afa1b6c35d8283162e05bc4dd4019820e070c76986db0d52397c5bc8e4e802b0df40ab4005804a006400280150bae164c2c885950baa15942b780bd0c2215ac0588bff103e2e8431a807b1d8e22d2012cc3306fe001200cc0050b26175400c803d03a619fc0d887e2803300141bf8025004e105c21b80db00322ffc2c88595182a1f940028591039219d415940278032001400a85930b2217545ce8687039208f2012c0050bae16542b785d5002a009411e80190b26))) (q (q (ReplayFast.packedGroup 6 0x52c5a785b907c60fdc31586b7213204cc56a400d801214b476986e1085e006400b80050e0e00340a5884504da092c43a83e9200e0fdc29b81a51faa3d7c559886a801b00640048ed30dc613dc2cc8005015230f416c802910ca00342ad886b0976012442b402985b2001422e8ecf09760be442b4009806200a2000ced30dc218e400282d105c6194c78784fd01a2013c02680010012072c0fd40319da61b646be85b9004a30bc29d81268033001400c80571da61b6c37086d90d1e17d40258059007201bc7aa8109004a01e40188f1315b100c60df8b470a7600c203cced30db61a3c0028ad70d222d1c55d801d153901be06f801900ae012c02c8ed30db235f400285b9024e106c6bd80a5013900e600c805700720166002819902f1012e02b804b014e0572025c0052212001476986e309ee012c56b8025092e016454e801d0309016622e84b68097009476986d91afa166402b8005003216e40258ad9200624ac12983408097001476986d91afa1b6c02b8019185e3a4429d82d900b228d407e806f00f229d402581d5203616343518a9e80df0014047803b153d01660028ad914260b84748802480af005c00c80570422114406f405780323b4c37085f5000a29547898a568033001402b90af00ae001400c80a71cb5015e00c848900ae0164002843f1ee9006601c80290032052c1368025029616e41a08e90803300e400c802900b23b4c141802500971b7400284971fce3e747c4804b003a299c1c58aba80972a741c58a62803300e400c800500d20a6a01cc005221100a600289c2803300148574017807200a400c8013002d00fe012845d1bca1b8c27b86db0d1e19e424d4019805200642598011152900a601c80290e1a222405c80168073001444b4029803212cc8828028806b406c012401988360fcc00bc0351139001676986db0d52022c002858d038616142bf806f010e009400c85b9016e037c1c582b31ab900162798ed30db61aa4002806f083a041c00b831f17dd005e002806f083a041c01c80a3002e0a0c07184291da61b7400c80df16ca02c40854017800a01bc20e81070072038c2148017001a028c76986e309ee1b646be86e10bea033c5b2841b00960b344bb80df000a3c4c5de9107007e2aa2025c95d12c6061c3ee4039800a01bc20e81071da61b6c354831f1acd006605180390032052c76982830dba02ec06f401980de006405681071da6070c36d86a916f2290c00280170096173c03780ad026a041c0e18ed30db61aa45bc8a7d223a00347aa802514d21c4453740ad80960064002806f002e00740568a4514d6093c09c8f5514e21c4401240ad800a005c00e804b003201bc296805d00d202f44bb404b80320014037801700960074108803f00d228f45208ed30db235f405640bd88ae28fa056ca43004a127c494406980060b6a025c06f020e070c76986db0d522de45158025026a3b4c36d868f000a005c006806f1312191c415401980320bd401c4019800a005c2e78019223a084200cc06f000a005c00e855b1da61b8c27b801914d629c4024804a80330bd40a58ed30db235f436d86bb00de00142748017003a02b461e80691532006401f87f0815b01bc002801705ea00740a582831da61b646be86db0d761a3c35482d917e6062408481fd015a2de454c8ffb03861774083803f135e376c01240ad94d229bc779802480d329a41958a6e809729ac1958a70800b0014279403980de05c2002c06f00723b4c034800500961b740b8828301be02b405dc59901e102b610d817080973b4c36d86a9009500160348ed30db61aa4002804b865a2f2c2b38246800b02b476986db0d5201bc00b8079038600145bc822d14ba28aa002c06f1da61b6c3548069015a1a3c00b81c316f213bc5118a2b09a229e42e782831eaa29742da804b021208ac840800514de2d1c01240b780de01e2056c06900723b4c36c8d7d0db61aec03780a30b3202b405b82cd148a24ac15b90a0816f0b3452140ad865a091a034c0391da61b842fa88ab134900e620e801700de041c051852d0b7202b403482b30016072401c8db3047902b603780a31da61b7427480d90506106c06f80ad01630a4401240ad930e403c01240a380de147a047c45d09e901be76986e1002e14cc06f806f0606037c00b8533222e0842037c06f09e63b4c36d86a90116070c35d80df002e13545e283270a4e042c0128b891d220b644aa406f9da61b6c354808b03861aec06f801709aa2f1419385270dc216e42438795024e015c5c4401781be005c76986db0d522de40e1808500f201bc1f6819a80df005c1278ed30db61aa45bc81c300f2023c0378ff6811f009476986db0d522de404286d91afa1a3c27488e105a23234047841b185e3a4443d8e61057200fc5a38af2811f021400b8ed30db61aa42604085810a11f410840859da61b842fa85570421005e7a78017202227dc76986db0d522e540ab90711edd005e0128ed31e9e13a42dc86db0d52005c1938c251f2e00fc05840179c8a27dc7b68efb07a23f9a003c23910420532001c0ad0ba2000c11e81c9015a174400182371dea08f403f865b042a04540058111009e090475680071c6a0c2a003c2f506021f5c00380a30736407474e8b7f0772023a001c5d1015a39f42e780031dae02ec00b8f3c800702140e480b71c3a) (ReplayFast.packedGroup 6 0x37c006cfd900620034332803e801b00047ec8031002600a4168837d0019004e009801700023f6401880150056003201fc00d01be004c00b802b89ca01ba009cfd9007600c2003c079007e01e4015852d000e173c02d841b00ea005c0128013031a062408482830fee0062009c007004a01e401585cf0a5a016c03a801701fa106c06f8013000213540fe804b0032169416f813f04fe09ec08490848097001c01280790056173c296805b00ea005c20d80df0026000426a8bf300a2042403e8030808f018403c8058800f001c02e807900d200fa003c0790a5a001c025823b00e2011c06f80130002009463d82eb0c62042400b803107160202025c0470386037c0098001004a012c084801700621004278404b80f200fc00380850592012c03f90f48097004c14481d4808f173c0338086800f011c03690c3010a001c11382c1010e053400985cf02a2123415f807905b201740fe80df00023dec025807b004a0aac34e804d0119012e01280db0b2e02242da85b305561a740258d5b00e502262088064808f0b040428f69010d001e03c803f0026082403680850a5a001c86180790a5a110415585df0015001e11581d5008e001a02ec52d00ba021e03c803e810b0fcc0b480790182068a03ccb4f04da401c1fb83e3014201e4311809880f314b41fb8b4f07c6028413683e907e606946ce83b280eb01a417a803e80d301a47b080608087010c5a440018002274a039c001028101be00087da80cb00044ec4061800224d202cc0010d05015e0008c68809f0004345404d800241a2025c00115050126000825480870004573404180023e1a01fc0011d7100e6000874c806b00044da40318002265a015c001130900a60008970803300044ad40178002269a006c0011079002e000889e801311f40934005890e0102000c009000a000400c80d71da61b646be841b004a1c8c6174001800a003400080170016021405c81a10e29005e002800d0002123400490750021000601580250052006476986e309ee1b646be828f001a002c17a8009000a005c6bf82150322156c20d8e91185e214481e806104a20002014c0291afe00ae00c8ff7001500a600c800d0016002400281a1032201d431e87ec8033002c00280190342021200cc005001a00ec03980291b5a002400b85b90032004415780d280330014006803b00e600a41a18009002e006459e80250b3e00fc01590f70ab63882015c343185a011c399401980520014006803b00e60d0c00480310a5230b458a801880530014006803b00e6010c8178094801b00140048029007200ac0068ce90ab500362cc85bd0dc613dc36d867919d200344ce8a49096d003600680248057037c76986e10bea002401a802b1e260c1a021cc7f035e2ab201acc47001200d418380050012259c01c84dd0a5242c481383e31b6a3d2476986d91afa009424b8c2f0a6e1cbc2e34035800a00e426e802900120b3c02190b1009223fc47e803511f501267d18ed30db2192c2cc82e116fa09f429b829303b2144a021c009060d00e601480170072010c024804b07d23b4c36c82f31afa013451c893c809b406429d890b069a2402025c049008600e400286650755012602180390052002c0028017009206843328fef1c6501261f48ed30dc21b64217864b009201347f7804b0a8e2412026c93f120640e4486404980920b3c07a8a3a80933b4c370842f1fde092c4f34043807200a4004800b000a005c03981c31b5a02140d08b13007e3b4c36c8d7d008601240268541185e0092026c2cf13ca076c10c40498092240c2fc890c80933b4c370842f00960124403404b849623e2024ced30db61aec012838b1eb1010e0218925127600d448d4043859e0bcc5178035145100fe4b3803f059e24da01fc2cf190d00e600485b9000a00e40098ed30db235f406f81271fba02a420d40398012004401580318fde3fbc86e402b80120044002852907d212440204029810a002c00281a10012106c06f8029059e239c1f4802520362392014c41b03420bd4014802500562584008882c8057117476986d91afa1b6c3478679051e37647488c2f0cae2d1a014c41b03420b5c01f88e680331a54270812080170214004800500163914009866502e2106c06f8019006a39ea00ccfeb0171002e0428009000a00ac72240098016002476986e10bea0fcc284400b8016037a006c53119d22ed42ad8ed8801700141f9800900161eec2988025001a173c32880190b3216e40938fef0a76401415780cf02de3a1c41b40199da61b6c35d85b91346049c08f8986801b00241f9821117920014004853100161eec03981cd200636bc12982130165002e0048b89029600140048ed3050605bc0d54009800a0024039800d014e14c41f98cc307b2122400581c901220792005c005001a16e405382b30912002c411400d9da61b842fa80170a8640540048543000a0fcc03981c3002e003400c804304a63a3476382d91cba3acc6c08acb0a6e38f449d40198b32052c48a808903f20d240ec893b155a035a006cc470a85002600b85430012406406f40098a8600143328017001206646d788f2801323cc22888e2800b002400c800510d1002606f85b90012311c093400987e600144e1801900120014711400183020002004c009001a00a401880051f6500c631780648053)) (q (ReplayFast.packedGroup 6 0x4c021844f001e00344d790ef00a5000e001844f01be00ac025800b083600fc067818700ae0f8c0278009059a00344b1828301d63dec00a899900160b54012882f1cde01ac7368d06801b00540058187089e1a2450d867905b20fa400888a3000e006a005c00b00030004002400b8062002c00a8037089e011c0168005083600e4344867911460fa401a4005819e00ac00a800d007a0014011841b05b2007400c8037009a061c0034019801a00f420d8023000a007400c804900650066006803d0836008c002801d05b2061c003803d0836061c00682dd003225ba003c283000d007600a82d90072266416e818712c600845f94005883600740028027005e0b7c01c402f8092106a013c02f129a061c00cc33d01bd0036006801880470054011859d1331006600a80270032106c4d2872b005626ca013c019003e00ac20d82b5007200ec12f8890803f005c02080448033006400f805a8033014400c801f1299006600a8019003e252a00cc0df0b4600642f0804b1d49006622a8027003e256400c8948804f1bc4013805d0d1e19e40ee8024803b005400e4053944e0092014c0130051013600a9062809311f41ee4045889e010a014c029083500f600f80168077061c17e86d08047117c20d40138082005a006c00d051e004a004c00907d2005c00184cd00ca002401e806306ea186c5d580568013003400184cd009205a400b837502ca014c13380230076113c012841b00be016400d800901bd008e00680030096013426e80010026008c1b881448047012c26e904500ad008608486d50049005e009800d802e01140168047001a00843f88021008a00b407c80fb013e025c73a8dcb001a353c71280548043011401680f90042003407d81eb013e008c1b685531ae1001e133802502121b9a002c005000d006e00281708003006c0004065800a01da031c005017d0186002870a80bf001473d405d800a2e2202dc0050561016600290ae80af00147224055800a278a028c46f0001013e00080050a3501360028bec80970b2c0004049800a3a7a023c477000101166cc80008087193400040418b62000201fc5ad000100ee23a8000807300144bb4037800a25d201ac00512e500ce0028982806300144be402f800a251a008c00512ea0044259844f059a2584141803d04ce261c084802501be125c744402d88e20002015cdd5000100a67ae8000803f104c000401d800a25d416f894a80230044416401781da000200ac001000a11d42914013800a0aa2008c0051ca5003e2d085a3135d0016000800f002600145cd8015132216c44a483bf111900160008013001e033c049841b000a261c008849907fe0a9c2828948802b069c00040138002037c0088093083600cc2278fdf0049004600080930836001400780150066113c4cc89890022006c4d6832d01be052401240118002024c00a800f183e1afc07d400f80020044247800e8023000400a80050022033c07480170026006c60f90a51b5a037c00e8999105e26bc448894d01ba04ba00ec001019e024c20d8015000a007441689a1111e252c0bf81db1daa33e200ec0010126106c00e883b106e14e41ee401d8002033c049841b0066113c00f40138002033c049841b002a001400940178002033c049841b002200540028ecb002726b44cf8161106900461f48001002a0014049841b019e00444d989a502c220ea008c0cf000a03a400b8011002644fc00e401f81ba05fc27c8ba2803b00045cd8093083600544178495106d004e40680010126106c067801502c22242008c001019e024c20d8015002222440b0880c8023000415380330126106c06784e90026372c0008015105e00cc00882a70b86024c20d80f91806045c6d8805509321fea009c0dd0025005e00080cf000a00544cc882d0126106c29080de802b02ac00040138002001407482a7019e05fc66680ab1da9004600080050066173c0128477015612a400880e90026046482680af021e0112009c0e70001004600085d3001f307c055903e800b001400040079366260c0038958801b2e6c000400b80c60002001c1590003000c02c80010006015a004c32d029100060018013002a000400880170a52176400485bf0e4e1d54239858d001a102c159813b009209d40058df08013000c00480408017003c0214009800600040098011003e005400b8529033200b4004800b16b1002600080130a52000c00880df002a04240128031024e00241108481006a124c40c40138006017a000c013002a000200bc0970326046c5dc400d802e133a000c00300020874227800d0b9e016c29a8489033241ac041802e802f19dc25840158006055a009c0030021003600180408017066424482af0dde38e41868037016a08cc13b400788b2126416f840c800b11d40194003800600540934003800600c40128555000e0004005801701be00241564003804a14cc00180df001a001420d4003804a013c03080030136106c01d801702ee01ba005c0310aaa001c00080df0012135400e803508b60092003c0290026001c093800b01be049c018803906d200d400ccfc50049001e00380128017004c06f800b00ca136c29e84831e26006436386c505063e6a009c047004a14c409380130836013c030800300b500a63dd8015024e106c0098024802b01e400380608027) (q (ReplayFast.packedGroup 1 0x12c20d802b009e26b4067806114360b3416c800712d100160148015000600044cf802b135a43bc1ee4003800a00f4067841b0056000c0058187002e) (ReplayFast.packedGroup 0 0x58003003e001400089cd007e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29896 : (runProg 6 (evenMask 217) (s29896,get4 s29896 0) p29896).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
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
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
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
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h52 h63 h64 h75 h76 h84 h87 h90 h100 h104 h109 h116 h117 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s29896 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4880 u76 76) u109 109),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1044,Z5470,Z1044,Z1044⟩,⟨(R u57 Z2089 57),(R (R (R Z6564 u28 28) u52 52) u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3355⟩,⟨⟨Z291,(R Z5064 u84 84),Z291,Z291⟩,⟨(R u57 Z1251 57),Z5750,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6897,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3715⟩,⟨⟨Z559,Z5217,Z559,Z559⟩,⟨Z1638,(R Z5990 u28 28),Z1638,Z1638⟩,⟨Z2613,(R Z7450 u28 28),Z2613,Z2613⟩,(R (R Z4036 u76 76) u117 117)⟩,⟨⟨Z773,(R (R (R Z5348 u26 26) u90 90) u117 117),Z773,Z773⟩,⟨(R (R u100 Z1868 100) u116 116),Z6328,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,(R u121 Z2957 121),(R (R Z4635 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4932,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u30 Z1087 30),(R Z5517 u117 117),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z6646 u52 52) u116 116),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3446⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u87 87),(R Z5092 u84 84),(R (R u71 (R Z333 u67 67) 71) u87 87),(R (R u71 (R Z333 u67 67) 71) u87 87)⟩,⟨(R u75 Z1379 75),(R Z5779 u117 117),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R u63 Z2415 63),(R (R Z6957 u52 52) u116 116),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3760⟩,⟨⟨(R Z647 u109 109),(R Z5269 u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u65 Z1701 65),Z6058,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7562 u52 52) u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4259 u26 26) u90 90)⟩,⟨⟨(R Z807 u76 76),(R (R Z5377 u26 26) u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1924,(R (R Z6394 u52 52) u116 116),Z1924,Z1924⟩,(R u63 (R u57 Z3029 57) 63),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4957,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1135 7),Z5603,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u75 Z2219 75),Z6715,(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3524⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5146 u84 84),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1487,(R Z5812 u117 117),Z1487,Z1487⟩,⟨Z2484,Z7067,Z2484,Z2484⟩,Z3808⟩,⟨⟨Z683,(R Z5308 u117 117),Z683,Z683⟩,⟨(R u100 Z1750 100),Z6128,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u63 Z2836 63),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R (R Z4297 u26 26) u90 90) u117 117)⟩,⟨⟨Z859,(R (R (R Z5395 u26 26) u90 90) u109 109),Z859,Z859⟩,⟨(R u7 Z1995 7),Z6450,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4782 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5012,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1201,Z5650,Z1201,Z1201⟩,⟨Z2258,Z6814,Z2258,Z2258⟩,Z3642⟩,⟨⟨Z462,(R (R Z5194 u26 26) u90 90),Z462,Z462⟩,⟨(R u63 Z1566 63),(R Z5858 u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u121 Z2542 121),Z7167,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3862⟩,⟨⟨(R u7 Z720 7),(R (R Z5330 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1794 100),Z6252,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u104 Z2914 104),(R (R (R Z7764 u28 28) u52 52) u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩,Z4443⟩,⟨⟨Z942,(R Z5423 u109 109),Z942,Z942⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6506,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4829 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4887 u76 76),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1054,(R Z5483 u109 109),Z1054,Z1054⟩,⟨(R u121 Z2117 121),Z6576,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3373⟩,⟨⟨Z295,(R (R (R Z5074 u26 26) u84 84) u90 90),Z295,Z295⟩,⟨(R u121 Z1279 121),Z5759,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2390 126),Z6919,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3722⟩,⟨⟨Z599,(R Z5227 u109 109),Z599,Z599⟩,⟨(R (R Z1655 u94 94) u128 128),Z6004,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2655,(R (R Z7486 u52 52) u116 116),Z2655,Z2655⟩,Z4116⟩,⟨⟨Z779,(R (R Z5364 u26 26) u90 90),Z779,Z779⟩,⟨Z1876,Z6348,Z1876,Z1876⟩,(R u121 Z2961 121),(R Z4659 u117 117)⟩⟩,⟨⟨⟨Z35,(R (R Z4939 u26 26) u90 90),Z35,Z35⟩,⟨Z1106,Z5537,Z1106,Z1106⟩,⟨Z2177,Z6664,Z2177,Z2177⟩,Z3471⟩,⟨⟨(R u7 Z337 7),(R Z5110 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5786,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6986,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3776⟩,⟨⟨Z652,Z5275,Z652,Z652⟩,⟨Z1718,Z6076,Z1718,Z1718⟩,⟨(R u126 Z2809 126),(R Z7578 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z4271 u26 26) u90 90)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5382 u26 26) u90 90) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6406,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 Z3033 57),(R (R Z4761 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4968,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1143 7),Z5608,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u75 Z2230 75),Z6735,(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3550⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R (R Z5167 u84 84) u109 109),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R Z1498 u94 94),(R Z5820 u109 109),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2493,Z7075,Z2493,Z2493⟩,Z3828⟩,⟨⟨Z693,(R (R Z5316 u26 26) u90 90),Z693,Z693⟩,⟨Z1755,Z6144,Z1755,Z1755⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7696 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R (R Z4304 u26 26) u90 90)⟩,⟨⟨(R Z885 u26 26),(R (R Z5400 u26 26) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6464,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R Z3120 u128 128),(R (R (R Z4788 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5022,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1207,(R Z5721 u117 117),Z1207,Z1207⟩,⟨(R u100 Z2270 100),(R (R Z6837 u52 52) u116 116),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3651⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5199 u26 26) u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1585,Z5866,Z1585,Z1585⟩,⟨Z2560,Z7294,Z2560,Z2560⟩,Z3868⟩,⟨⟨(R u71 Z739 71),(R (R Z5334 u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1805,Z6284,Z1805,Z1805⟩,⟨(R u57 Z2940 57),(R (R Z7830 u52 52) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4531⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5429,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u104 (R u100 Z2068 100) 104),Z6524,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,Z3319,(R Z4862 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4914 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1074 u117 117),Z5491,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z2131 u109 109),(R (R Z6594 u52 52) u116 116),(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3386⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5079 u26 26) u84 84) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1352,(R Z5765 u109 109),Z1352,Z1352⟩,⟨(R Z2396 u109 109),Z6928,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3737⟩,⟨⟨Z615,(R Z5239 u109 109),Z615,Z615⟩,⟨(R u1 Z1663 1),(R (R Z6024 u52 52) u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2661 u116 116),(R (R Z7510 u52 52) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z4189 u26 26) u90 90)⟩,⟨⟨Z787,(R (R Z5368 u26 26) u90 90),Z787,Z787⟩,⟨Z1893,(R Z6362 u28 28),Z1893,Z1893⟩,(R u126 (R u121 Z2992 121) 126),(R Z4711 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4944 u26 26) u90 90) u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1115,(R Z5561 u109 109),Z1115,Z1115⟩,⟨Z2186,Z6692,Z2186,Z2186⟩,Z3498⟩,⟨⟨(R u71 Z361 71),(R Z5117 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5794 u109 109),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2453 u109 109) u127 127),Z7023,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3784⟩,⟨⟨(R u30 Z658 30),(R Z5286 u109 109),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R Z1734 u36 36),(R (R Z6096 u52 52) u116 116),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u126 Z2816 126),Z7602,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4279 u26 26) u90 90)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5386 u26 26) u90 90) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1957,Z6420,Z1957,Z1957⟩,(R u121 Z3048 121),(R (R (R Z4768 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4975 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1149 7),Z5623,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2243,Z6764,Z2243,Z2243⟩,Z3608⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R (R Z5174 u84 84) u117 117),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5829 u109 109),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2507,Z7092,Z2507,Z2507⟩,Z3833⟩,⟨⟨(R Z702 u94 94),(R (R Z5320 u26 26) u90 90),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1763,(R (R Z6162 u52 52) u116 116),Z1763,Z1763⟩,⟨(R (R Z2876 u87 87) u127 127),(R (R (R Z7739 u28 28) u52 52) u116 116),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,Z4359⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5405 u26 26) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),Z6484,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3197 126),(R (R (R Z4792 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨Z247,Z5037,Z247,Z247⟩,⟨Z1228,Z5735,Z1228,Z1228⟩,⟨(R u100 Z2276 100),Z6852,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3672⟩,⟨⟨(R u75 Z535 75),(R (R Z5203 u26 26) u90 90),(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R (R Z1604 u87 87) u127 127),Z5968,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7354 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3882⟩,⟨⟨(R u71 Z746 71),(R (R Z5338 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1846 100),Z6294,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 Z2949 121),Z7850,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4575 u117 117)⟩,⟨⟨Z971,(R Z5435 u109 109),Z971,Z971⟩,⟨(R u104 Z2072 104),(R Z6536 u28 28),(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z3326,(R Z4866 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4926,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u30 Z1078 30),Z5512,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2151,Z6628,Z2151,Z2151⟩,Z3417⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u75 Z1370 75),Z5771,(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R u63 Z2407 63),Z6939,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3755⟩,⟨⟨Z625,(R Z5260 u109 109),Z625,Z625⟩,⟨(R u65 Z1694 65),Z6044,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2665,(R Z7527 u28 28),Z2665,Z2665⟩,Z4200⟩,⟨⟨Z800,(R (R Z5373 u26 26) u90 90),Z800,Z800⟩,⟨(R Z1920 u117 117),Z6376,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u63 (R u57 Z3019 57) 63),(R (R (R Z4735 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4948 u26 26) u90 90) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1126 u94 94),Z5578,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2194,Z6708,Z2194,Z2194⟩,Z3512⟩,⟨⟨(R u71 Z365 71),(R Z5124 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u30 Z1450 30),Z5800,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7054,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3801⟩,⟨⟨(R Z674 u46 46),Z5296,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1743,Z6114,Z1743,Z1743⟩,⟨Z2826,(R (R Z7628 u52 52) u116 116),Z2826,Z2826⟩,(R (R Z4287 u26 26) u90 90)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5391 u26 26) u90 90) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1977,Z6440,Z1977,Z1977⟩,Z3071,(R Z4775 u76 76)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4987 u117 117),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1195,Z5641,Z1195,Z1195⟩,⟨Z2249,Z6802,Z2249,Z2249⟩,Z3613⟩,⟨⟨(R u65 Z431 65),(R (R Z5187 u84 84) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1553,Z5840,Z1553,Z1553⟩,⟨(R u57 Z2516 57),(R (R Z7126 u52 52) u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3858⟩,⟨⟨(R u7 Z707 7),(R (R Z5324 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1789 u36 36),Z6236,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z7752 u28 28) u52 52) u116 116),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4408 u117 117)⟩,⟨⟨Z917,(R (R Z5410 u26 26) u90 90),Z917,Z917⟩,⟨(R u71 Z2023 71),Z6498,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3207 126),(R (R (R Z4796 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨Z270,(R Z5047 u117 117),Z270,Z270⟩,⟨(R (R Z1233 u84 84) u87 87),(R Z5743 u117 117),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R Z2291 u76 76),(R (R Z6883 u52 52) u116 116),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3708⟩,⟨⟨(R (R u75 (R Z543 u67 67) 75) u76 76),Z5208,(R (R u75 (R Z543 u67 67) 75) u76 76),(R (R u75 (R Z543 u67 67) 75) u76 76)⟩,⟨(R u30 Z1609 30),Z5976,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R Z2608 u116 116),(R (R Z7421 u52 52) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R (R (R Z3985 u26 26) u76 76) u90 90)⟩,⟨⟨Z758,(R (R (R Z5344 u26 26) u90 90) u109 109),Z758,Z758⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6308,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,(R u121 Z2953 121),Z4616⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5439 u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u104 Z2076 104),(R Z6554 u28 28),(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3339,(R (R Z4872 u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4883 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1046,Z5474,Z1046,Z1046⟩,⟨(R u57 Z2095 57),(R Z6568 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3357⟩,⟨⟨Z292,(R Z5067 u84 84),Z292,Z292⟩,⟨(R u121 Z1274 121),(R Z5753 u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6899 u52 52) u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3716⟩,⟨⟨Z561,(R Z5218 u117 117),Z561,Z561⟩,⟨Z1640,(R Z5992 u28 28),Z1640,Z1640⟩,⟨Z2632,(R (R (R Z7451 u28 28) u52 52) u116 116),Z2632,Z2632⟩,(R (R Z4059 u26 26) u90 90)⟩,⟨⟨Z774,(R (R Z5349 u26 26) u90 90),Z774,Z774⟩,⟨Z1871,Z6340,Z1871,Z1871⟩,(R u121 Z2958 121),(R (R Z4636 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4934,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,Z5518,Z1088,Z1088⟩,⟨Z2164,(R (R Z6648 u52 52) u116 116),Z2164,Z2164⟩,Z3447⟩,⟨⟨Z334,(R Z5102 u84 84),Z334,Z334⟩,⟨(R u75 Z1384 75),Z5780,(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2423,(R (R Z6969 u52 52) u116 116),Z2423,Z2423⟩,Z3762⟩,⟨⟨(R Z649 u109 109),Z5270,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u65 Z1703 65),Z6060,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7564 u52 52) u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4260 u26 26) u90 90)⟩,⟨⟨(R Z809 u76 76),(R (R (R Z5378 u26 26) u90 90) u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1931,(R (R Z6396 u52 52) u116 116),Z1931,Z1931⟩,(R u63 (R u57 Z3030 57) 63),(R (R Z4755 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4959,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1137 7),(R Z5604 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u75 Z2222 75),Z6716,(R u75 Z2222 75),(R u75 Z2222 75)⟩,Z3545⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5150 u84 84),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1495 u94 94),Z5814,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u104 Z2485 104),Z7068,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3823⟩,⟨⟨Z685,Z5310,Z685,Z685⟩,⟨(R u100 Z1752 100),(R Z6130 u28 28),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u63 Z2839 63),(R (R Z7683 u52 52) u116 116),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R (R (R Z4299 u26 26) u90 90) u117 117)⟩,⟨⟨Z864,(R (R Z5397 u26 26) u90 90),Z864,Z864⟩,⟨(R u7 Z1996 7),Z6452,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3107,(R (R (R Z4784 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5013 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1203,Z5711,Z1203,Z1203⟩,⟨Z2261,(R (R Z6816 u52 52) u116 116),Z2261,Z2261⟩,Z3644⟩,⟨⟨Z473,(R (R Z5195 u26 26) u90 90),Z473,Z473⟩,⟨Z1574,Z5860,Z1574,Z1574⟩,⟨(R u121 Z2547 121),Z7169,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3863⟩,⟨⟨(R u7 Z725 7),(R (R Z5331 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1796 100),Z6260,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u104 Z2920 104),(R (R (R Z7766 u28 28) u52 52) u116 116),(R u104 Z2920 104),(R u104 Z2920 104)⟩,Z4459⟩,⟨⟨Z943,Z5426,Z943,Z943⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6508,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4836 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4901 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1070 u87 87),(R Z5485 u109 109),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u121 Z2119 121),Z6580,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3382⟩,⟨⟨Z296,(R (R (R Z5075 u26 26) u84 84) u90 90),Z296,Z296⟩,⟨(R u121 Z1280 121),(R Z5761 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2391 126),Z6920,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3729⟩,⟨⟨Z603,Z5230,Z603,Z603⟩,⟨(R (R Z1656 u94 94) u128 128),Z6008,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2658,(R Z7491 u28 28),Z2658,Z2658⟩,(R Z4124 u84 84)⟩,⟨⟨Z780,(R (R (R Z5365 u26 26) u90 90) u109 109),Z780,Z780⟩,⟨Z1879,Z6352,Z1879,Z1879⟩,(R u121 Z2962 121),Z4663⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4941 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1108,(R Z5538 u117 117),Z1108,Z1108⟩,⟨Z2180,(R (R Z6666 u52 52) u116 116),Z2180,Z2180⟩,Z3472⟩,⟨⟨(R u7 Z339 7),(R (R Z5111 u84 84) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5790 u109 109),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2450 u109 109) u127 127),(R (R Z6990 u52 52) u116 116),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3778⟩,⟨⟨Z653,(R Z5277 u109 109),Z653,Z653⟩,⟨Z1720,Z6080,Z1720,Z1720⟩,⟨(R u126 Z2812 126),Z7584,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4272 u26 26) u90 90)⟩,⟨⟨(R u1 Z817 1),(R (R Z5383 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6408,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,(R u57 Z3034 57),(R (R (R Z4764 u76 76) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4970,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1145 7),Z5615,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u75 Z2233 75),Z6739,(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3572⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1499,(R Z5821 u109 109),Z1499,Z1499⟩,⟨(R u104 Z2495 104),Z7078,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3829⟩,⟨⟨Z696,(R (R Z5317 u26 26) u90 90),Z696,Z696⟩,⟨Z1756,Z6154,Z1756,Z1756⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R Z7728 u52 52) u116 116),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,(R (R Z4307 u26 26) u90 90)⟩,⟨⟨(R Z889 u26 26),(R (R Z5401 u26 26) u90 90),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6468,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R Z3121 u116 116),(R (R (R Z4789 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5023,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1222,Z5722,Z1222,Z1222⟩,⟨Z2271,(R Z6841 u28 28),Z2271,Z2271⟩,Z3661⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z5200 u26 26) u90 90) u109 109),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1591,(R Z5869 u117 117),Z1591,Z1591⟩,⟨Z2570,Z7300,Z2570,Z2570⟩,Z3875⟩,⟨⟨(R u71 Z740 71),(R (R Z5335 u26 26) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1808,(R (R Z6286 u52 52) u116 116),Z1808,Z1808⟩,⟨(R u57 Z2945 57),(R (R Z7838 u52 52) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4539 u117 117)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5432,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u104 (R u100 Z2069 100) 104),(R (R Z6526 u52 52) u116 116),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,Z3321,(R Z4863 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4921 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1075 u87 87) u117 117),Z5496,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z2136,(R (R Z6596 u52 52) u116 116),Z2136,Z2136⟩,Z3388⟩,⟨⟨(R u7 Z317 7),(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1363 u28 28),(R Z5766 u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2401,Z6932,Z2401,Z2401⟩,Z3738⟩,⟨⟨Z620,Z5240,Z620,Z620⟩,⟨(R u1 Z1666 1),Z6028,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2662 u116 116),(R Z7512 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R (R Z4191 u26 26) u90 90)⟩,⟨⟨Z788,(R (R (R Z5369 u26 26) u90 90) u117 117),Z788,Z788⟩,⟨Z1895,(R Z6364 u28 28),Z1895,Z1895⟩,(R u126 (R u121 Z2996 121) 126),(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4945 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1118,(R (R Z5562 u109 109) u117 117),Z1118,Z1118⟩,⟨Z2187,(R (R Z6694 u52 52) u116 116),Z2187,Z2187⟩,Z3500⟩,⟨⟨(R u71 Z362 71),(R (R Z5119 u84 84) u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5797,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2454,Z7024,Z2454,Z2454⟩,Z3786⟩,⟨⟨Z663,(R Z5287 u109 109),Z663,Z663⟩,⟨(R Z1735 u36 36),Z6100,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u126 Z2818 126),(R (R Z7603 u52 52) u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4280 u26 26) u90 90)⟩,⟨⟨(R u65 Z845 65),(R (R Z5387 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 Z1963 104),Z6424,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u121 Z3058 121),(R Z4770 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4983 u109 109),Z141,Z141⟩,⟨Z1182,Z5636,Z1182,Z1182⟩,⟨Z2245,Z6780,Z2245,Z2245⟩,Z3609⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z5175 u84 84),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5832 u109 109) u117 117),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u57 Z2509 57),Z7103,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3835⟩,⟨⟨(R Z703 u94 94),(R (R Z5321 u26 26) u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1765,(R (R Z6164 u52 52) u116 116),Z1765,Z1765⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z7742 u28 28),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,Z4380⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5406 u26 26) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2019 71),(R (R Z6486 u52 52) u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3198 126),(R (R (R Z4793 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨Z267,Z5040,Z267,Z267⟩,⟨(R (R Z1229 u84 84) u87 87),Z5736,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u100 Z2279 100),Z6853,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3675⟩,⟨⟨(R u75 Z538 75),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u75 Z538 75),(R u75 Z538 75)⟩,⟨(R (R Z1605 u87 87) u127 127),Z5970,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z7360 u28 28) u52 52) u116 116),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3883⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R (R Z5341 u26 26) u90 90),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R u100 Z1848 100),Z6300,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2950 121),(R (R Z7851 u52 52) u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4584⟩,⟨⟨Z973,Z5436,Z973,Z973⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z6544 u28 28),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,Z3333,(R (R Z4868 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4927,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1079,(R Z5513 u109 109),Z1079,Z1079⟩,⟨(R (R Z2157 u46 46) u58 58),Z6632,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3437⟩,⟨⟨(R u71 Z324 71),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1372,Z5772,Z1372,Z1372⟩,⟨(R u63 Z2409 63),Z6940,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3756⟩,⟨⟨Z628,Z5263,Z628,Z628⟩,⟨(R u65 Z1695 65),Z6048,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2731,(R (R (R Z7529 u28 28) u52 52) u116 116),Z2731,Z2731⟩,Z4236⟩,⟨⟨Z804,(R (R (R Z5374 u26 26) u90 90) u109 109),Z804,Z804⟩,⟨(R (R Z1921 u109 109) u117 117),Z6380,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,(R u57 Z3020 57),(R Z4736 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4949 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1127 u94 94),(R Z5581 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2210,(R (R Z6710 u52 52) u116 116),Z2210,Z2210⟩,Z3519⟩,⟨⟨(R u71 Z366 71),(R Z5125 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u30 Z1455 30),(R Z5803 u117 117),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R Z2479 u40 40) u64 64),Z7055,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3803⟩,⟨⟨Z679,(R Z5303 u117 117),Z679,Z679⟩,⟨Z1744,Z6116,Z1744,Z1744⟩,⟨(R u63 Z2827 63),(R (R Z7630 u52 52) u116 116),(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R (R Z4288 u26 26) u90 90)⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5392 u26 26) u90 90) u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1990 7),(R (R Z6442 u52 52) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4777 u76 76)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4989,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1197,(R Z5643 u117 117),Z1197,Z1197⟩,⟨Z2252,Z6803,Z2252,Z2252⟩,Z3618⟩,⟨⟨Z440,(R (R Z5188 u84 84) u117 117),Z440,Z440⟩,⟨Z1554,Z5841,Z1554,Z1554⟩,⟨(R u57 Z2518 57),(R Z7133 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3859⟩,⟨⟨(R u7 Z713 7),(R (R Z5325 u26 26) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1790 u36 36),Z6244,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),(R Z7756 u28 28),(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩,Z4411⟩,⟨⟨Z926,(R (R (R Z5412 u26 26) u90 90) u117 117),Z926,Z926⟩,⟨(R u104 (R u100 Z2057 100) 104),Z6500,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R (R Z4797 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨Z285,(R (R (R Z5057 u26 26) u84 84) u90 90),Z285,Z285⟩,⟨Z1235,Z5744,Z1235,Z1235⟩,⟨Z2310,Z6887,Z2310,Z2310⟩,Z3710⟩,⟨⟨(R (R u75 (R Z544 u67 67) 75) u76 76),Z5211,(R (R u75 (R Z544 u67 67) 75) u76 76),(R (R u75 (R Z544 u67 67) 75) u76 76)⟩,⟨Z1614,Z5980,Z1614,Z1614⟩,⟨(R Z2610 u116 116),(R Z7445 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R (R (R Z3988 u26 26) u76 76) u90 90)⟩,⟨⟨Z762,(R (R Z5345 u26 26) u90 90),Z762,Z762⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z6312 u28 28),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,(R u121 Z2954 121),(R Z4623 u109 109)⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z5441,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u104 Z2080 104),(R Z6556 u28 28),(R u104 Z2080 104),(R u104 Z2080 104)⟩,Z3351,(R Z4874 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4885 u76 76) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1047,Z5479,Z1047,Z1047⟩,⟨(R u57 Z2102 57),Z6570,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3359⟩,⟨⟨Z293,(R Z5071 u84 84),Z293,Z293⟩,⟨(R u121 Z1276 121),Z5754,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2386 126),Z6900,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3718⟩,⟨⟨Z564,Z5219,Z564,Z564⟩,⟨Z1649,Z5996,Z1649,Z1649⟩,⟨(R Z2635 u52 52),(R (R Z7459 u52 52) u116 116),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R (R Z4060 u26 26) u90 90)⟩,⟨⟨Z776,(R (R Z5350 u26 26) u90 90),Z776,Z776⟩,⟨Z1873,(R (R Z6342 u52 52) u116 116),Z1873,Z1873⟩,(R u121 Z2959 121),(R Z4639 u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4937 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1103,Z5519,Z1103,Z1103⟩,⟨Z2166,Z6652,Z2166,Z2166⟩,Z3452⟩,⟨⟨(R u7 Z335 7),(R Z5105 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1389,(R Z5783 u117 117),Z1389,Z1389⟩,⟨Z2432,Z6976,Z2432,Z2432⟩,Z3763⟩,⟨⟨(R Z650 u109 109),Z5272,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u65 Z1704 65),Z6068,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7566 u52 52) u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R Z4263 u26 26) u90 90)⟩,⟨⟨(R Z810 u76 76),(R (R Z5379 u26 26) u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6400,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R u63 (R u57 Z3031 57) 63),(R (R Z4757 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4960,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1139 7),Z5605,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u75 Z2224 75),Z6732,(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3546⟩,⟨⟨Z387,(R Z5154 u84 84),Z387,Z387⟩,⟨(R Z1496 u94 94),(R Z5818 u109 109),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2487,Z7069,Z2487,Z2487⟩,Z3826⟩,⟨⟨Z687,(R (R Z5313 u26 26) u90 90),Z687,Z687⟩,⟨(R u100 Z1753 100),Z6134,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u63 Z2840 63),(R (R Z7685 u52 52) u116 116),(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R (R (R Z4300 u26 26) u90 90) u117 117)⟩,⟨⟨Z868,(R (R Z5398 u26 26) u90 90),Z868,Z868⟩,⟨(R u7 Z1997 7),(R Z6456 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3118 u116 116) u128 128),(R (R (R Z4785 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5015,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1205,Z5715,Z1205,Z1205⟩,⟨(R Z2268 u36 36),(R Z6829 u28 28),(R Z2268 u36 36),(R Z2268 u36 36)⟩,Z3645⟩,⟨⟨Z484,(R (R Z5197 u26 26) u90 90),Z484,Z484⟩,⟨Z1580,(R Z5863 u117 117),Z1580,Z1580⟩,⟨(R u121 Z2548 121),(R (R Z7170 u52 52) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3864⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5332 u26 26) u90 90) u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1797 100),Z6268,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2926 u116 116) u128 128),(R (R (R Z7768 u28 28) u52 52) u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R Z4523 u109 109)⟩,⟨⟨Z958,(R Z5427 u117 117),Z958,Z958⟩,⟨(R u104 Z2064 104),Z6512,(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z4859 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1072 u87 87) u117 117),Z5488,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u121 Z2123 121),Z6588,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3384⟩,⟨⟨Z297,(R (R (R Z5077 u26 26) u84 84) u90 90),Z297,Z297⟩,⟨(R Z1282 u90 90),(R Z5763 u109 109),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u126 Z2393 126),Z6925,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3733⟩,⟨⟨Z606,(R Z5231 u117 117),Z606,Z606⟩,⟨(R (R Z1658 u94 94) u128 128),Z6020,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2659,Z7497,Z2659,Z2659⟩,(R (R (R Z4128 u26 26) u84 84) u90 90)⟩,⟨⟨Z782,(R (R Z5366 u26 26) u90 90),Z782,Z782⟩,⟨Z1885,Z6356,Z1885,Z1885⟩,(R u121 Z2963 121),Z4683⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4942 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1109,(R Z5543 u109 109),Z1109,Z1109⟩,⟨Z2183,(R (R Z6668 u52 52) u116 116),Z2183,Z2183⟩,Z3488⟩,⟨⟨(R u7 Z340 7),(R Z5112 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5791 u109 109),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R (R Z6999 u28 28) u52 52) u116 116),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3780⟩,⟨⟨Z654,Z5278,Z654,Z654⟩,⟨Z1729,Z6092,Z1729,Z1729⟩,⟨(R u126 Z2813 126),(R (R Z7586 u52 52) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4275 u26 26) u90 90)⟩,⟨⟨(R u1 Z823 1),(R (R Z5384 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z1951 104),(R Z6412 u28 28),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u121 Z3046 121),(R (R Z4765 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4971 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5617 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2236,Z6745,Z2236,Z2236⟩,Z3575⟩,⟨⟨(R u65 Z421 65),(R (R Z5169 u84 84) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5826 u109 109),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u104 Z2498 104),(R (R Z7080 u52 52) u116 116),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3830⟩,⟨⟨(R Z699 u94 94),(R (R Z5318 u26 26) u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1757,Z6158,Z1757,Z1757⟩,⟨(R (R Z2874 u87 87) u117 117),(R (R Z7732 u52 52) u116 116),(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,(R (R Z4308 u26 26) u90 90)⟩,⟨⟨Z897,(R (R Z5403 u26 26) u90 90),Z897,Z897⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6472,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R (R Z3123 u116 116) u128 128),(R (R (R Z4790 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5029 u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1223,Z5723,Z1223,Z1223⟩,⟨(R u100 Z2273 100),(R Z6844 u28 28),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3663⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5201 u26 26) u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1601 u87 87) u127 127),Z5956,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7303,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3880⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R (R (R Z5336 u26 26) u90 90) u117 117),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R Z1817 u67 67),(R (R Z6288 u52 52) u116 116),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u57 Z2947 57),(R (R Z7840 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4543⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z5433,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u104 Z2070 104),(R (R Z6528 u52 52) u116 116),(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3322,(R (R Z4864 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4923,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,(R Z5503 u117 117),Z1076,Z1076⟩,⟨Z2138,Z6600,Z2138,Z2138⟩,Z3390⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1364 u11 11) u28 28),Z5768,(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨Z2402,Z6933,Z2402,Z2402⟩,Z3739⟩,⟨⟨Z621,(R Z5243 u117 117),Z621,Z621⟩,⟨(R u1 Z1672 1),Z6032,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2663 u116 116),Z7518,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R (R Z4192 u26 26) u90 90)⟩,⟨⟨Z794,(R (R Z5370 u26 26) u90 90),Z794,Z794⟩,⟨Z1897,Z6368,Z1897,Z1897⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4733 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4946 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1123 u94 94),Z5574,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2188,(R (R Z6702 u52 52) u116 116),Z2188,Z2188⟩,Z3501⟩,⟨⟨(R u71 Z363 71),(R Z5120 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1447,(R Z5798 u117 117),Z1447,Z1447⟩,⟨Z2461,Z7026,Z2461,Z2461⟩,Z3787⟩,⟨⟨(R u30 Z664 30),(R Z5289 u109 109),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u100 Z1740 100),Z6108,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2821 u117 117),(R (R Z7621 u52 52) u116 116),(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R (R (R Z4283 u26 26) u90 90) u109 109)⟩,⟨⟨(R u65 Z847 65),(R (R Z5388 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 Z1965 104),Z6428,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u121 Z3059 121),(R Z4773 u76 76)⟩⟩,⟨⟨⟨Z158,Z4984,Z158,Z158⟩,⟨Z1193,(R Z5639 u117 117),Z1193,Z1193⟩,⟨Z2246,(R Z6783 u28 28),Z2246,Z2246⟩,Z3610⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z5176 u84 84),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5833 u109 109) u117 117),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u57 Z2512 57),Z7104,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3837⟩,⟨⟨(R Z704 u94 94),(R (R Z5322 u26 26) u90 90),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1787 u36 36),Z6166,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2878,(R Z7745 u28 28),Z2878,Z2878⟩,(R Z4392 u109 109)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5408 u26 26) u90 90) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),(R (R Z6488 u52 52) u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3204 126),(R (R (R Z4794 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨Z268,Z5042,Z268,Z268⟩,⟨(R (R Z1230 u84 84) u87 87),Z5740,(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨(R u100 Z2282 100),Z6878,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3677⟩,⟨⟨(R (R u75 (R Z540 u67 67) 75) u76 76),(R (R Z5205 u26 26) u90 90),(R (R u75 (R Z540 u67 67) 75) u76 76),(R (R u75 (R Z540 u67 67) 75) u76 76)⟩,⟨Z1606,Z5972,Z1606,Z1606⟩,⟨Z2605,(R Z7401 u28 28),Z2605,Z2605⟩,Z3884⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R (R Z5342 u26 26) u90 90),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6304,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u121 Z2951 121),(R (R Z7852 u52 52) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4607 u117 117)⟩,⟨⟨Z976,Z5437,Z976,Z976⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z6546 u28 28),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,Z3335,(R Z4869 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4930,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u30 Z1081 30),Z5514,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6640,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3439⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5085 u26 26) u84 84) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u75 Z1373 75),(R Z5775 u117 117),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R u63 Z2411 63),Z6942,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3758⟩,⟨⟨Z631,Z5265,Z631,Z631⟩,⟨(R u65 Z1698 65),Z6052,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2735,Z7536,Z2735,Z2735⟩,(R Z4240 u117 117)⟩,⟨⟨(R Z805 u76 76),(R (R Z5375 u26 26) u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1922 u109 109) u117 117),Z6386,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,(R u57 Z3021 57),(R Z4737 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4950 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1128 u94 94),Z5599,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2212 u11 11),(R (R Z6712 u52 52) u116 116),(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3521⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z5144 u84 84) u117 117),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1461,Z5805,Z1461,Z1461⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z7061,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3805⟩,⟨⟨Z680,Z5304,Z680,Z680⟩,⟨Z1746,Z6124,Z1746,Z1746⟩,⟨(R u63 Z2830 63),(R (R Z7632 u52 52) u116 116),(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R (R Z4291 u26 26) u90 90)⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1992 7),(R (R Z6444 u52 52) u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4778 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z5007,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1199,Z5644,Z1199,Z1199⟩,⟨Z2254,(R (R Z6804 u52 52) u116 116),Z2254,Z2254⟩,Z3620⟩,⟨⟨Z453,(R Z5190 u84 84),Z453,Z453⟩,⟨(R u63 Z1557 63),Z5844,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u121 Z2535 121),(R (R (R Z7135 u28 28) u52 52) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3860⟩,⟨⟨(R u7 Z714 7),(R (R Z5327 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1791,Z6248,Z1791,Z1791⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R Z7757 u28 28) u52 52) u116 116),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩,Z4416⟩,⟨⟨Z938,(R (R (R Z5413 u26 26) u90 90) u117 117),Z938,Z938⟩,⟨(R u104 Z2058 104),Z6502,(R u104 Z2058 104),(R u104 Z2058 104)⟩,(R u63 Z3231 63),(R (R Z4818 u76 76) u109 109)⟩⟩,⟨⟨⟨Z287,(R Z5062 u84 84),Z287,Z287⟩,⟨(R u57 Z1248 57),(R Z5747 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6888,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3712⟩,⟨⟨(R u75 (R Z545 u67 67) 75),Z5212,(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5984,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2611,(R Z7447 u28 28),Z2611,Z2611⟩,(R Z3999 u76 76)⟩,⟨⟨Z770,(R (R Z5346 u26 26) u90 90),Z770,Z770⟩,⟨(R u100 Z1859 100),Z6316,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u121 Z2955 121),(R Z4632 u109 109)⟩,⟨⟨Z1023,Z5461,Z1023,Z1023⟩,⟨Z2083,(R Z6560 u28 28),Z2083,Z2083⟩,Z3352,(R (R Z4876 u76 76) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4886 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1049,(R Z5482 u109 109),Z1049,Z1049⟩,⟨(R u121 Z2112 121),Z6572,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3372⟩,⟨⟨Z294,(R (R (R Z5073 u26 26) u84 84) u90 90),Z294,Z294⟩,⟨(R u121 Z1277 121),(R Z5757 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2388 126),Z6918,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3719⟩,⟨⟨(R (R Z569 u11 11) u28 28),Z5222,(R (R Z569 u11 11) u28 28),(R (R Z569 u11 11) u28 28)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5998,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2652,Z7476,Z2652,Z2652⟩,Z4100⟩,⟨⟨Z777,(R (R Z5363 u26 26) u90 90),Z777,Z777⟩,⟨Z1874,(R (R Z6344 u52 52) u116 116),Z1874,Z1874⟩,(R u121 Z2960 121),(R Z4644 u109 109)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4938 u26 26) u90 90),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1105,(R Z5534 u109 109),Z1105,Z1105⟩,⟨Z2171,Z6658,Z2171,Z2171⟩,Z3469⟩,⟨⟨(R u7 Z336 7),(R (R Z5107 u84 84) u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1427,(R Z5784 u117 117),Z1427,Z1427⟩,⟨Z2434,(R (R Z6980 u52 52) u116 116),Z2434,Z2434⟩,Z3775⟩,⟨⟨(R Z651 u109 109),Z5274,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1712,Z6070,Z1712,Z1712⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7576 u52 52) u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4269 u26 26) u90 90)⟩,⟨⟨Z811,(R (R Z5380 u26 26) u90 90),Z811,Z811⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6404,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,(R u57 Z3032 57),(R (R (R Z4760 u76 76) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4966,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1141 7),Z5606,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u75 Z2225 75),Z6733,(R u75 Z2225 75),(R u75 Z2225 75)⟩,Z3547⟩,⟨⟨(R u1 Z392 1),(R Z5155 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1497 u94 94),(R (R Z5819 u109 109) u117 117),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u104 Z2489 104),(R Z7072 u28 28),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3827⟩,⟨⟨Z689,(R (R Z5314 u26 26) u90 90),Z689,Z689⟩,⟨(R u100 Z1754 100),Z6136,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2857,(R (R (R Z7695 u28 28) u52 52) u116 116),Z2857,Z2857⟩,(R (R Z4301 u26 26) u90 90)⟩,⟨⟨Z877,(R (R (R Z5399 u26 26) u90 90) u117 117),Z877,Z877⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6460,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R (R Z3119 u116 116) u128 128),(R (R (R Z4786 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5021 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1206,Z5719,Z1206,Z1206⟩,⟨Z2269,Z6835,Z2269,Z2269⟩,Z3649⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5198 u26 26) u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1582,(R Z5864 u117 117),Z1582,Z1582⟩,⟨(R Z2556 u117 117),Z7293,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3866⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R (R Z5333 u26 26) u90 90),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨(R u100 Z1799 100),Z6272,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u57 Z2939 57),(R (R Z7821 u52 52) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4527⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z5428,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z6520,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,Z3318,(R Z4861 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4908 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1073 u87 87) u117 117),Z5489,(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u121 Z2125 121),Z6592,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3385⟩,⟨⟨Z298,(R (R (R Z5078 u26 26) u84 84) u90 90),Z298,Z298⟩,⟨Z1341,(R (R Z5764 u109 109) u117 117),Z1341,Z1341⟩,⟨(R u126 Z2394 126),Z6926,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3735⟩,⟨⟨Z609,Z5232,Z609,Z609⟩,⟨Z1659,(R (R Z6022 u52 52) u116 116),Z1659,Z1659⟩,⟨(R Z2660 u116 116),(R (R Z7499 u52 52) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4172 u84 84)⟩,⟨⟨Z783,(R (R Z5367 u26 26) u90 90),Z783,Z783⟩,⟨Z1888,Z6360,Z1888,Z1888⟩,(R u121 Z2964 121),(R Z4696 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4943 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,Z5546,Z1114,Z1114⟩,⟨Z2185,Z6672,Z2185,Z2185⟩,Z3491⟩,⟨⟨(R u7 Z342 7),(R Z5113 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5793 u109 109),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2452 u127 127),Z7003,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3782⟩,⟨⟨Z657,Z5283,Z657,Z657⟩,⟨Z1732,(R (R Z6094 u52 52) u116 116),Z1732,Z1732⟩,⟨(R u126 Z2815 126),(R (R (R Z7595 u28 28) u52 52) u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4276 u26 26) u90 90)⟩,⟨⟨(R u65 Z840 65),(R (R Z5385 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z1954 104),Z6416,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u121 Z3047 121),(R (R Z4766 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4974,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),Z5618,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2242,(R (R Z6746 u52 52) u116 116),Z2242,Z2242⟩,Z3579⟩,⟨⟨(R u65 Z422 65),(R (R Z5170 u84 84) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5828 u109 109) u117 117),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R Z2503 u128 128),Z7081,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3831⟩,⟨⟨(R Z701 u94 94),(R (R (R Z5319 u26 26) u90 90) u109 109),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1758,Z6160,Z1758,Z1758⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z7738 u28 28),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,Z4343⟩,⟨⟨Z909,(R (R (R Z5404 u26 26) u90 90) u117 117),Z909,Z909⟩,⟨(R u71 Z2016 71),Z6480,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 (R u121 Z3157 121) 126),(R (R (R (R Z4791 u26 26) u76 76) u90 90) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5031 u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1224,(R Z5734 u117 117),Z1224,Z1224⟩,⟨Z2274,(R (R (R Z6846 u28 28) u52 52) u116 116),Z2274,Z2274⟩,Z3671⟩,⟨⟨(R u75 Z531 75),(R (R Z5202 u26 26) u90 90),(R u75 Z531 75),(R u75 Z531 75)⟩,⟨(R (R Z1603 u87 87) u127 127),Z5960,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7337,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3881⟩,⟨⟨(R u71 Z745 71),(R (R Z5337 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6292,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7842 u52 52) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4548⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5434,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u104 Z2071 104),Z6532,(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3323,(R Z4865 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4924,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1077,Z5510,Z1077,Z1077⟩,⟨Z2140,(R (R Z6622 u52 52) u116 116),Z2140,Z2140⟩,Z3413⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1369,Z5769,Z1369,Z1369⟩,⟨(R u63 Z2404 63),(R Z6936 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3754⟩,⟨⟨Z623,Z5245,Z623,Z623⟩,⟨(R u65 Z1692 65),Z6040,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2664 u116 116),(R (R Z7520 u52 52) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4197⟩,⟨⟨Z798,(R (R Z5371 u26 26) u90 90),Z798,Z798⟩,⟨(R Z1919 u109 109),Z6370,(R Z1919 u109 109),(R Z1919 u109 109)⟩,Z3018,(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4947 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1124 u94 94),(R Z5577 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2189,(R (R Z6704 u52 52) u116 116),Z2189,Z2189⟩,Z3505⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z5123 u84 84) u117 117),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u30 Z1449 30),Z5799,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R Z7032 u52 52) u116 116),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3789⟩,⟨⟨(R u30 Z666 30),Z5293,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u100 Z1741 100),Z6112,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2825,Z7627,Z2825,Z2825⟩,(R (R (R Z4284 u26 26) u90 90) u109 109)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5390 u26 26) u90 90) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1975,Z6438,Z1975,Z1975⟩,(R u121 Z3060 121),(R Z4774 u76 76)⟩⟩,⟨⟨⟨Z162,Z4985,Z162,Z162⟩,⟨Z1194,Z5640,Z1194,Z1194⟩,⟨Z2248,(R Z6796 u28 28),Z2248,Z2248⟩,Z3611⟩,⟨⟨(R u65 Z430 65),(R Z5184 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5839 u117 117),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u57 Z2515 57),(R (R Z7105 u52 52) u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3854⟩,⟨⟨Z705,(R (R (R Z5323 u26 26) u90 90) u117 117),Z705,Z705⟩,⟨(R Z1788 u36 36),Z6168,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R Z7746 u28 28) u52 52) u116 116),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩,(R Z4405 u117 117)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5409 u26 26) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2022 71),Z6492,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3205 126),(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117)⟩⟩,⟨⟨⟨Z269,Z5045,Z269,Z269⟩,⟨(R (R Z1231 u84 84) u87 87),Z5741,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u100 Z2285 100),(R (R Z6881 u52 52) u116 116),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3707⟩,⟨⟨(R (R u75 (R Z541 u67 67) 75) u76 76),(R (R Z5206 u26 26) u90 90),(R (R u75 (R Z541 u67 67) 75) u76 76),(R (R u75 (R Z541 u67 67) 75) u76 76)⟩,⟨(R u30 Z1608 30),Z5974,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R Z2607 u116 116),Z7408,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3885⟩,⟨⟨(R u71 Z751 71),(R (R Z5343 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6306,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,(R u121 Z2952 121),Z4611⟩,⟨⟨Z982,Z5438,Z982,Z982⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z6548 u28 28),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,Z3337,(R Z4870 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4931,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1082,Z5516,Z1082,Z1082⟩,⟨(R (R Z2161 u46 46) u58 58),Z6644,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3443⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u75 Z1375 75),Z5776,(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R u63 Z2413 63),(R Z6949 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3759⟩,⟨⟨Z637,Z5268,Z637,Z637⟩,⟨(R u65 Z1700 65),Z6056,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2738,Z7561,Z2738,Z2738⟩,Z4248⟩,⟨⟨(R Z806 u76 76),(R (R Z5376 u26 26) u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6392,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R u57 Z3022 57),(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4956,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1132 7),Z5601,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2214 u11 11),Z6713,(R Z2214 u11 11),(R Z2214 u11 11)⟩,Z3522⟩,⟨⟨(R u71 Z368 71),(R Z5145 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1484,(R Z5811 u117 117),Z1484,Z1484⟩,⟨(R u104 Z2482 104),Z7064,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3806⟩,⟨⟨Z682,(R Z5307 u117 117),Z682,Z682⟩,⟨(R u100 Z1749 100),Z6126,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u63 Z2833 63),(R (R Z7641 u52 52) u116 116),(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R (R Z4295 u26 26) u90 90)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5394 u26 26) u90 90) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1993 7),Z6448,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4779 u76 76)⟩⟩,⟨⟨⟨Z194,Z5010,Z194,Z194⟩,⟨Z1200,(R Z5647 u117 117),Z1200,Z1200⟩,⟨Z2255,(R Z6808 u28 28),Z2255,Z2255⟩,Z3633⟩,⟨⟨(R Z461 u26 26),(R (R Z5193 u26 26) u90 90),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u63 Z1560 63),(R Z5857 u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u121 Z2541 121),Z7141,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3861⟩,⟨⟨(R u7 Z719 7),(R (R Z5329 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1793 100),Z6250,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2908,(R Z7763 u28 28),Z2908,Z2908⟩,(R Z4439 u109 109)⟩,⟨⟨Z940,(R (R Z5415 u26 26) u90 90),Z940,Z940⟩,⟨(R u104 Z2059 104),Z6504,(R u104 Z2059 104),(R u104 Z2059 104)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4828 u76 76)⟩⟩,⟨⟨⟨Z290,(R Z5063 u84 84),Z290,Z290⟩,⟨(R u57 Z1250 57),(R Z5748 u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6894,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3713⟩,⟨⟨Z557,Z5215,Z557,Z557⟩,⟨Z1637,Z5988,Z1637,Z1637⟩,⟨(R Z2612 u116 116),(R Z7449 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R Z4028 u76 76)⟩,⟨⟨Z771,(R (R Z5347 u26 26) u90 90),Z771,Z771⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6324,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,(R u121 Z2956 121),(R (R Z4633 u109 109) u117 117)⟩,⟨⟨Z1032,Z5468,Z1032,Z1032⟩,⟨(R u57 Z2086 57),(R (R (R Z6562 u28 28) u52 52) u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3353,(R (R (R Z4879 u76 76) u109 109) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29896 ok29896)
