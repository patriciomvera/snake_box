import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s25020 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8855464070661142249516) (lf 90117) (lf 90117)) (node (lf 30239321546787) (lf 1130496975293464602) (lf 30239321546787) (lf 30239321546787)) (lf 5302214727) (lf 3227925)) (node (node (lf 900799099506311300) (lf 1080987063388209204) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452199) (lf 138002266783818) (lf 11745452199) (lf 11745452199)) (lf 14564384981) (lf 3473749)) (node (node (lf 14161240211) (lf 1080980466318344250) (lf 14161240211) (lf 14161240211)) (node (lf 11584834533905444192282) (lf 87970862596116) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 15369789635) (lf 109955995041803)) (node (node (lf 2214846487) (lf 8486529214475047567450) (lf 2214846487) (lf 2214846487)) (node (lf 117111747289221) (lf 111061815083046) (lf 117111747289221) (lf 117111747289221)) (lf 811091) (lf 131948911951912))) (node (node (node (lf 1204359) (lf 125351036928052) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 1130511269347491872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 5704933443) (lf 3195173)) (node (node (lf 112711552868493) (lf 100062672142390) (lf 112711552868493) (lf 112711552868493)) (node (lf 106114751783085) (lf 1130514570432561222) (lf 106114751783085) (lf 106114751783085)) (lf 1558297154224275482) (lf 3391845)) (node (node (lf 14429905047) (lf 1080989262411497530) (lf 14429905047) (lf 14429905047)) (node (lf 96111964126363120197550110) (lf 7305703369191469744150) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 13208400242012121219110) (lf 100064887128118)) (node (node (lf 12819095703) (lf 138001058430984) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821732469624815622) (lf 111062486171696) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 974903) (lf 105560230330408))) (node (node (node (lf 2483134469) (lf 1035937872303685684) (lf 2483134469) (lf 2483134469)) (node (lf 94569476931722) (lf 1130525563267301412) (lf 94569476931722) (lf 94569476931722)) (lf 117112149942421) (lf 3260721)) (node (node (lf 1695883) (lf 8486421108292781178934) (lf 1695883) (lf 1695883)) (node (lf 3557072917) (lf 81372987424776) (lf 3557072917) (lf 3557072917)) (lf 14832804045) (lf 3441009)) (node (node (lf 12416458889) (lf 8412697187890150195264) (lf 12416458889) (lf 12416458889)) (node (lf 106115691323553) (lf 104463939911706) (lf 106115691323553) (lf 106115691323553)) (lf 1876169) (lf 963880280480464968)) (node (node (lf 15101075617) (lf 1130514566540247052) (lf 15101075617) (lf 15101075617)) (node (lf 1477229061188648968) (lf 108864402407486) (lf 1477229061188648968) (lf 1477229061188648968)) (lf 210014640652382) (lf 126450951569448))) (node (node (node (lf 188423) (lf 116555346772020) (lf 188423) (lf 188423)) (node (lf 96768634421388) (lf 1130512369530224682) (lf 96768634421388) (lf 96768634421388)) (lf 122609976631495) (lf 3178821)) (node (node (lf 10805715085) (lf 1035933474257109050) (lf 10805715085) (lf 10805715085)) (node (lf 135802505322663) (lf 7453367386077380771848) (lf 135802505322663) (lf 135802505322663)) (lf 1843297) (lf 3473791)) (node (node (lf 85232590957989897410068490) (lf 8486484168583169130568) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161600707) (lf 999900283352629284) (lf 14161600707) (lf 14161600707)) (lf 7449927759) (lf 1008900880973791272)) (node (node (lf 8338730055520019054755) (lf 1130491477466808342) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410282221763) (lf 122059347443786) (lf 120410282221763) (lf 120410282221763)) (lf 3211529) (lf 900814488306401324)))) (node (node (node (node (lf 548871) (lf 864791188308672564) (lf 548871) (lf 548871)) (node (lf 56628540137507) (lf 1130511268944838682) (lf 56628540137507) (lf 56628540137507)) (lf 7449731143) (lf 3277079)) (node (node (lf 614411) (lf 126450951569460) (lf 614411) (lf 614411)) (node (lf 16040452263) (lf 1130511271360757822) (lf 16040452263) (lf 16040452263)) (lf 14564384969) (lf 3178841)) (node (node (lf 1220755) (lf 117654858416186) (lf 1220755) (lf 1220755)) (node (lf 532533) (lf 96766955749396) (lf 532533) (lf 532533)) (lf 195719848542276) (lf 119852807651339)) (node (node (lf 4228112411) (lf 1035953265735155812) (lf 4228112411) (lf 4228112411)) (node (lf 8412634141899923931268) (lf 8191327237512327004198) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2023651) (lf 981884780365135912))) (node (node (node (lf 1335435) (lf 954868679756480564) (lf 1335435) (lf 1335435)) (node (lf 26940786647049) (lf 1130522264463933472) (lf 26940786647049) (lf 26940786647049)) (lf 14698586323) (lf 3227943)) (node (node (lf 13758734477) (lf 7896071254737473241142) (lf 13758734477) (lf 13758734477)) (node (lf 132503030833297) (lf 1130534361642156102) (lf 132503030833297) (lf 132503030833297)) (lf 122610245001371) (lf 3359079)) (node (node (lf 14563860629) (lf 7527172407557188288576) (lf 14563860629) (lf 14563860629)) (node (lf 105565935550638) (lf 12349259798) (lf 105565935550638) (lf 105565935550638)) (lf 16040911015) (lf 109955995090955)) (node (node (lf 1318945) (lf 1130514566271811592) (lf 1318945) (lf 1318945)) (node (lf 7896134315035445444742) (lf 8191327243009885143088) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 2023655) (lf 1026930672914726952))) (node (node (node (lf 9463472261) (lf 963882476215304244) (lf 9463472261) (lf 9463472261)) (node (lf 3288703019) (lf 138001058676774) (lf 3288703019) (lf 3288703019)) (lf 990910679573217476) (lf 3391797)) (node (node (lf 1433759) (lf 8265123229802647207990) (lf 1433759) (lf 1433759)) (node (lf 34638307581975) (lf 84671522357256) (lf 34638307581975) (lf 34638307581975)) (lf 53332690034775) (lf 3359091)) (node (node (lf 828750302433935496) (lf 1008911876761583680) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 106115624272032) (lf 91270202834976) (lf 106115624272032) (lf 106115624272032)) (lf 1630363545429098570) (lf 963886874261880843)) (node (node (lf 2885984291) (lf 1130485979774369812) (lf 2885984291) (lf 2885984291)) (node (lf 119310502109321) (lf 118760007204926) (lf 119310502109321) (lf 119310502109321)) (lf 3187075) (lf 94561892728876))) (node (node (node (lf 1237127) (lf 1026938369496236084) (lf 1237127) (lf 1237127)) (node (lf 4228259887) (lf 1130534359763107882) (lf 4228259887) (lf 4228259887)) (lf 8191327264458147414166) (lf 3260743)) (node (node (lf 11879587985) (lf 981894675969933370) (lf 11879587985) (lf 11879587985)) (node (lf 9076653869361651925142) (lf 7969885227341442498568) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 193520556769312) (lf 112159246352424)) (node (node (lf 10805797005) (lf 1035937872572366920) (lf 10805797005) (lf 10805797005)) (node (lf 1613893) (lf 108862657576996) (lf 1613893) (lf 1613893)) (lf 131957436235950) (lf 1080958476085461032)) (node (node (lf 55528894308389) (lf 1130500273559961622) (lf 55528894308389) (lf 55528894308389)) (lf 981896882577490058) (lf 3178765) (lf 94565114003500)))) (node (node (node (node (lf 548883) (lf 1035927976698888244) (lf 548883) (lf 548883)) (node (lf 88859811120685952419553286) (lf 1130525562596212762) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 16040714443) (lf 3277083)) (node (node (lf 1663115) (lf 900819985864540214) (lf 1663115) (lf 1663115)) (node (lf 35737416605737) (lf 1130522266477199422) (lf 35737416605737) (lf 35737416605737)) (lf 14564368585) (lf 3473755)) (node (node (lf 14295408773) (lf 1035947767908483130) (lf 14295408773) (lf 14295408773)) (node (lf 35738356244535) (lf 108861583835156) (lf 35738356244535) (lf 35738356244535)) (lf 15369789605) (lf 100059450884103)) (node (node (lf 6375858207) (lf 1130484879457419272) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 108863060230186) (lf 1630279) (lf 1630279)) (lf 2056403) (lf 119852807700520))) (node (node (node (lf 1597603) (lf 1026926274868150324) (lf 1597603) (lf 1597603)) (node (lf 58827026571307) (lf 1130496975964553252) (lf 58827026571307) (lf 58827026571307)) (lf 14430134467) (lf 3457321)) (node (node (lf 81605370723245044590002182) (lf 8486367065097252634678) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1080961229026328720) (lf 1130534361910591562) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 9224371956382669815962) (lf 3539303)) (node (node (lf 12416376969) (lf 900825485704495168) (lf 12416376969) (lf 12416376969)) (node (lf 105015575691422) (lf 7969849206241004863510) (lf 105015575691422) (lf 105015575691422)) (lf 9076870067985174806694) (lf 119855827861562)) (node (node (lf 1319071) (lf 1130485979237498892) (lf 1319071) (lf 1319071)) (node (lf 8486466157489704943750) (lf 972886383511928902) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2023641) (lf 981902372551442472))) (node (node (node (lf 10000375941) (lf 1035940071326974004) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292645) (lf 1130514568285077542) (lf 97318390292645) (lf 97318390292645)) (lf 52232775721031) (lf 3424567)) (node (node (lf 1187857) (lf 1035927976967716918) (lf 1187857) (lf 1187857)) (node (lf 11437512780695877238806) (lf 7969732104954111623176) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 6376087639) (lf 3449251)) (node (node (lf 972878685320429704) (lf 1080969471202246720) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 4765294659) (lf 108862389141536) (lf 4765294659) (lf 4765294659)) (lf 7584211051) (lf 1035945571099918422)) (node (node (lf 11476967587) (lf 1130496974890811412) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 108864805060676) (lf 1663051) (lf 1663051)) (lf 3252619) (lf 963864884029063212))) (node (node (node (lf 40134925950981) (lf 1008926169741606964) (lf 40134925950981) (lf 40134925950981)) (node (lf 7449468971) (lf 1130512369932877872) (lf 7449468971) (lf 7449468971)) (lf 9076798001593970114710) (lf 3457353)) (node (node (lf 1812127763) (lf 109958276907066) (lf 1812127763) (lf 1812127763)) (node (lf 12953526455) (lf 8191327221019652587528) (lf 12953526455) (lf 12953526455)) (lf 1013431976714764448) (lf 123154362794024)) (node (node (lf 14832279693) (lf 8855392030659290234956) (lf 14832279693) (lf 14832279693)) (node (lf 55530505183301) (lf 8191327236412815376420) (lf 55530505183301) (lf 55530505183301)) (lf 1974385) (lf 112155286732840)) (node (node (lf 125905692565667) (lf 1130512368188047382) (lf 125905692565667) (lf 125905692565667)) (lf 112713566560397) (lf 3293453) (lf 864785693569187884)))) (node (node (node (node (lf 1138821) (lf 116553870164020) (lf 1138821) (lf 1138821)) (node (lf 819750800901554310) (lf 1130496975696117792) (lf 819750800901554310) (lf 819750800901554310)) (lf 1071978770998051014) (lf 3277089)) (node (node (lf 81000834017446539126980612) (lf 981884780365168694) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91880723694654925561987088) (lf 16845930564) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1777865) (lf 3408225)) (node (node (lf 10256777044238822162438) (lf 1035951066443415610) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 34638576148527) (lf 130851816718356) (lf 34638576148527) (lf 34638576148527)) (lf 61029808365639) (lf 954863185621057590)) (node (node (lf 14966595743) (lf 1130493675550572552) (lf 14966595743) (lf 14966595743)) (node (lf 56630151028807) (lf 107763951239216) (lf 56630151028807) (lf 56630151028807)) (lf 1126035161941164210) (lf 131948912001064))) (node (node (node (lf 1409359877) (lf 954873077803057204) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267570048622602) (lf 1130511269615927332) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 48933972254741) (lf 3260715)) (node (node (lf 1433745) (lf 8043681236124437119030) (lf 1433745) (lf 1433745)) (node (lf 3959857203) (lf 1130525566756962392) (lf 3959857203) (lf 3959857203)) (lf 1810651) (lf 3211631)) (node (node (lf 12416458901) (lf 8043744292016778559552) (lf 12416458901) (lf 12416458901)) (node (lf 35738356162593) (lf 118757322850326) (lf 35738356162593) (lf 35738356162593)) (lf 16175128777) (lf 126450682773515)) (node (node (lf 123708011454623) (lf 1130496974353940492) (lf 123708011454623) (lf 123708011454623)) (node (lf 48933166964745) (lf 14899675230) (lf 48933166964745) (lf 48933166964745)) (lf 2056411) (lf 119853881704488))) (node (node (node (lf 13221666949) (lf 981901273039798324) (lf 13221666949) (lf 13221666949)) (node (lf 792728653582860428) (lf 1130500274902138922) (lf 792728653582860428) (lf 792728653582860428)) (lf 103367511432038939215151174) (lf 3244351)) (node (node (lf 2214731785) (lf 963875879145439290) (lf 2214731785) (lf 2214731785)) (node (lf 135802102669479) (lf 12349145096) (lf 135802102669479) (lf 135802102669479)) (lf 1008928926708973726) (lf 3359103)) (node (node (lf 50031738707987) (lf 8855392028460266979400) (lf 50031738707987) (lf 50031738707987)) (node (lf 13624713411) (lf 7305676355290286866468) (lf 13624713411) (lf 13624713411)) (lf 7449960551) (lf 94561892663336)) (node (node (lf 12013854883) (lf 1130514567077117972) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 111063962566726) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3326211) (lf 1080958476085526572))) (node (node (node (lf 79791760605864921497911300) (lf 1080983764853276724) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879702699) (lf 1130525564072607792) (lf 11879702699) (lf 11879702699)) (lf 53332287348809) (lf 3260747)) (node (node (lf 14161191059) (lf 981901273039798330) (lf 14161191059) (lf 14161191059)) (node (lf 4228341803) (lf 999900281742016524) (lf 4228341803) (lf 4228341803)) (lf 6913040483) (lf 3892740107)) (node (node (lf 120956615032972) (lf 8855464092651374805076) (lf 120956615032972) (lf 120956615032972)) (node (lf 97926090784102505085681668) (lf 999900283486847014) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16175194289) (lf 123151745187880)) (node (node (lf 1026915284114751620) (lf 1130534358420930582) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 120960038027404) (lf 3260687) (lf 8412679162496524402732))))) (node (node (node (node (node (lf 155653) (lf 8855473077860397006892) (lf 155653) (lf 155653)) (node (lf 56627600613411) (lf 1130500273828397082) (lf 56627600613411) (lf 56627600613411)) (lf 6375989323) (lf 3162391)) (node (node (lf 106507) (lf 1035953265466703924) (lf 106507) (lf 106507)) (node (lf 12819226795) (lf 2056376) (lf 12819226795) (lf 12819226795)) (lf 14564384981) (lf 3490133)) (node (node (lf 1220629) (lf 981902372551442490) (lf 1220629) (lf 1220629)) (node (lf 532539) (lf 90169885884436) (lf 532539) (lf 532539)) (lf 15369789603) (lf 116553870114827)) (node (node (lf 4228128799) (lf 1035947768177016922) (lf 4228128799) (lf 4228128799)) (node (lf 125907840311429) (lf 118758396592166) (lf 125907840311429) (lf 125907840311429)) (lf 811059) (lf 100059450884136))) (node (node (node (lf 1335431) (lf 126450682773556) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 1130512368859136032) (lf 26940786663461) (lf 26940786663461)) (lf 5704933395) (lf 3227941)) (node (node (lf 11610988677) (lf 7379562420672666271798) (lf 11610988677) (lf 11610988677)) (node (lf 132503030849709) (lf 16845946950) (lf 132503030849709) (lf 132503030849709)) (lf 1558295504352788506) (lf 3424613)) (node (node (lf 7896026205551422750854) (lf 126450951569466) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115691372719) (lf 96767089967126) (lf 106115691372719) (lf 106115691372719)) (lf 13208400238163494748198) (lf 105562176487482)) (node (node (lf 14966579351) (lf 1130507969201946632) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821735768159698950) (lf 118759067680816) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7986798679) (lf 1080969471201902632))) (node (node (node (lf 4630618117) (lf 109958276907060) (lf 4630618117) (lf 4630618117)) (node (lf 95668988559498) (lf 1130534359360454692) (lf 95668988559498) (lf 95668988559498)) (lf 121510599237829) (lf 3309873)) (node (node (lf 1302663) (lf 8043744286519220420662) (lf 1302663) (lf 1302663)) (node (lf 1387137825643986964) (lf 7231799291609604079624) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1810645) (lf 3457393)) (node (node (lf 14563942537) (lf 8486484164185122619456) (lf 14563942537) (lf 14563942537)) (node (lf 106115288670369) (lf 108861986488346) (lf 106115288670369) (lf 106115288670369)) (lf 1974473) (lf 1008916276754251848)) (node (node (lf 15101075617) (lf 16845471756) (lf 15101075617) (lf 15101075617)) (node (lf 13490512069) (lf 7969885257028256448574) (lf 13490512069) (lf 13490512069)) (lf 210014640652350) (lf 1080990361923141672))) (node (node (node (lf 319495) (lf 1080980466318344244) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 1130514568553513002) (lf 1433647) (lf 1433647)) (lf 135804653068487) (lf 3162439)) (node (node (lf 11879456909) (lf 105560230330426) (lf 11879456909) (lf 11879456909)) (node (lf 135802505322647) (lf 107761266884616) (lf 135802505322647) (lf 135802505322647)) (lf 53332690018337) (lf 3506559)) (node (node (lf 14698111123) (lf 981894677043822664) (lf 14698111123) (lf 14698111123)) (node (lf 15235342531) (lf 7305766427282834440228) (lf 15235342531) (lf 15235342531)) (lf 7449927727) (lf 1026915279751708712)) (node (node (lf 1351717) (lf 1130493676490096662) (lf 1351717) (lf 1351717)) (node (lf 8043708269824413548682) (lf 130855440597066) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3227913) (lf 981879282807029804)))) (node (node (node (node (lf 155659) (lf 954863182198259764) (lf 155659) (lf 155659)) (node (lf 88858040197222780681601030) (lf 1130512368456482842) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 7449862223) (lf 3293463)) (node (node (lf 1155211) (lf 1080990361923141684) (lf 1155211) (lf 1155211)) (node (lf 16040583343) (lf 1130512370872401982) (lf 16040583343) (lf 16040583343)) (lf 1777879) (lf 3342681)) (node (node (lf 14295408787) (lf 1080981565829988410) (lf 14295408787) (lf 14295408787)) (node (lf 532525) (lf 12349243412) (lf 532525) (lf 532525)) (lf 195719848542244) (lf 123154362794036)) (node (node (lf 6375596059) (lf 8855473108646722584676) (lf 6375596059) (lf 6375596059)) (node (lf 8412670170696942895236) (lf 8781650069469870669862) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2023635) (lf 105557411708968))) (node (node (node (lf 1597579) (lf 963875879145439284) (lf 1597579) (lf 1597579)) (node (lf 1333091880732508196) (lf 1130525562998865952) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 14295916739) (lf 3260711)) (node (node (lf 7527046280383705464964) (lf 8043645207327418089526) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132504104607889) (lf 16845979722) (lf 132504104607889) (lf 132504104607889)) (lf 120410684874907) (lf 3408231)) (node (node (lf 10805764233) (lf 8043681241621995257920) (lf 10805764233) (lf 10805764233)) (node (lf 105565935550622) (lf 999900282413105174) (lf 105565935550622) (lf 105565935550622)) (lf 16577781959) (lf 116553870163979)) (node (node (lf 1297071879269629968) (lf 16845438984) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 8486430125394151096454) (lf 12752191550) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2023639) (lf 954875276826345512))) (node (node (node (lf 10000343173) (lf 981896874993221684) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131661) (lf 1130507971215212582) (lf 26941055131661) (lf 26941055131661)) (lf 990910679573217428) (lf 3473717)) (node (node (lf 1695903) (lf 8412697182392592056374) (lf 1695903) (lf 1695903)) (node (lf 65425170161703) (lf 7305631303900850290696) (lf 65425170161703) (lf 65425170161703)) (lf 6510338139) (lf 3391859)) (node (node (lf 972865490509791368) (lf 8855446067257749012544) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 106115624206496) (lf 96767761055776) (lf 106115624206496) (lf 106115624206496)) (lf 1630363545429098538) (lf 1035944471588290644)) (node (node (lf 2886000675) (lf 1130488178797658132) (lf 2886000675) (lf 2886000675)) (node (lf 13490495625) (lf 122058542137406) (lf 13490495625) (lf 13490495625)) (lf 3195139) (lf 864785690750517292))) (node (node (node (lf 1368199) (lf 1035945568885194804) (lf 1368199) (lf 1368199)) (node (lf 7449485359) (lf 138001058758704) (lf 7449485359) (lf 7449485359)) (lf 9076798002144061571222) (lf 3293511)) (node (node (lf 1204243) (lf 1008916274136809530) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 118756383326216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 123710025212121) (lf 116557292929064)) (node (node (lf 10403094669) (lf 8855473093253559795784) (lf 10403094669) (lf 10403094669)) (node (lf 42336097181763) (lf 118758262374436) (lf 42336097181763) (lf 42336097181763)) (lf 131957436039342) (lf 3892740136)) (node (node (lf 55528894341157) (lf 138001058545686) (lf 55528894341157) (lf 55528894341157)) (lf 981897982089117834) (lf 3195149) (lf 8043645201829859950636)))) (node (node (node (node (lf 548899) (lf 100062672109620) (lf 548899) (lf 548899)) (node (lf 88859811120685952352403462) (lf 1130534358689366042) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14966972615) (lf 3178785)) (node (node (lf 1155085) (lf 918834384642457654) (lf 1155085) (lf 1155085)) (node (lf 62125695672361) (lf 1130525565012131902) (lf 62125695672361) (lf 62125695672361)) (lf 1777877) (lf 3490139)) (node (node (lf 1237015) (lf 119853881704506) (lf 1237015) (lf 1237015)) (node (lf 4362592315) (lf 111060607123476) (lf 4362592315) (lf 4362592315)) (lf 15369543845) (lf 864791188308672523)) (node (node (lf 10805829787) (lf 1130485978969063432) (lf 10805829787) (lf 10805829787)) (node (lf 43435608825923) (lf 118758665027626) (lf 43435608825923) (lf 43435608825923)) (lf 2056371) (lf 123151745237032))) (node (node (node (lf 7158066364012550996100) (lf 1035933474257109044) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 58827831877675) (lf 1130500274499485732) (lf 58827831877675) (lf 58827831877675)) (lf 8043744303020015894674) (lf 3162411)) (node (node (lf 1187979) (lf 864791191127326774) (lf 1187979) (lf 1187979)) (node (lf 1080969475564880016) (lf 16846094424) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 15101305051) (lf 3391851)) (node (node (lf 14563860617) (lf 8043699256020504772672) (lf 14563860617) (lf 14563860617)) (node (lf 1581121) (lf 8191210135125922136086) (lf 1581121) (lf 1581121)) (lf 16175128805) (lf 119852807700491)) (node (node (lf 12953329823) (lf 1130491476795719692) (lf 12953329823) (lf 12953329823)) (node (lf 1646665) (lf 999907981276201030) (lf 1646665) (lf 1646665)) (lf 2023609) (lf 1008923970718318632))) (node (node (node (lf 11074117765) (lf 112157300195380) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292621) (lf 16845684774) (lf 97318390292621) (lf 97318390292621)) (lf 52232775720983) (lf 3522871)) (node (node (lf 1140957193) (lf 8855473083357955145782) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957927) (lf 91268592222216) (lf 101717107957927) (lf 101717107957927)) (lf 6376054815) (lf 3187075)) (node (node (lf 972878685320413320) (lf 918844282260521032) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 5033730115) (lf 91270471270436) (lf 5033730115) (lf 5033730115)) (lf 7584211047) (lf 1035945568885194763)) (node (node (lf 12013838499) (lf 1130500273425743892) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 111063828348996) (lf 58829979623499) (lf 58829979623499)) (lf 3260675) (lf 981879282806980652))) (node (node (node (lf 40134926016521) (lf 1026940568519524404) (lf 40134926016521) (lf 40134926016521)) (node (lf 4228243495) (lf 1130514568956166192) (lf 4228243495) (lf 4228243495)) (lf 1777753) (lf 3490121)) (node (node (lf 10134659219) (lf 1080973869248479290) (lf 10134659219) (lf 10134659219)) (node (lf 12953526455) (lf 81373255860236) (lf 12953526455) (lf 12953526455)) (lf 123709958095008) (lf 9060565032)) (node (node (lf 87971266199692) (lf 1026932872340865100) (lf 87971266199692) (lf 87971266199692)) (node (lf 55531042054213) (lf 93469628776486) (lf 55531042054213) (lf 55531042054213)) (lf 24696987758) (lf 116553870114856)) (node (node (lf 125905692565637) (lf 1130514567211335702) (lf 125905692565637) (lf 125905692565637)) (lf 121509793800333) (lf 3162383) (lf 8855301941074556616748)))) (node (node (node (node (lf 1204357) (lf 117653516009524) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 1130500274231050272) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1728595) (lf 3326241)) (node (node (lf 9887797121270329483274) (lf 1008906378532044854) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 91882494582086001678942224) (lf 1130522266879852612) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1794139) (lf 3490145)) (node (node (lf 10256777044239291965446) (lf 123152416636986) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4228341815) (lf 7305649325995941199894) (lf 4228341815) (lf 4228341815)) (lf 61029808136231) (lf 963870384875814966)) (node (node (lf 10671579287) (lf 1130494775062216712) (lf 10671579287) (lf 10671579287)) (node (lf 56630687899719) (lf 108863462883376) (lf 56630687899719) (lf 56630687899719)) (lf 2023543) (lf 981890277923356712))) (node (node (node (lf 2483101701) (lf 963880277192015924) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 1130512369127571492) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1531272257522516036) (lf 3309867)) (node (node (lf 1695889) (lf 8265042165009354391606) (lf 1695889) (lf 1695889)) (node (lf 3959873587) (lf 1130534362850115672) (lf 3959873587) (lf 3959873587)) (lf 15101305045) (lf 3285391)) (node (node (lf 12416360585) (lf 8265105220901695832128) (lf 12416360585) (lf 12416360585)) (node (lf 4362477601) (lf 122055857782806) (lf 4362477601) (lf 4362477601)) (lf 1892553) (lf 7114014727)) (node (node (lf 1319057) (lf 1130500272888872972) (lf 1319057) (lf 1319057)) (node (lf 48933166948361) (lf 15973417070) (lf 48933166948361) (lf 48933166948361)) (lf 2056413) (lf 1026943867054456872))) (node (node (node (lf 13221798021) (lf 1008922871206674484) (lf 13221798021) (lf 13221798021)) (node (lf 96768634470564) (lf 138001058709546) (lf 96768634470564) (lf 96768634470564)) (lf 122610110882003) (lf 3277119)) (node (node (lf 3288473609) (lf 981890277923356730) (lf 3288473609) (lf 3288473609)) (node (lf 105015642841255) (lf 999900281473581064) (lf 105015642841255) (lf 105015642841255)) (lf 1008928926708908190) (lf 3383707)) (node (node (lf 10404224882845061103626) (lf 8043744296414825070664) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 14161584323) (lf 7010555471708161441828) (lf 14161584323) (lf 14161584323)) (lf 61030076833871) (lf 864785690750451752)) (node (node (lf 15235080355) (lf 16845537300) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385855918090) (lf 118760544075846) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 3482023) (lf 819749694074175532))) (node (node (node (lf 9740205152082650513412) (lf 1026943867054456884) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11879702695) (lf 1130534360165761072) (lf 11879702695) (lf 11879702695)) (lf 53332287332425) (lf 3375445)) (node (node (lf 10403111059) (lf 1008922871206674490) (lf 10403111059) (lf 10403111059)) (node (lf 4228341787) (lf 104463000387596) (lf 4228341787) (lf 4228341787)) (lf 7181475939) (lf 105562176487476)) (node (node (lf 120957017686156) (lf 981902373625217110) (lf 120957017686156) (lf 120957017686156)) (node (lf 97926681079912863791333380) (lf 104464745218086) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16175186096) (lf 125351036878888)) (node (node (lf 125355399856260) (lf 1130491477735243802) (lf 125355399856260) (lf 125355399856260)) (lf 990904631520952460) (lf 3293455) (lf 8855401020266358947884))))) (node (node (node (node (node (lf 286725) (lf 1080958476085968940) (lf 286725) (lf 286725)) (node (lf 30239724216359) (lf 138001058578458) (lf 30239724216359) (lf 30239724216359)) (lf 7449731147) (lf 3211543)) (node (node (lf 221195) (lf 125351439925300) (lf 221195) (lf 221195)) (node (lf 16040452267) (lf 138003608961118) (lf 16040452267) (lf 16040452267)) (lf 15101272279) (lf 3359063)) (node (node (lf 1243022085866012676) (lf 1008923970718318650) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 483381) (lf 91269397528596) (lf 483381) (lf 483381)) (lf 15504007363) (lf 117656804573236)) (node (node (lf 6375612447) (lf 8855473103149164445786) (lf 6375612447) (lf 6375612447)) (node (lf 8412670172896167502018) (lf 122056931524646) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1666396739890462770) (lf 864791188308672552))) (node (node (node (lf 1597575) (lf 7114014772) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 1130514567882424352) (lf 22542605918217) (lf 22542605918217)) (lf 6107619411) (lf 3162407)) (node (node (lf 13758472325) (lf 7527136373262611120182) (lf 13758472325) (lf 13758472325)) (node (lf 106114751766673) (lf 1130522267014070342) (lf 106114751766673) (lf 106114751766673)) (lf 122610245066955) (lf 3457381)) (node (node (lf 10134659209) (lf 1080990361923141690) (lf 10134659209) (lf 10134659209)) (node (lf 106115691372703) (lf 7969786155846221561878) (lf 106115691372703) (lf 106115691372703)) (lf 15504007367) (lf 105557411708939)) (node (node (lf 14966841503) (lf 1130511267736879112) (lf 14966841503) (lf 14966841503)) (node (lf 127008023060679) (lf 122057602613296) (lf 127008023060679) (lf 127008023060679)) (lf 7986798647) (lf 918844280247222312))) (node (node (node (lf 4630683653) (lf 1080973869248479284) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 1130496976098770982) (lf 1417261) (lf 1417261)) (lf 119311307415701) (lf 3326257)) (node (node (lf 1433735) (lf 8265105215404137693238) (lf 1433735) (lf 1433735)) (node (lf 1499191) (lf 7305586267904576503816) (lf 1499191) (lf 1499191)) (lf 1810637) (lf 3482023)) (node (node (lf 14564139169) (lf 8855419045659984740416) (lf 14564139169) (lf 14564139169)) (node (lf 869299194036617376) (lf 118757591285786) (lf 869299194036617376) (lf 869299194036617376)) (lf 131956832239816) (lf 1035937874518523976)) (node (node (lf 1335331) (lf 1130525561656688652) (lf 1335331) (lf 1335331)) (node (lf 14564270279) (lf 8191246185913173721150) (lf 14564270279) (lf 14564270279)) (lf 210014640521278) (lf 131948912394280))) (node (node (node (lf 581639) (lf 981902372551442484) (lf 581639) (lf 581639)) (node (lf 3288719403) (lf 16845717546) (lf 3288719403) (lf 3288719403)) (lf 122609976533143) (lf 3211591)) (node (node (lf 10805715081) (lf 1080969471201902650) (lf 10805715081) (lf 10805715081)) (node (lf 7010591510958326464662) (lf 8781532959386884407304) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 193520556818520) (lf 3539327)) (node (node (lf 981871590588432522) (lf 8486511190180933402696) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14161633475) (lf 104464611000356) (lf 14161633475) (lf 14161633475)) (lf 110620845065368920025317422) (lf 1035922479140667432)) (node (node (lf 29140078370853) (lf 1130494776001740822) (lf 29140078370853) (lf 29140078370853)) (node (lf 927853687049044106) (lf 122060286967896) (lf 927853687049044106) (lf 927853687049044106)) (lf 3260681) (lf 1008900880973905964)))) (node (node (node (node (lf 286731) (lf 963870381587218484) (lf 286731) (lf 286731)) (node (lf 88859811084653856798556166) (lf 1130514567479771162) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 13893198023) (lf 3195163)) (node (node (lf 1269899) (lf 131948912394292) (lf 1269899) (lf 1269899)) (node (lf 8781505959783715651750) (lf 1130514569895690302) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15101272277) (lf 3391835)) (node (node (lf 1220741) (lf 1008926169741606970) (lf 1220741) (lf 1220741)) (node (lf 434221) (lf 104463537258516) (lf 434221) (lf 434221)) (lf 1603336999258325028) (lf 125351036878859)) (node (node (lf 4228112407) (lf 1080989262411546724) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172895966150788) (lf 12349423658) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2023603) (lf 109955995090984))) (node (node (node (lf 1335443) (lf 981890277923356724) (lf 1335443) (lf 1335443)) (node (lf 1333088032240467976) (lf 1130534359092019232) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 14295916691) (lf 3309863)) (node (node (lf 647185) (lf 8265006136212335362102) (lf 647185) (lf 647185)) (node (lf 864788446912544912) (lf 1130522267282505802) (lf 864788446912544912) (lf 864788446912544912)) (lf 9224371956933029675210) (lf 3424615)) (node (node (lf 12416458903) (lf 8265042170506912530496) (lf 12416458903) (lf 12416458903)) (node (lf 105565935485086) (lf 7305766419586253045782) (lf 105565935485086) (lf 105565935485086)) (lf 15503777959) (lf 117656804573242)) (node (node (lf 1297089471455674384) (lf 1130525561388253192) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 8486466154191170060422) (lf 13154844740) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2023607) (lf 1026932871938015272))) (node (node (node (lf 11074084997) (lf 1008918473160097844) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 1130511269750145062) (lf 24741897609229) (lf 24741897609229)) (lf 990910679573102740) (lf 3359031)) (node (node (lf 1695919) (lf 8486484158687564480566) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503578662) (lf 87970057289736) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 53332690001999) (lf 3506547)) (node (node (lf 972878685320429716) (lf 8855464081656258527296) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 106115221553312) (lf 12349341728) (lf 106115221553312) (lf 106115221553312)) (lf 1957999) (lf 981902375571374166)) (node (node (lf 87650737709102135901454371) (lf 1130491477332590612) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14564270217) (lf 130854635290686) (lf 14564270217) (lf 14564270217)) (lf 3219847) (lf 900814488306352172))) (node (node (node (lf 1630343) (lf 117654858416180) (lf 1630343) (lf 1630343)) (node (lf 3154468903) (lf 1130507971886301232) (lf 3154468903) (lf 3154468903)) (lf 9076770979996205891734) (lf 3342663)) (node (node (lf 1543675923) (lf 1026930672914726970) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 122054918258696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 123710025179297) (lf 117656804573224)) (node (node (lf 14832328853) (lf 1080973869248757832) (lf 14832328853) (lf 14832328853)) (node (lf 55531042021443) (lf 122056797306916) (lf 55531042021443) (lf 55531042021443)) (lf 1080995317645164718) (lf 105557411659816)) (node (node (lf 88253503491431971867082756) (lf 1130507970141470742) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1679437) (lf 3244301) (lf 8412580083304722071596)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105557411708980) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100617059360931) (lf 1130493677161185312) (lf 100617059360931) (lf 100617059360931)) (lf 16040714439) (lf 3211553)) (node (node (lf 9887652990688889487364) (lf 954863182198292534) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62126769446957) (lf 1130534361105285182) (lf 62126769446957) (lf 62126769446957)) (lf 15101272265) (lf 3318163)) (node (node (lf 10256632915856606773254) (lf 1080983764853276730) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738356211759) (lf 118757188632596) (lf 35738356211759) (lf 35738356211759)) (lf 125909249589412) (lf 900819990092513334)) (node (node (lf 10805829783) (lf 1130488177992351752) (lf 10805829783) (lf 10805829783)) (node (lf 47833655337027) (lf 12349472816) (lf 47833655337027) (lf 47833655337027)) (lf 1859763) (lf 126450682773544))) (node (node (node (lf 1089541) (lf 105560230330420) (lf 1089541) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 138001058660388) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1744981) (lf 3195179)) (node (node (lf 1187975) (lf 8855301946572114755638) (lf 1187975) (lf 1187975)) (node (lf 1080969475564863632) (lf 16846143582) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 14832853205) (lf 3441003)) (node (node (lf 14564139159) (lf 8265060184905422045248) (lf 14564139159) (lf 14564139159)) (node (lf 4362592305) (lf 107762206408726) (lf 4362592305) (lf 4362592305)) (lf 1892581) (lf 123154362794042)) (node (node (lf 15100813471) (lf 1130493675819008012) (lf 15100813471) (lf 15100813471)) (node (lf 48933166964805) (lf 13557497930) (lf 48933166964805) (lf 48933166964805)) (lf 1777849) (lf 1026940568519524392))) (node (node (node (lf 13221601413) (lf 1080976068271767604) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 1130525563401519142) (lf 95119232770189) (lf 95119232770189)) (lf 48934106488855) (lf 3391803)) (node (node (lf 2214731789) (lf 900825483422728250) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091751) (lf 7231889363602151653384) (lf 105015777091751) (lf 105015777091751)) (lf 1008928926708973774) (lf 3219847)) (node (node (lf 1269787) (lf 8855355999663247949896) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 6494019616045590200356) (lf 5033746499) (lf 5033746499)) (lf 62129856897103) (lf 1035951068658057312)) (node (node (lf 15235063971) (lf 1130507970007253012) (lf 15235063971) (lf 15235063971)) (node (lf 58829979639883) (lf 118760409858116) (lf 58829979639883) (lf 58829979639883)) (lf 3285391) (lf 1008900880973856812))) (node (node (node (lf 9740061023700435124228) (lf 1035947767908483124) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7449468967) (lf 16845766704) (lf 7449468967) (lf 7449468967)) (lf 53332287348821) (lf 3162443)) (node (node (lf 10403094675) (lf 981896874993221690) (lf 10403094675) (lf 10403094675)) (node (lf 1515703) (lf 91268860657676) (lf 1515703) (lf 1515703)) (lf 123709958062240) (lf 981879282806915079)) (node (node (lf 120957017735316) (lf 8855464088253328293964) (lf 120957017735316) (lf 120957017735316)) (node (lf 55531042086981) (lf 96768163708966) (lf 55531042086981) (lf 55531042086981)) (lf 202317723713584) (lf 117653515960360)) (node (node (lf 94569074278532) (lf 16845553686) (lf 94569074278532) (lf 94569074278532)) (lf 120960038027460) (lf 3211535) (lf 8486403088396713525292)))) (node (node (node (node (lf 1335429) (lf 119852807700532) (lf 1335429) (lf 1335429)) (node (lf 1035927981061849222) (lf 138001058627616) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 5839167571) (lf 3359011)) (node (node (lf 11611021453) (lf 1026920777309962294) (lf 11611021453) (lf 11611021453)) (node (lf 91882494649641645491191824) (lf 1130525565414785092) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 52232909840411) (lf 3514795)) (node (node (lf 84023517546408279781031942) (lf 1080987063388209210) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228341807) (lf 90170020102166) (lf 4228341807) (lf 4228341807)) (lf 65427854647335) (lf 981884783653765174)) (node (node (lf 12819095707) (lf 1130496974085505032) (lf 12819095707) (lf 12819095707)) (node (lf 98530627489893313900199942) (lf 7969885249331675054128) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 974951) (lf 1026926274868150312))) (node (node (node (lf 4630585349) (lf 1008916274136809524) (lf 4630585349) (lf 4630585349)) (node (lf 783720904639398026) (lf 1130514568150859812) (lf 783720904639398026) (lf 783720904639398026)) (lf 1531272257522515988) (lf 3178801)) (node (node (lf 1302667) (lf 8486403093894271664182) (lf 1302667) (lf 1302667)) (node (lf 12282388627) (lf 1130534363252768862) (lf 12282388627) (lf 12282388627)) (lf 15101305037) (lf 3375473)) (node (node (lf 14563844233) (lf 8855401031261475225664) (lf 14563844233) (lf 14563844233)) (node (lf 106115691389105) (lf 91269800181786) (lf 106115691389105) (lf 106115691389105)) (lf 1974501) (lf 963875882433953856)) (node (node (lf 1581217) (lf 1130507969470382092) (lf 1581217) (lf 1581217)) (node (lf 1477229061188665412) (lf 999917876880851032) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 2048220) (lf 1035951066443415592))) (node (node (node (lf 1105927) (lf 1026937269984591924) (lf 1105927) (lf 1105927)) (node (lf 96768634470540) (lf 1130507971483648042) (lf 96768634470540) (lf 96768634470540)) (lf 122610110881991) (lf 3350935)) (node (node (lf 3288604689) (lf 1008911876090232890) (lf 3288604689) (lf 3288604689)) (node (lf 105015642841239) (lf 7231979435594699227144) (lf 105015642841239) (lf 105015642841239)) (lf 1008928926440472734) (lf 3408255)) (node (node (lf 10404368998033136959498) (lf 8265105225299742343240) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15235326147) (lf 96768029491236) (lf 15235326147) (lf 15235326147)) (lf 7449960527) (lf 900814488306286632)) (node (node (lf 12013887651) (lf 1130534358286712852) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385788735498) (lf 122059079008326) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3547567) (lf 7084369473998944649260))) (node (node (node (lf 9740205152083120300038) (lf 1035951066443415604) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 12819243183) (lf 138001461477438) (lf 12819243183) (lf 12819243183)) (lf 1549287205854937160) (lf 3391829)) (node (node (lf 12013723795) (lf 1035944469373550650) (lf 12013723795) (lf 12013723795)) (node (lf 3959775259) (lf 108861046964236) (lf 3959775259) (lf 3959775259)) (lf 7181492323) (lf 105557411659787)) (node (node (lf 1302559) (lf 8855446079352376918102) (lf 1302559) (lf 1302559)) (node (lf 117111747289283) (lf 107763280150566) (lf 117111747289283) (lf 117111747289283)) (lf 974947) (lf 126450682724392)) (node (node (lf 125355869642884) (lf 1130493676758532122) (lf 125355869642884) (lf 125355869642884)) (lf 120960037978252) (lf 3178773) (lf 981879283881033772))))) (node (node (node (node (node (lf 548869) (lf 100059450884148) (lf 548869) (lf 548869)) (node (lf 56628540153895) (lf 1130507970409906202) (lf 56628540153895) (lf 56628540153895)) (lf 6375989319) (lf 3227927)) (node (node (lf 352267) (lf 1080989262411497524) (lf 352267) (lf 352267)) (node (lf 12819226791) (lf 138004682702958) (lf 12819226791) (lf 12819226791)) (lf 14564384969) (lf 3424599)) (node (node (lf 1243039678052057092) (lf 1035945568885194810) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 483373) (lf 93468420816916) (lf 483373) (lf 483373)) (lf 1876069) (lf 117653515960331)) (node (node (lf 2080595991) (lf 1080983764853407834) (lf 2080595991) (lf 2080595991)) (node (lf 7822338331541218279556) (lf 130853024677926) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2056439) (lf 963870381587218472))) (node (node (node (lf 1204363) (lf 900825483422728244) (lf 1204363) (lf 1204363)) (node (lf 26940786663433) (lf 16845635616) (lf 26940786663433) (lf 26940786663433)) (lf 14430150867) (lf 3211559)) (node (node (lf 112711552835717) (lf 7822284278442500816950) (lf 112711552835717) (lf 112711552835717)) (node (lf 132504104607917) (lf 1130525565549002822) (lf 132504104607917) (lf 132504104607917)) (lf 122610245066907) (lf 3506533)) (node (node (lf 12416376981) (lf 131948912394298) (lf 12416376981) (lf 12416376981)) (node (lf 864796144030826654) (lf 8191147084731138834454) (lf 864796144030826654) (lf 864796144030826654)) (lf 16040911047) (lf 109960223064122)) (node (node (lf 8191210140627843104918) (lf 1130512367248523272) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 127008023109831) (lf 130853695766576) (lf 127008023109831) (lf 127008023109831)) (lf 7986667575) (lf 954873077803057192))) (node (node (node (lf 4630814725) (lf 954875276826345524) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131685) (lf 1130500274633703462) (lf 26941055131685) (lf 26941055131685)) (lf 121510330671253) (lf 3375413)) (node (node (lf 1695879) (lf 963870382929657910) (lf 1695879) (lf 1695879)) (node (lf 34638307680295) (lf 82472499068936) (lf 34638307680295) (lf 34638307680295)) (lf 1826911) (lf 3506545)) (node (node (lf 14564139145) (lf 8486511185782886891584) (lf 14564139145) (lf 14564139145)) (node (lf 106115624272048) (lf 90170691190816) (lf 106115624272048) (lf 106115624272048)) (lf 61030076604459) (lf 963886877550231636)) (node (node (lf 2617548835) (lf 1130534357749841932) (lf 2617548835) (lf 2617548835)) (node (lf 13490512009) (lf 111063425695806) (lf 13490512009) (lf 13490512009)) (lf 3162371) (lf 819749693805723692))) (node (node (node (lf 1122439) (lf 1008923970718318644) (lf 1122439) (lf 1122439)) (node (lf 3288719399) (lf 1130525563669954602) (lf 3288719399) (lf 3288719399)) (lf 9076798002144061571270) (lf 3227975)) (node (node (lf 11879456905) (lf 963880277192015930) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651925158) (lf 108860778528776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1585320401457315872) (lf 9060024331)) (node (node (lf 10805797013) (lf 1008916274808094792) (lf 10805797013) (lf 10805797013)) (node (lf 8338874188302428700867) (lf 107763145932836) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 131957436235982) (lf 94565113888808)) (node (node (lf 55528357437477) (lf 1130496975025029142) (lf 55528357437477) (lf 55528357437477)) (node (lf 981897982156300426) (lf 130856380121176) (lf 981897982156300426) (lf 981897982156300426)) (lf 3293449) (lf 1035922479140782124)))) (node (node (node (node (lf 286739) (lf 1008906378532012084) (lf 286739) (lf 286739)) (node (lf 88859811120682653817520134) (lf 16845586458) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 14966972619) (lf 3244315)) (node (node (lf 1400971) (lf 864791188308705334) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 16845881406) (lf 1450033) (lf 1450033)) (lf 15101272277) (lf 3440987)) (node (node (lf 1745045) (lf 1026940568519524410) (lf 1745045) (lf 1745045)) (node (lf 1564735) (lf 107762072190996) (lf 1564735) (lf 1564735)) (lf 195719848296484) (lf 126450682724363)) (node (node (lf 6375596055) (lf 1130480481410842632) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172896167501956) (lf 107763548586026) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 2056419) (lf 117653516009512))) (node (node (node (lf 1597587) (lf 1008911876090232884) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 1130494776941264932) (lf 1400875) (lf 1400875)) (lf 14698602707) (lf 3408169)) (node (node (lf 647199) (lf 8412580088802280210486) (lf 647199) (lf 647199)) (node (lf 1080969475564880044) (lf 1130525565817438282) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 9224371956933029675162) (lf 3457383)) (node (node (lf 14563942551) (lf 8486403099391829803072) (lf 14563942551) (lf 14563942551)) (node (lf 864796144030826654) (lf 104463671476246) (lf 864796144030826654) (lf 864796144030826654)) (lf 131407143297191) (lf 117653516009483)) (node (node (lf 10625756967207516225552) (lf 1130534357481406472) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8486466157489772093574) (lf 13289062470) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 16577650871) (lf 1026937269984591912))) (node (node (node (lf 13221568645) (lf 1026932871938015284) (lf 13221568645) (lf 13221568645)) (node (lf 26941055082509) (lf 1130512369261789222) (lf 26941055082509) (lf 26941055082509)) (lf 1761367) (lf 3408183)) (node (node (lf 7600842271574581133446) (lf 981884781439172662) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512784544503578646) (lf 90169080578056) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 6510338135) (lf 3252619)) (node (node (lf 972878684649324680) (lf 8855473088855513284672) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1597507) (lf 104464342564896) (lf 1597507) (lf 1597507)) (lf 62129856929895) (lf 1008923973335646294)) (node (node (lf 11208532131) (lf 1130494775867523092) (lf 11208532131) (lf 11208532131)) (node (lf 972888033719779464) (lf 8191327250706466537534) (lf 972888033719779464) (lf 972888033719779464)) (lf 3227907) (lf 954857684640104492))) (node (node (node (lf 1122313) (lf 1080981565829988404) (lf 1122313) (lf 1122313)) (node (lf 4228243499) (lf 1130511270421233712) (lf 4228243499) (lf 4228243499)) (lf 9076798002144061472918) (lf 3408201)) (node (node (lf 1812111379) (lf 1035937872303685690) (lf 1812111379) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 130851011411976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 123709958095064) (lf 119855827861544)) (node (node (lf 14832328845) (lf 954875278302806092) (lf 14832328845) (lf 14832328845)) (node (lf 46734412161093) (lf 130852890460196) (lf 46734412161093) (lf 46734412161093)) (lf 131407076245678) (lf 109955995041832)) (node (node (lf 88255274378863047984037892) (lf 1130511268676403222) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 42336231399437) (lf 3260685) (lf 8486367059599694495788)))) (node (node (node (node (lf 1106053) (lf 109955995090996) (lf 1106053) (lf 1106053)) (node (lf 127005875298467) (lf 1130494776672829472) (lf 127005875298467) (lf 127005875298467)) (lf 16040845519) (lf 3244321)) (node (node (lf 9887797105876965343236) (lf 963870381587251254) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 62126769446953) (lf 1130514570298343492) (lf 62126769446953) (lf 62126769446953)) (lf 1843417) (lf 3375457)) (node (node (lf 10256777031044682629126) (lf 1026943867054456890) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362592311) (lf 122055723565076) (lf 4362592311) (lf 4362592311)) (lf 1892455) (lf 918834388870463542)) (node (node (lf 12819112095) (lf 1130491476527284232) (lf 12819112095) (lf 12819112095)) (node (lf 47834058006599) (lf 104465416306736) (lf 47834058006599) (lf 47834058006599)) (lf 1728691) (lf 7114014760))) (node (node (node (lf 872488965) (lf 918844280247222324) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 1130507971080994852) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 46734814781461) (lf 3244331)) (node (node (lf 1302673) (lf 7527172402059630149686) (lf 1302673) (lf 1302673)) (node (lf 3691421747) (lf 16846274670) (lf 3691421747) (lf 3691421747)) (lf 14832853197) (lf 3457387)) (node (node (lf 10805747849) (lf 8412634137495366893632) (lf 10805747849) (lf 10805747849)) (node (lf 4362592289) (lf 108861718052886) (lf 4362592289) (lf 4362592289)) (lf 1974503) (lf 125351036928011)) (node (node (lf 15100813471) (lf 1130494775330652172) (lf 15100813471) (lf 15100813471)) (node (lf 40136939708425) (lf 14497022040) (lf 40136939708425) (lf 40136939708425)) (lf 16510550200) (lf 1035947767908483112))) (node (node (node (lf 11074183301) (lf 963886874261880884) (lf 11074183301) (lf 11074183301)) (node (lf 97318390243469) (lf 1130534359494672422) (lf 97318390243469) (lf 97318390243469)) (lf 52232641372183) (lf 3211583)) (node (node (lf 3288473613) (lf 954868679756480570) (lf 3288473613) (lf 3288473613)) (node (lf 101717107859607) (lf 96766150443016) (lf 101717107859607) (lf 101717107859607)) (lf 8265145767599913156766) (lf 3416479)) (node (node (lf 50031738740763) (lf 954873079279550536) (lf 50031738740763) (lf 50031738740763)) (node (lf 13356277955) (lf 7010528450110397169700) (lf 13356277955) (lf 13356277955)) (lf 7584211023) (lf 94561490010152)) (node (node (lf 11476983971) (lf 1130512368053829652) (lf 11476983971) (lf 11476983971)) (node (lf 58829979607107) (lf 130855037943876) (lf 58829979607107) (lf 58829979607107)) (lf 3318163) (lf 94565113954348))) (node (node (node (lf 9740205138888510980100) (lf 119853881704500) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449600047) (lf 1130522265537675312) (lf 7449600047) (lf 7449600047)) (lf 48934106603593) (lf 3195211)) (node (node (lf 12013707411) (lf 1008918473160097850) (lf 12013707411) (lf 12013707411)) (node (lf 1581241) (lf 12349177868) (lf 1581241) (lf 1581241)) (lf 123709823844512) (lf 9060171828)) (node (node (lf 120957017735308) (lf 8043744303011894837332) (lf 120957017735308) (lf 120957017735308)) (node (lf 55531042021381) (lf 12349390886) (lf 55531042021381) (lf 55531042021381)) (lf 24696987696) (lf 119852807651368)) (node (node (lf 125355869642914) (lf 1130525562327777302) (lf 125355869642914) (lf 125355869642914)) (lf 112713499443340) (lf 3244303) (lf 8412634126500250615852)))) (node (node (node (node (lf 1597573) (lf 123151745237044) (lf 1597573) (lf 1597573)) (node (lf 1035927981531652230) (lf 1130507970812559392) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 6107603027) (lf 3178789)) (node (node (lf 13758505101) (lf 1035927976698921014) (lf 13758505101) (lf 13758505101)) (node (lf 91882494649641645491159056) (lf 1130534361507938372) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 1558297154224275530) (lf 3375461)) (node (node (lf 12282159251) (lf 1035953265466703930) (lf 12282159251) (lf 12282159251)) (node (lf 4228309023) (lf 91269531746326) (lf 4228309023) (lf 4228309023)) (lf 13208400242012121219142) (lf 1008906381149601846)) (node (node (lf 14966579355) (lf 1130500272620437512) (lf 14966579355) (lf 14966579355)) (node (lf 98531217785703672605851654) (lf 8191246178216592326704) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 974935) (lf 1035933474257109032))) (node (node (node (lf 1409392645) (lf 1026930672914726964) (lf 1409392645) (lf 1409392645)) (node (lf 95669055742090) (lf 16845668388) (lf 95669055742090) (lf 95669055742090)) (lf 1531270608053633044) (lf 3244337)) (node (node (lf 1433739) (lf 900819988146356278) (lf 1433739) (lf 1433739)) (node (lf 100067571941522) (lf 76974940848136) (lf 100067571941522) (lf 100067571941522)) (lf 1843421) (lf 3408241)) (node (node (lf 14564139157) (lf 8265123235300205346880) (lf 14564139157) (lf 14564139157)) (node (lf 106115691389089) (lf 12349292570) (lf 106115691389089) (lf 106115691389089)) (lf 16175112393) (lf 105560230330375)) (node (node (lf 1843361) (lf 1130512367516958732) (lf 1843361) (lf 1843361)) (node (lf 12101460469257547055112) (lf 107764890763326) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 7449862207) (lf 1080989262411497512))) (node (node (node (lf 73735) (lf 1035944469373550644) (lf 73735) (lf 73735)) (node (lf 95119165653132) (lf 1130511270018580522) (lf 95119165653132) (lf 95119165653132)) (lf 122610110881943) (lf 3547567)) (node (node (lf 9731940489) (lf 1026926274868150330) (lf 9731940489) (lf 9731940489)) (node (lf 105015642742935) (lf 104462731952136) (lf 105015642742935) (lf 105015642742935)) (lf 1004422578034032798) (lf 3441023)) (node (node (lf 10404369013426501148682) (lf 8265123239698251857992) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 13624729795) (lf 12349374500) (lf 13624729795) (lf 13624729795)) (lf 7449960495) (lf 981879282806915112)) (node (node (lf 15235113123) (lf 1130488178931875862) (lf 15235113123) (lf 15235113123)) (node (lf 120410416455883) (lf 118760812511306) (lf 120410416455883) (lf 120410416455883)) (lf 3178761) (lf 864785690750566444))) (node (node (node (lf 13490004101) (lf 123152416636980) (lf 13490004101) (lf 13490004101)) (node (lf 16040468655) (lf 138001998348358) (lf 16040468655) (lf 16040468655)) (lf 1549291054346977352) (lf 3424597)) (node (node (lf 14161207443) (lf 116555346772026) (lf 14161207443) (lf 14161207443)) (node (lf 34638576050203) (lf 82473304375316) (lf 34638576050203) (lf 34638576050203)) (lf 15504023779) (lf 109960223064116)) (node (node (lf 2214846491) (lf 8486511200076538052698) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311491) (lf 108862791794726) (lf 125907840311491) (lf 125907840311491)) (lf 974931) (lf 7113965608)) (node (node (lf 1368103) (lf 1130494776270176282) (lf 1368103) (lf 1368103)) (lf 1695823) (lf 3195157) (lf 8412724198492798189612))))))
set_option maxRecDepth 524288 in
private def p25020 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16e45318c1314c11726031826b016217dc2e886290be6172431e8cb518ae0b1419483330aa60a7a686c08f050608fc1218245038a3222685c1cb0a36084a684c6cf0c51341e08a89e69a0b088c11389989a07093c1258a309a03185c67fc6cf0bc53386031822719c133ce06e8cf3142d33f62a38a5099f729446098a4e99f300245294cf7837e136a67ac0610162325c08e4cf381b605044cd4cf18b72113c22b84df14a933be1ac83fc99db032c1984ceb8b72304c5514ce981ba036c4cb4ce782822672672c181030e27ea671c2471369338601c807498e3164c2c3819718e20bac1984cdf94a2146c5504cdd8daa17aa628cc510535336e2dc89ff141a146c6098a0a99b32a8c6558ab499af142c631c58518c61a7a66ac08700c6072c65a823719a7189c668c6d50c69325664a86289957104c6554ccf94a226a465a80db182133362f986d30bd1332e2a88922999316ec0958cc7824a05d2662c5bb0092012c0bc4cc38aa2200a660c40508122a8265fc5d1197b17dc0584c93816217cc2fb85c90ba2177c3338c9300f132ee36786669973018c0328a4e996f07141214cb583960832659c35508ae0e8a655c5b9195532c604280871406296461b8283195f00b41214cad82d2286a62ac17f0302280c62a89e89957119426f4ca98b7210142048a73182629c2653c54706aa12741ee4ca5811a3152651cc13154d32865058c131419085e07885d48013002410b8a82993f1f141198798993b01d400181148c87190c0584217850e16ec16a8c71066206740bb4009850e01ac00481cf042d326e64b80b08bab17540584c998d9e181a3d1c7a10aa21e8a64bc607192b1b3c2fb45d58baa17e2321c5fb053a175e2eb86429927001c1cf4c7b8a8e27ca637c085010e2802626c0db13551ff636986028ecb018463746f580ea02c462685de80130a1c004806b042f085c54145cd81ba289a1edc28700d6085e16a821880130a1c0458c9304b62adc2dd85b9003a00b40188c6d042e325405b80cb02fa06940cb80ab07d605d41f6800903421bd2004c02d18da07141438c9304b6021c138876500c200242e68a0314f229cc078840b093a151c1ed8c7b02b9173611482470b9a2a0409d89a88b9b09c404385b9080a151c3fe82370c6a17342fa80b101ba27ec24e8a2a801328cc4fe8a15148228f407880dd00113256143832d06620b543cac1bd06991d961438c9304b61d9419882d505be27aa3b2c02d18da00c42dc80cb034a06841f589e913c6277c4f989f7048e151c24e87fc8deb32544f34217850e022c649825b156e1bd416a82170eca325c3ca8a5a992f1f042a9857b0f8928e651c8999076e28ea3cac2330ab21e523b2c7670ab21d9237ac02d18da00c400e82870116324c12d85b90652310419883330156032c0be81a50342065c1f683eb192e27a44f389e113ee278c4ef89f304d6021c06e840b093a091c37a8c52992f096c0308c95192e09c40438a73147a2894557824701ba102c6294c978a8e1d9c1838796992b286452c8a0114ce298c06e826b010a03c4004c40b093a0022649c1d70485324628b83a2991f0ccc0d54c8d867a0b541944c8b8c5617562ea86090229322613380630162314c2fb83330ba20ca431482c50415321e19982c50651321614c8c0f0415320e369862499030974130808f050631f263fc26118fb074412146798da6198a308c6d50be900260ae860d0c2217342ea85f50cf202c400483d88683065c13e8341065931ee30886bb0cf131e606e8c77835602c4626861298eb0ca4639c33104fa0d32638c197067e0cb2637c0f1016217cc2fa85f70b9217342e886130c1a181c0d6815d0992045a636c19d186d31ae30486bb0c5531a608a807518cf180c36985de98cb1b542ff4c638db61b220fec08f03f93186609847098bf1b5c3594c5d8c5a02c42eb85fa98ab16e462a41fd850608fa0fbc1f7003a07f262dc33f065131660468c5498af072c1054c5581f60592629c29918a302c4627c63d189b1b4c2f94c4b8b72101c2018c499552304c5584c47818603141984c45987e290a621c48508d5310605b80b9066130fe0e78218987b019c61e46c38dc215d42edc5db0d8530f60408147028602dc05c80e7069a0cb261dc03103e930e607382b0986f16e461ac08d02c90cae2c8858707560eb4209846a86530cac06483289867032c19645dd8bba194a240c4810b6d076e0ec81db0b3130c609082ea8c931b5c3244c2f8b460e6c22c4c2d819a1372615c5ad05e616da614cc0b0065200614b8800984f16842e24c258db61932611c4e50cfa1b5c34c4483884e120c261810f0895308615b8207059919fe368867e983f116433d86858db61a1211ec283047930762e085730db21b6c35e4c1b8b420c5c1664c1988ee305e20e843a982b006c017838698270244206835f07d5304614d8c0f8c4a1b4c31e452b8d761822292c5250a561662606c0c1018e00ca605c1d303aa1662604c06d081a0ea2603c417019d301625e83fc98071514600c5a90b6d2ffe03380e701012ff60338bfb879602025fcc0e906860aca5fbc27f0ad911be2c3846b121111a6237858b08d113664d4849d1359135626c80cb09a92fd62c88bf3898a16f2350c6d70d412fc636d86d897df10ac216803297db1324212849e97d711e45f4c39b0779) (q (ReplayFast.packedGroup 6 0x17a405b81ab012a0ccc12282ac894332940cf89f71ae606744f682730326278406c817d00be03246bb80b10be61b4c30985df02d6272401c8075044a12826bbc0870106279c6af89b09ae716e4201840713e6304c4f849d5833a064c50f80d9033e2a4c0be805f0b7235cc4ea80ed022e115c5458c13151a02246bac403016135ce0ce8193143e03640cf8a9302fa017c0b589bd010602c46b8c403080e34c2647ca6d059227a2250c193194a05f44f189e1191e12826b7c17d016e032412f8a15191e0ab22adc26d0396021c2fc862b0162084c28b855b0ade312c55e4d2d84fa34b26b6c0f1030e021c17f82c902b6340c64c860e9ad734e44714611802a02c430885ca98fb15e42b44a33946629640478c7c9ad335a45094d4b83a2352a6b4c2ff14d1359e1f58a729acb074412e4d638cba19b26b0c5790565357e0458253047d357613f8d5b8af215aa666cccd016135662fa80b09aaf03640698a1702d226da6aac0ef01da27fc65289e49aa7296417f8a6c9a9b023c4844d4b811e09441204d459a0206aa6a0c2ff02b5346602f80d3012a01dc689ccff0bd9340e078811499530bfc11a4c81833a31d613e832c8fd3107c21d4301810e08d216ac29d141e0b543f48d4b190201bc63a82f106022096184830310490c0618088e29903329404685930b0e064c61b81690042351417482ef12120974074834304f60acc29b821a8fd30b54507808d1952064c61b8169005a340a16acc81141e0a746a0806f1a9a344c63a82f10fd20b540ce8d19145e09f41138a328fd334ac5188ca50b26161c1778a370fd235441248a329aa316ec13d82ad016e038c6a7cc3701ea05ea689ca0f194a32046a68d2b1a820a742c9858702d228d40de81bb1a9e0bbc51b87e919c6344c5194d4f86820b545198227145d3536507829d1a9207d46a5cca50b26161c01681cf18da0bba6a4c08d0b7616e400d805700a605940c9817a9a2709ec1564c81941e0a740378d13190231d41788835906a2092689cd411a26079468ac3071049344e507808d03c6064c0b48c37005a3454681c26104be32c613c8242906b0c0c41a4ca9853a283c03782f518e9320614e8a0f00de31d417883050612238a63acca50b26161c0a48d2105d1315602f80d9030206ac08a8c990c2d2a462dd85b9152117c634a85f0988727f4613c0e304ae0ab2548c4f709a929ae09889949213075c140824291ff3294065819f0ad627dc429c5bf13f11b9613d82188c631b1431846d98b0e1644238812f08cd1a36024817a8ca704dc09d8348853b0a7469c8d3f061e193617b846f837a0d2219fc27b187d0a7614e833f1a8e281c53e811308de27542dd85910c9a2a4422588ff08722a24329891b0cbf06fc27b46538b0e164423d847511e224241e1846c8c9b16e448984971236132c549848b09a911be2dc89130b2203d461b819f1526134409f846e867f35041948653067e0674198828704fa197c3268a4914d6088c51a465f85ee0ca219fc5bb140a0cfc0ba46539a42346c50244a18b76032405b819309420ab2167c33d06510a7614e830510250a761818301059e0a7453e864d8c9a28141a08c6d02d200b400d8c8103e9193663a819d14090a7616783031a82193419f833d0ca60cc405f80cd04c60a0c1458cf90402197c6528c6d005a006c07581f5048a289c67c8063156e1a3436c8ce9044e26744c9818105391b666588c5514b232a44cf823701b2340a346ccf900c62adc2dc81470d1a27a46588c5514b229dc11b86370d9e181c08b844f08a6137c53c468d8b7616e406e8d13030206144fb84f709b5197e2dd8a03044e265432ac13b02e9194e326819d0342069450885b90b0e164432a464d859e16e42c385911a8e281c089864d14da0d0c329819f152619561828c4310ed194e04685b902ca16ec016801b01ea12840fa464d851e06f41a544a184ae05ea167c303059e0c061828834859f0c1416785b910ee16842dd86530cbe1b942e284c709a2132c436887f0382350a167c2bb0c9a1b6c34f85b910ee16846a082cf059a044c10388890a6a14ec44288430db2309c36e86d70caa1a341808307045e12843eb825f0b0202a4284837110a51b662dc88770b0e16446a4464d8b7221dc2d085870b22193436c82cf0b8a044c6a4c4c718871344265886d188621fa6a3ca07194a27b26a2c341190119f636b867c9a8712142784d418f2e0c143bf4d3b8486297269cc3331a7634e23f4c7e906261fc269fcd3b11c534f60318c57041632dc5004d3b86360c4c4594d39862e228269bc1c1069534d62b885689a67167c26785c49a6333ac5464d2f951a101454a4d2b811a34aa696c19d066134ae120823f005a032461b4ca583363292694c037007226f40b589d48bff17fc36a85e09a4f28042a38a0c89b313644ca4d259a362a0a67dc407080633ea691c229145d348607a8c6c9a3f14a42b74d1d839e07d268dc2f719130bd41944c118516099c03181cb19120ffc2b7856b0a2e15c46088cb49a330cc4178832c9a2f28940c089f29a2b1fa418287d699cb33944ef817f13c1158603185f90c5602c42b082129a27299414ec26700c6021c14e85510aae344611b8d038162184431a429d810e099c0318643053a157431e82370c671b4c3194ce39a06338c4dc4d0f881210146758aaa8ba3) (ReplayFast.packedGroup 6 0x14be06c817d0196032402f8789041e09d418ac5170ade2ada028c5bb012605dc0ba80c900be01bc03a8077044e08940288a3d03ff309c539405180a2032c05e85b918260f9c1f583f1147202a461d409382fa032c06480bd0b72164c2c38ca5033a067c0c981ff0af20c5404982ef1aae292c52a8a171ae633ec5228d2b0486091401883eb14a2022429783391b22291c6c58d5f0d7626dc2f780948a5f35cc6ab81ab18aa18646aa86bb139e17bc0b5824d812a26da049cd4d1b0a09344ea8092849b021c5324093812608c66a68a64812708c418a8579033a05f402f8093000634a408a826f1935024e0c9806f0126322c0ce80930bd6361418a8579032605f402f80b10be617dc12686d30d9e14bc30986070496046c6778a1a8bd709bc1328a6c812736140ce817d00be024c118824d016209bc547424d862a15e40c9817d00be17cc2fb86d30d9e184c3038115023603b467789b302d62732118c1931b0d024e6a6815505aa064c0be805f0126034c29782450462093405885f30da6184c6b781cf1a9207d2297c0d31b0a0c542bc819d02fa032c061805f012a34642f685eb07661b3c36a86070bea046c058844f08ae09bc1388a8b152a14bc1d74d85833e2ad26c1c0cb019210042028aa7157a35e6297856e862b0c540cf82c503fe29546a68a6702aa0b5406580c9018602f42dc8219006212841f58abd11ff151c557431583fe064c0ce817d0196032405e805f0b7223fc6ab8a4b142e32dc6b98cfb148a34ac1218245006207441f58a2f14a2022418a86d50bd602544db8d5f148e0ce4134822918a50c562fa861501620c540d54cfb83fe32dc2bc819d1496355c0aa82d502fa032c064805f010e09bc05885f70d9e199c67d8a510a8e295c2b785171966149c5274d73806e00e44db816b139d33ee0ff8cb70af2032c05e805f0b72304c1f58a4f069e0d6422b839d076e293265bc5b919f523fe47f89d58816128462548ff9a9a15e40ce88ff0cce19a436786bb0bee182465b8a5d13aa09c42508a94996f23fc33386cf0bee35340c9817d00be35cc50c80d9196e022425080b11aef09dc5344d7391fe199c36785f7032605f402f808704de361c0584c9186720a7a47fc8ff196d088606580c9018602f42dc8a8d18260fac5458031069e115c6488220996f35341628193033a05f406580c9018602f402f85b9043200c41f58a25151a298c06c808704de02c42f986d30c260c5c0d548ff9a9a0b142bc815505aa0324061805f11fe151c10f85170a5a32cc5304c3f8192030c61f48ff858a23fc2bc4c45858a03240618c4491ff0324061805f043e145c65984a10a5a2aa2429c3b7073d1c4e28b821a8af332940cf89f7033a27b40ff89e50942214a2adc0a904bd128606580c91a3d07fe0c9819f033a32940be80cb0192017c250855b13c227b44fb80d904e635cc0ff8d77016217dc36786290af208944f18d4b13ce072c10985170ade214a2bcc0c9017a315c1058cb713cd07fe652819d0ab627b4139819313c2036425085930b0e07fc177805f069627a411383390e2623fa2adc19300de15e42ad8c8b81b233a450d455b8af21284652819d0b26161c0ff82ef02aa0b540c9819f02fa032c064805f1916089c1128a6d14f2286c519855b0d7618646c58d911b01322e250817d1af209cc3c44c69819202f462b820b196e28623c4c05f193a1a54316820b001e001463445798942067c0be80c9017a017c2bc8d7904e6322c3c48c9d0d2a18b462b820b196e299a64ec05f0bce182c64e4c8b8af235e413984a1032605f4064805f01b2034c4d9816b1abe273450c80ed1916315a3c4c5791af209cc250817d0196032402f87890d7617e4315820b0422003428b80b10ade35fe2058c4a8f1315e46bc84a10f12362c6bf4c95992a08426bfc193019603246c147898af21284652819d0b26161c0ff82ef0b721e226bcc4a1033a064c0cf817d00be34a450f8a9301b201d42ef85e30da61b3c3018617023633be26781ac8af3055416a819d044a36342bc8d79146d15e66bf80c9016e36341598193044a361c2508ca5033a164c2c381ff05de055416a819f02fa032c02f8d850ab61aec6c8857919de16fc6138a408af3064c0cf8d931b1615e455e4d938af228b26c8c5b906262262677c22502aa0b54065819f1b0a02f42dd85b90a8e16fc6778aae9b1f28946098a229b171864304817d00be046c26481ac9b0b362c51f4d7f819202dc6c682b3032608946c3819f1afe36146c58a410b7e15e45214d8d832608946c3819f019603241998d7f1b0a362c5188a411a560a9c2b585bf1485362e6a58a649b1328646a58a149b0f03645134d858942055416a8193033e05f406580c900be156c35d86191b0228ac6c1c5bf1ab628b26c0c17d035535fe250815505aa064c0cf819d02fa032c064805f143e28dc06c8d4b14ba35f62ad86bb0c3206aa250c19d094235ee1648a8e9af3352c52e80cb016e032405e85bb0b720acc6138579152a151c5468cef87ce33bc1f544a183260674652805f13c227b406c827309420d2c6478227067223fc18d872491ff32940c989e1033a27b419c819f13ee35cc0be80c9016217cc369863d053e15c447f44a1994a12844d88037033e27dc6b9819d13da09cc0c989e101b205f402f80c91aee02c42f986d30c26))) (q (ReplayFast.packedGroup 6 0x40be805f1a8e287c51c8a93010a03646b881b7044e26ca455c52f036a0684455827304ce26ce6778a6c915714bc0da81a1149609a46778a468a5f06d40d0852f0c7318e413a8277149518e652b8273152914be55b852f036a068402880930b7218e452a8a93142222ac53382ff136610142048a9d99462aba4d9c8ab14ce072c0498a11010a05f406580bd00be16e405885f50bee1b5436786350cce08ec2a38aaf18260fac553834f06b2146c429c853153922ae0498a11010a05f406580c9018602f402f85b9048600c40e281d107d629045578225007610140db80b10a2e146c2f98aa70da6177c63047838a36214a31cc1b5034216fc54745f18a36294a2b0c547122514be0da81951b0d0f161d883ab078a11aa0dbcc5d041906d600089f480a300040d189f4800305f4064805f0b26161c089800100a214bc455830f04e60b2417781b50ac21e0c69e80d3036e066431c8c69136618a46af86cf1432196451741b785920c3c0898093034e17c407882c904e6032c06480bd00be06dc17f81b90422082c28b81c50ade090c6aac5bf14d106e60be85b90c5a1a54305811d099e134410781b9119134f60be82c904e606d43c44c0f8b7210142048d8e8be30c3c04981a7150a29e41a185f1111d1e0e00080510a5e22ac16481130b26161c18782ef036a1584139805f051e036c6078d3d0c721e0c55e4639859206d42b0830f03320d2c31c4783810a09cc6aa8a6705fe1e0a6aac17d0196032405e85b9048608fc018824507d6314c2028aae9a7b017c13982c9036a036c6078d3b8b7e2ada694c245047d303e06580c90ade15ac28b85711467303c108456184e6024c06580c9017a155469e86250da618f42df8a130ad615c46778a0301b60a7a0dac093141e089411382c904e605f406580c900be02140da8a1b1b0e36240e582ff0642196432d86cf0d7618a42b0821303fe28b20dac225044e0b240cc8ab5019206dc17f8a331a520d0c10784cb036a22b2694ca5b1a9628d20dbc5b9036e2262677c0cb0192356a65bc267019603242b7856b0a2e15c41068c0f981e0a7a645c199034a287a297c52f115722ac5474c6187560ecc03c46cb8dae1b2c2c248ab8002044c0648c71144d14be19980510002024c29785550c722ad22f8c08504e6032405e805f05fe299c121823f1abe071412289c50416034c01b80950be218b2320c3130f0518e604282c904e605f405b80c900be066468186090d7618ac31c8c69044e089450d8d89055a072c17f82450469178e36786071a051556508819913f514be18781130126131c0d881a6836f132c0db889a80a3000408980930196032405e85b90b26161c2c889ff142e31c40cc82ef149629540288205093a294460983eb149e11c401884570486291417f8319862e225a102c3171b2101460008a170332295465b80c9022631c452585930b0e0bbc04989ff010a05f406580bd00be16e40288a570ad615c41028a45048608fc018824507d6294424e820f054e291c06d82690c85083e2dc88ab0636236a102c001142e066452a80c9022631c4525809313fe16e42c3859105fe081446d849d09a2294463088d8840b00040d98a1680a3000450b819914aa03240898c710b7e292a000c31900a2294c0d280d9012605f406580bd00be16e4107852f191633bc30b86190d9e1aec2e785e30c0e18a42fc8641000201d411382050402280c53c808501e202c400a8403069e359a000c0d902fa017c0008003022e1554113820514f202c422b840319f733ac5394555889e036406580c90186017c03e83b30aaa28cc53c826d196a115c28b83af14e11556002800101b205f406580c900be099c14f80b1041a15c42aa856b156d33be06c8d80991703640be8d45188514be10782c5059e2a0a107c1a501b2024c0be80cb0192017c2978c3b05aa083c50189fd1a9635f45004c4380be089401d807486330c640288c3b0126283a61dc0f118a928be17f8320863306a40898093034e35ec5258c3b136e024c4ff805101b205f406480bd00be06ac4e7861906320bfc35d8a450c82090c11f8d5f03a209145238a2f04520a6261dc09313fe021402880d902fa032405e805f0356273c30c82ff0d7629142f7823f048a15e24e7c0f1010a28c40ad40518666014416283291af6273a51cc0c9017a07140e58d3a946316e4307860d0d9e1b543038615022e27560d6844f09c213524e7c33300a20b141948317149515e601b8094841f0364049817d0196032402f8225038e1e2464e82750d2a284c316820e8a5f036411382670f11083e10781ff8a2e15ba028c3330352024c2dd817714a607fc04285bb0352024c0bb805f02fa07fc68186030da6177c30486bb0c5614bc11282270c0e1b3c30780f1019201440ae815b093a15e45198a79045e06946a945798192357c6138a41146206946b68a368a5f03640be80cb0192017c3c4807504ce09b413a8005007628cc1078d5f0a2e15bc53441ff81b2024c0be80c903fe1e24133826d1406357c50041ff8126032411382250a5d014606c809302fa017c2dc80510d76182430c8d03023606b4506844f09c2304c26a8a0b08ae2842028c1a901b217940ff80508a5f310c50141ff8c5616ec0d4809302ee032c05e85b9007a07fc1f383f1153107fe01d8005019228f4297822703fd) (q (ReplayFast.packedGroup 6 0x31bc0be805f0abe0bf4058466992f6321c64f823502fa017c33481a51916273c4f64669993e214c455809300023534637817d00be2adc38980b104e219a4651c0f113cd1c4e389897b993e08d44558391000235342dc85870b2206a40cb81990942297454a8c9313da11c422b8a8d0a8e12744bd4c87993e08d442988ab012600046a68c6f02fa017c64382fd0162328c2afc3910b72161c2c884710abe2ada17ecc9f046a085c04980011a9a31bc0be85f50daa18340ae80f105fa27b2643cc9f046a214c455809300023534637817d00be056464380b10cd2328e0d28a5f94ba09c454a4669800235340be80cb017a017c2dc8ab704e2279c5338457093a312c531860907d61aec1a783590cd20e741db8a5e990f08d40be85b90be617dc36986cf0c26181c38984c7034a322c4eacc6913aa312a389c5f70d9e181c2f986d30c26327c10b8001012605f402f81a7191a287438989ef8356321c6814713993e214c00080cb0192030c05e85b913ee12744f983eb0e260d644f74c9f846a214c455809300023534637817d00be044c0d08c6914ba2a5413880b10bea1b5433b8c93194e2a32649c09300023534637885302fa017c11a88ab152a297413880b10196032406180bd0b720fac38983591511157e13889e714ce115c2af897a846b214c455809300023534637817d00be27ec0588235188b214c45580010126032c06480c3017a16e461f83eb0e260d64504423580023534532809300023534637885302fa017c45589fb016217d436a86350c1a0bfc0ad8011001e03c411a8245188a0ee455989f5025203bc4ed4c4b80be045a622c09300023534637885302fa017c45589fb016217e435d865b0bee1b3c3338217016e0324061839f0a2e0c8610f82ad058a0ccc1904c3f800235340498c0f85aa349c50943dd8a8e0f72510c09300023534500817d00be068c4f38d03139e0c440d549fb84de35da389c5f70d9e199c1a7803100be0edc389839e90a722ac3d1c409156d1d9e227855781e2045a250cc8b1526065c51542fd991a27aa10bc001042e0bf453684a1001115562a3823b001e056a009c26f05fe0044009816107ae08ea17ec093042e280c0008d4d14b20bfc0be805f094229ec17e8a1b0b7e29e40d189cf13d10bf60cc85bf14f1085e00084a1042d088602f8c92842f085c04980011a9a31bc0be805f001206d42aa8c8b143e281c54a8a5d1526065432c89ed016203c42fa82210daa127430682fd02c115562ab80011a9a00240da8217012631bc0be805f10a6196405885550bee27ec50c834b0d9e0bfc47186670a8e1d9a32cc4050cb115560cc8217000200246a681b50aae214c0498c6f02fa017c05885f30bf21b4c35d863d0cb616fc2aa8a6705fe0c841628c3f0f462902429c09300023534637817d00be28b45348d6903322af462580b10be617e436986bb0c7a196c1908c450f4708a412382988aaf017c0498001042e00246a681b5066a155a3b3c659019602f402f85b90b7e15643b38199144a304c1f58a23069e0d641cf83b714411d9e06580bd00be16e45578c1307d62a9c1a7835910a519662dc8c0f081610240cc8a9c8bc7304c55745579a9a31bc0be8c8b143e281c54981951ae227b405880f10bea1b543068221093a0572110c17d1ae202c42fb86cf0cce16e4546822118260b14545852f88ae33d210bc0011a9a032c06480bd0b7206a4651856b00120d2c0da8c9f0f4614bc19c8297152a297453e82170062073c1f5825b151a151c3b342178002024c5038d4d18de05f406480c300be086c10c852d058a0b5c54589ed0812085a297cca30002032c064856b001206a41a58c9f0f4635340da80930a5e155c5098a691366096c0e780011a9a024c6b48a1302fa0324061805f04322a1c16282d7064227e42f186588aaf024c0008d4d18de05f402f855718ed14be04980011a9a31bc0be805f140e2a542ab80b10a5e314a3d1c0cb019215ac14a829319821e8c54a4cc185260a543c58293052a032c064856b012600046a687a31ad1327e0d4800101960324651856b00120d2c6a680930b72330464f894511ca25441198a69140229742df81590636299c0d18c5513cd327e6a683390522327c52e4cc18002353406580c9194615ac00481b503520d2c049817d00be3304637864311ca25442ae8d691529330619c8a95198210142048d3099830ce40498a0700023534637817d00be3144058852f845217dc51b852f0d9e30fc4f68607058a340a651c8ab0af532866608aa908022ac2634ca93034627b262ec5f3016126ce19c82ff0fbd14be2978a3691571284000452f94fa0b5c61f41b58bd609a452e4051816231442f986d30c7a324452e8247146d000652980c90a5e06d40ca8051017a017c00088ab1456036462e8cef14f20ce465b81c50396090c53348ab9156032c064852f0ade145c0da8195012605f405e805f0b7231744d989fb01b2313c6348243006207141f581b701122832634cc6f1402072c0db4c4f8b72100c2038ca0936706d40ca8a2701b2021462e80011156032c064852f0ad615c40be805f19de31a44d980b10672313c14f4c69819603242b780bd0806101c6308339196e07140e582430ba131862938a7098bb089c4d9c52f19de29d2000c8ab01960324297856f0a2e06d40ca81a100a2) (ReplayFast.packedGroup 6 0x105c26f844f00be2aac1aa83a30a2e0bf42b74c3f882e357261dc0f1059233d254aca55157a163c2c38aa7151314c44ddc51b1245026e13c8d5e80a32ad4028809b1a7626ec4e7c009151d26ee028809b1a7622ae5478783991a2a0a2afc03b00f1085e05d82b2813701444e78d3b0136036c547827d14e9026e02888ab0136273c69d8ab7012216e406683eb06b20d3c1318c131afe062c042805f016217dc36786670abe09f44dd82170a3633e22afc051156e017c2af8a4b0f062a224eac20714a5273e4e789d514ff036406d8a8f14ea29b61a08a2693772adc5458a4f137629c24eac0511afe02140c5809b139e2adc138805f016217dc36786290b7222ac6098aa304e2000402f8a53151e072c28d8331058a084a110c35901c60ff204dc0510002273c04d8d4d14ba0a1c198832d00120b1416f83330682279c61d8a18813701444e78ab7115602446bf818b010a16e4532809b019a098c141827907d6157c5258a6d06b2146c06d822704422a2204dca6500a22adc455800113aa026c31c826b04ea0cb4523833d1491026e2dc8091048600c41f483ed047e09146bf818b010a026a537ca5314bf146c5514a3181520ff24f7c05f14ae2aa453d8a9f044e00f41db807893ab036c0698a6514ea357c4e149cf80a234ea4e0c0370131026e02f80b10be61b4c2f4809b0152270a4ddc2270b9125ee67f863680a3014455a42498ace15c41248c50842f017c2038cbf042d214e06d80d31375085e02f86670c520e7c1db8a4d14de072c113820c80a30144144827f04c6033405f849d0316021402f85b91556304c1f5835914a629d45518a99044e036c203803d076e085c0584221876e08821eec1cb046b089c0db405180a20f7400085bb0b7208d42b5856f115602441f383eb004a0d6406783fd01c213cc29c885312f626ce1db8a9892f7132c4754235893a10445554051861e00042dd85b9046a08bc13788ab0122304c20883e707d615ac2b78031004a007c1ac8571019e0ff406880508143270412e824b1365014607080a101c614a429981f91546062c042805f080e28fc5298a2714ea089402848ab893a2aaa1eecab507ba349454748539a4a157a33bc28b151d17460478285048600c42dc841107d50f7617f823485fb0a145324235893a16e4555809108220fac0188a65050a090a10bc5f719fe01e20acc44f022d024e55e845713f1000645580010332065c5478007956e16fc55a40019b0e000404980cb019216e411a80071416304c6bc8c3e800f08d404980011a9a31bc0be80cb0192017c0ac8007032a065c0cc89d510a602c42fa86d50c1a057417e8ca2800f056411a809300023534637817d0196032402f85b9000e06940d189d5115625ec609821705fa183436a85f50162288c69782ff1226273c2ae8a2c85fb05740af80f105fe27b210bc0c90196000411a81a513aa024c6a68c6f02fa017c2e889ef0161001e0008d4d000e22ac06480cb046a275455b8271042e323452d40079156000410b823510a605640498d4d18de05f402f80b105fa32340d08ab7012600046a68c6f02fa017c05885f50daa19dc0ac85b91462297c6098007002203c41ee89f2800f297c51885b91826024c0008d4d18de05f402f80b10bee1b3c30385f50daa19dc2f986d30bbe05644f58c4b089e001c1ee8a80800f032c061805f069e001c1d483b300ed297e11a8a7e946300046a68a5a85fb17d436a86770c1a31bc0be85b902be05740088a6505fe2a2c54a8c1307ba2a320acc235012600046a68c6f02fa032c064805f0b7205640ca81970332157c4ea82fd10a60bfc05885f50daa18344558659182628863b280f102b51d964fb849d13e519a655e849d0cd1196655485bf154d056611a800102fa032c06485b90eca06940d189d502b228844bd8c131af234bc17f8a23139e1962511c9f9080a27ca4e7c05f139d25ee0d181a5046a024c0008d4d18de05f402f8a2313e225ec0788a30944335345308d790ba127564ea826f04e22a2c6bc8a9493ab353452e8a611af227ea0acc7650346069411a809300023534637817d0196032402f85b9016217d436a860d0c6a25ec6098d7913de05640ad800f01e208ec63d89f882b31d944f785f70d9e181c2f986d30c260694263817d0b72056417f89d5143d27be2fb86cf0c0e17cc3698613034a00046a68a5d144228624bdc9f114c22a2c0788d408cb3196451645d18ba2101453448ff93f6297a3b2c235012600046a68c6f02fa017c17e885311fe069c4bd8ab704e202c42f985f70da61b3c30986070eca27dc4f78a2a8ecb00046a6823505fa024c47f897b156e09c44298c6f02fa16e424e8c45182628943b289f2988b08d404980011a9a31bc0be8a230eca27c24bdc2170002024c0d38c8d046a032c0648d7914fd23fe000823510a6353417e809318de05f402f85b90342157c17f826f016217d436a860d0c6a22ac0ad800f047625ec5538abd182623fa4bdc235093a16fc3344853819603242dc87131afe2a9c6c185e28e2735e455146698b7231222afc5b915162a4c609849d15190bf62e8849d14cd08d604980011a9a31bc0be805f1156214c11a8a131402311413880b0846b08d445580011a9a16e44bd8c870cd2244c17e81a514ba2a54649854715190bf63348c9f10a622ac04980011a9a)))) (q (q (ReplayFast.packedGroup 6 0x1442dc800109be113c009867714da000402f856b0ade15c428b8a8f14a629d461d832d044e0e84199864494db294c1338a748cdb22ac02885b900021f1426f844f0026017c547828b065a15ac2b783330ae2145c61d8a5314ea0e8c11386458cda0a7c32e86449157004c4558a6c943f05540bf8ce5143e0b7c1984a6d8f8a004c028808500be357455b8409151217c433386cf0bee02c40bf8c4514da287a622c341151d17c62f88c3b869e0d545558c058b722a6e04883ea951309d452945f1881216e400084df089e017c2f883a28f8b014454489268f871f0c2ac87c49513004c0288417156e104c2c78587151e2a2453a857b0012294c298851b044e1f042a887c2951300040668013151e26ce196833d1505249666589248d6709ac13a8a4680270144000801301a2036c0698a750f2e0bfc4e1808b0d66249c4f78ceb136529361648a3b8a8e22824d9c927061e131c2c985871556336430f8a5305de0b246ae88a10a8e2ada493c41315451ace028801301b2034c4e1808b01b629d43cb82ff01a2000403785b90b1e161c1c886b309b627bc6ae8927156e14c41f38a2714a60fc4276851b13660f3c47749ef80d609ec06746b380a2103c35949279aba07fe5558ab70a8e07fa3cbc9c301362992359c01301a6036c056805100be09345558a7513860d5404d8a6505fe151c11d86d50cca1acc1cf88f10aa6150c49346b380e61e5a11dc60d0c6a08ea0ffc3910b1e161c5448a528027004c67586b300a2004c20781ff08122adc6468767812216e420783eb06b20d3c6ae876693670ee41db8a9a8ecf021402f8a5314ea2a640e58227007a0edc03c85df0da6171c00a80ef01e2276c4fa812715051ace2dc80510002004c20784df089e02441f58359069e07fc1378189010a017c05885f70d9e199c3598cea8daf02442dc83eb06b200941f3827b019e038c60246b380be26cc1ce401380262aaa19ac2891af1004e02881ff002631141ff82ff080a0f543598ab705120cd2359c5b900020ffc26d830f0b26161c3598d5d1942155452b8cab05920bbc45046b3861e00042c98587154632ac1778d391a6e238a2abc33911c50cd62b785271545004e0ff826f03120144042800100be16e405885f50bee1b54367860d0c6a181c009855704762a846558413066a27ca2abc01303fe09bc042818900be02c42fb86cf0c0e01441958557191a1aca2abc5b900020cac26f844f00be155c2aa46b38b720144000832b09be113c0ff826f010a062402f80b10bee1b3c30384c70abe147628e861f99b227d22bcc05f0a2e06dc1138c608aab2aa465589f88a3b06240428c3a8657104c20b8aa88027004c0ff826f010a062402f80b10bea1b5431a860d155608ee17f826f031202142aa401380a2004c11d8ab1062b105c646423b86560a2455b4013862a07fc13780850312017c05885f70d9e18a42fa86d50c6a0bfc02884c70026294453981cb044e08ec65a84fd0a92147413bc6b30dae1b742e0401383fe09bc042818900be02c42fb86cf0cce17d436a86350c1a17cc369863d045e0c3c02880010b72004c126827709be136c146844f073a0e8c1dc85170ace15c45298a751566089c2768c91144d0cae0ff826f010a062402f80b10bee1b3c33385f50daa18d43068051002609da18ac051062a30fc558431583fe09bc042818900be02c42fb86cf0cce17d436a86350c1a0144009827704fe2ada13bc00100be16e412684df089e0c541d1424d882e2ada0ffc18900a202140ff824d14ca17443d18cea849b16e4000840f09be113c04883eb06b20d3c0188c13061e017c53289090ba2090c31c8279016217cc2fb86d30d9e177c33389ef1546017c1ce83a3076e146c52641ff83fe09342028aaa849b08c40ff827703120144532824d0af201440c48277010a017c05885f70d9e181c195855f8002017c2dc8a4f1956104c4f283358ece137a195c08f04ee017c05885f70d9e181c2f986d30c7a0c3c00085b90c3e031406684df089e2a8c655845d1476089c1958241048a0cd414c432b8bee1b3c31485f30da6177c02f8031038a0744106820b0a2e0b2419589e30766157a51dc05f191e046c4f4461f811e00042dd85b9047e090c1228023038a0744130861f0826137c26d80cf08ba038427b461f8be61b4c31e861f04ee29c451d82270076324e0f689bf86120a622bcc277010a062402f80b10bee1b3c31485f30da6177c1c8857914a2337c5398227041a001403a4579810a294c1aa808f00be02c42fb86cf0cce00042dc851b0746113c26f80cd048629d40e28234849b023c042805f0162014400082791a96026c11f8243048a008c0e2824d0af226d62dd85b90826137c26d80cf08ba03a427b45798be61b4c2f48085147626fc01d8094849b021402f80b10be61b4c2f485790076093402f851b044a06da2bcc5f30da617a40428579136907fe0288ab7082e07fc646c2891a3d07fe0008417031230fc17e81ff190e32ac63d8a4514b2279c645c2270f130b243c44c87954631162008aaa85fb09a41398a4683ff000461f84170312021402f80b10bee1b3c333862905fa321c5308c45050a07fa643c5b9082e137c2278189010a32ac63d8a451876279a63dc2851893149c2b74c4580be293c5308a71011e0a141218227038a083217ec5b90002) (q (ReplayFast.packedGroup 6 0x32940b289f1005a03ac08a82c50dc90f5e0758658850708cc043826f0012105c00983ff00be02c42fa86d50b96105420880c107ae0a0c55543d7810e002416a800100be16e45058a4f154205940e583d701d603d400a803913ad08ce11882328743038c074817a873f19e42ef42339aba0e7c13f80090182104420b84150466062c0fe801304e60a0a1cfc0d30f2d0a0e04483ff04fe002402f80b10bee1b3c3338a0f0f460e846528cb313e9062e00480010b72282c0c58a608467002400085b913fe062c52241fd801200042dc8a0d14c6062e6578164802706340c889f7194a2842004c00901b629d4009800901b2178a057ca4b156e16e42c785870a622a2c28d898280270004009800901b6034c05785b90b1e161c53a8a8f156e1e5c17f85bf12262ad42a3855915562444609840f0dae14c2057c00901a6036c0688013000216e453a8a8f13861e5c13f82ff01161cc40678417082a1e8c3c8800901b2289c00985bb0b7201cc47486d90cee1254277400980120a0a028ca73080629e2004c0510012062c0fe83ff015e004c04285b914ea3234529822718221e4411987b883fb07f453a418b83160a0a16fc33911b5062e0c5800907fe004c00085b90b26161c5478c8d05fe294c16f8aa318262aac201861f19b20b24177889885bf00241ff8c8d0802101c55587671569083e102820e8317062c141429f8672083a14cc5b915390a0e00485b9156e10242028aa318262aaa0c5c00914ca05861ff85d118f6321a004c0510026273c0b0818b156e002435982831366017c03785b90b1e161c3c887b90ab208cc2a385510f6e333c6098530850705844e781fd94ca0a0c0fe418b82c2273c000828b06620a64132818b058a021452982df191a27d43c187a301e2061c297418b939e0a64132800102c20a2c19882c5065a0ccc042805f044e315c31686250d2a1b4c2fd863d01620a7c0c585710f4615aa14cc1610516273c0fec00106620b14196833300be2994047890903fa090c5298245038a089c1338c8482c3261c042805f139e01440b08d4d036a02c42fa86d50c1a08c45478013010a0e7a0b0c987139e021402f86450c7202c42f985f50da61b542ef860d124e0a6454780130b720bfc4898ceb02c233f452b4161930e021400982ff02c2000c02f822700e90a665478a53130e021402f86450c72273c0288013044e29942bd8ab70482145c2a988aa8483023c05885f30da618f42af81b7058a07141028241048a0a62493c64500a2004c4934a1f8482091462849278b0e163c1c885310b72294c2bd8ab70a36249c4c2498783122a3a322c987139e004c2dc8a530c8a2a3a4c3c9cf14a629945478273011e0a14121823f031207141228986939f014453a49bd85fe0b2444c4645844e19124d9c22719f1261e042805f016217dc36786290026089c629820b058a0812365c6cb0d55249e2a88982924b29e422b89e8915716e44c3855913091ace3598ab68e27145c69a464585fe1e42028c00100a209ec32283ff11561c4c6bf8ab7080a1b5a455c3ff0802101c36bc5b9156a2aac36b84da8c8b014413d80010c8a06246228a1e8f8b249c3c187c5151e16fc2b047c5956e1e0e20a8aa28c8b01443c186448f47105c55a464580a23534009805f010a2a3c3228a648ac316e45538a67157a304c17f8561155d19de2dc890d099e240a32cc457022d191617f826f016217d436a860d02bd17c60c4818b15250146028827d000226ca2f1c00104fa0cb419e83411439157e64a80b08a3b09b462b4051951e004c00085b90b26161c02883ff0a3a35743d18aa3182632ac1778a23156e294c164855d119d14762dc851d1afe2af420484050bc6196228ec3ff1ab901460c4808500be01443228d5d0c7202c42fb86cf0cce181c55b85f10abe01443228189010a017c0008d5d0c7202c42fb86cf0cce2adc2f885b909be113c263851c8c8b004c2dc858f0b0e03040668413082e103c126892714a62aac298851b130624442a383130aa229944a18985054e08fa028c0511aba001a028c051000d0e7e17f815e80a303340c48013010a000402f8411082a2aac55a8a5315460d5413980b10bea17dc36a86cf0c1a199c1d08cb3073e0e8c4fa83b9089e014455945c981220f9a2a6c08f047e0aa4067445f937a026c52e43a18a2e31f2028c0c70b26161c0288123026a0b9a028c189010a03ac0ae4013802629fc3e2845f00a222ac1438d1f001101461d085b900a200043e284db09be004c62285bb1546117427b445f8742014426386450a9a117c04280010b72294c53a8aa30c3e089c6098187155610142e48d0d14c9117e2a685b900a200043e2845e8a9b19142a683a1002616e45458677182634ba322c3a10f8a2adc6ae88ab14a629d413386449157004c54746778c7219da22fc4db09be16ec2c9858704fa0d04196833109ee0cf422f82ea8cef0e8402885b900021f1426f844f0026021402f8a8b195627b407881870cdb02c464b81168c8b000402f828b065a0cc42b5856f06660b142b885170a4e3184527822714650e863e2801311560e8464689ce874322ac3e28051010a017c1d08ab7081217c435986670d9e17dc05881570b0e0e442c7853114a615ec28d8924874322ac2dc87c514da19b420083a1076e2aac04883eb06b22a621d0c7c51156) (ReplayFast.packedGroup 6 0x18e408c86d9011a329416585b90002059401680eb03160e44650805f046a02c42fb86cf0c0e0de402881190c721b6465282350b720234000816501d60b2c1c88ca1032207e4695824503f908d62c88587072211c42c7853101122ac44f98aaf19be115c3a941fd844e0e442c3858f0a62017c3b38c5318a2146c66583110abd07e65398c8f13d224940448cf483231b640468ca5059616e40008165005a03ac0c583911942017c1638645063a29cc04381cb19be08d20c5c0cd04861892028c1fd191a0a0c0008051031a064430f4051823207f41418249011a329400085b902ca03d4075805f00a2137c22781f913ca045c30186d30bbe062a0fcc1fd0b72000402884df09b604641418249011a32941658165004217ac142802f003600b417e85bb078a159c53a82270af211741d584f70a7e05a40e0825d03f2338c3ad83130eb10f160fe85b9000204641418249011a3294165816501ea17ac14282fd00be145c1e2822709da32d431686950bce062a1f3c2c90239062e08c818a878b04646304051823207f41418249011a329400085b902ca00840178051149e149c1e24051823207f41418249011a329400082cb0b72059401085eb050a03ac01782fd00a2089c2768579078a0f9c3c489f28af31e244f843c58b0e16441e243e78396021c02f85170af232d4201862d13ee1a541648c9c80a304645398a71191e27a4028808919ea0f9c22783b08bd70bf42b7852718c2293c1d08c8b13e113b63c489e687cf296402881cb0af1092617e8009000216e45018a0d141627fc06d82270492137c23289df031a1e22124c009141631ec50081cb0112280c11380db00be004c5088c4f0af20922141c1fd191a07f41c886d9194a0e8408c82cb0b26161c17e82ef05060a141638a7307bb294464589f28743002400085b90b0e16440c681830026278426f84db09da11b2165c0d901b632b442942c786aa100404482fd0b720234000816501d6329402f80b10be617d42fb86d30daa1b3c2ef85cb0c0e18a416382cb06f327946788116859716e4046800102ca03d40758ca500be072c00a803913a6272411382c918ad0b1e2dc808d0002059407a8a5913a2338452242838b7202340008165004200b465283910b0e16442b780cf0486145c06882830533137c3cb84da85070bf41c880090b0e16440098471050629cc52889f3155e089c22b82c90f0d0a0e02f80890802299452983dd14e907f606680c10b72000436c8165005a031c0fe82218a52086a0dac5eb036a29620fec0cd018216e400081190db20594016824301ea03ac6528009082e004c14183ff00be0bf40fe8087016217cc36985df03170a0c52989db19c229d208cca8f031600042dd85b90dae04646a6827b07421cc404883e707d608844f741198dae002400085b9058e04640488c1307d6282c017816482330b1c0c586390dae002416a800100be16e4165808d194a05941d08021005e03ac07a82790532137c227837b0cc2151c5288aa113e627640e5845d059200e455681190c06182436986bb0bfa18ac08382130872145c1bc8a968cc3329453189e7031a0d3a1bdc5b90002137c02f89f913ba29a452b8aa9031a0b2401c81cb08ba17ec55d86030c121b4c35d85fd0c56041c10984390a2e2a7c1bcc3c307550a6613c800900260c741a785bf05310d3e2dc808d000205940758ca500120b5402f8089080a151c52289e70592045430486bb0bf202c406c80d3143205a44dc431d8012004c2dc808d000205940758ca500be29a455e85fb010e35fc30486bb0bf20c7405842cb801200045058a130e6201b40478279136a16fc50842c7831618e436b80090002017c2dc866709be113c3c183d101220f9c1f583ed006200bc1a78359186e282450989ff19b600f41db84090746198c332866b0da61b5434a86610b9618b41bd83791962002416a84fb00be31bc50081cb196a342c00a822505960b1c2118cd68f071b5c2dc80010cce137c22784db0722062c31c85870b221e0c6528797890a11b23c8c54714c91e0e1c88ca10012017c50989ff141a1cc428d83551a960e8c4fe866b038e089434a862d04191d9e2dc808d000205940758ca50012004c4fc809314ae0b2467a831d81b2034c18e43a18b7616e41d047318012303a36cc009141d1b5e33386b3819a030400482d5000216e4126840f141e2aac0b28547005a090c53246678316001a322cd5514cd18961ff800905aa017c0fe8087016217dc36786070bf6151c528852f13e517ee02f89f90a5e295a0fec3ff019a030402f81fd148a279c04482c90162325c68345e3831a27e44f985d18a8e279a297c2c902290c765168169138d08ce534851b1489062e547827f1ab608cc1418009000216e42c3859101820ffc2088417082a004c0c58a0f0f462aac6528165011227d423880eb08ae240c18e85d08317002420b8013082a0ffc06380c1050609fc000805f0b72062c505808704de32940b280b113e203ac2fb86cf0c0e045429782c9149d174618d8cf487af09cc522423384662a3a1d0c08d02ca008407a83a1019d08ce14182331ab90a0e00480d901a6289c4e18169141d08ce0048417002610541ff80c7018208cc13780870002017c2dc80b10bee1b3c30382830a5e283c3d18ca502ca0f5c4fa452f8012000402f85b91416))) (q (q (ReplayFast.packedGroup 6 0x260008009011e09e4121818b132a0a0c004818b0126284c4ff8a0d140e026c2dd85930b1e161c2988a0b0a360b5417789df05920fe40c842d5831600044ca81311409062e5478009011e09e4121818b02b20a0e0738023003a09261e380808317024c00485930b1e161c298818b05de092452889f31562337c16482d4849316ec04d83f90b0e163c2988ab706f229bc0c8c5b9119a23441e988c0831705640988a8282af00044d785bf1359024e507800902ae10540498a8e82af023c13c8243004615342b540938012023c13c8243187e05640498aab0b2230fc2c384710b260bbc6ae80bb011e09e41218023003a27d455a849d0102055c0adc2c914a5055e2dc88c308ae114c2678aa5092a2322049c02d0046164c2c3859102620b9c0c581228027333404c40098b1e161c0048013141e06240c385f1151a292c52e8ab713da32ac2a38531151602bc28d81571245004e0498a07187e004a049cc3f0be1002663780090322283c5328283151e164c2c382ef012616e417f815b14a227cc5588063039603c416488a10b7e156455782130826137c316844f023b1a54305811c82b70bfc1c885930b0e0bbc2dc815b04920cac48982350a8e0b2452b432b8722056c2dc829909b6137c227845d0656295c4f2823b00c203c436a8605022d0cae17f85bb059208d44f58d3911c60d0c27b42498826092218ec2990ac2083c2df8343150d0a6624e8765059229520adc2ff0b721c4444c88a1093a08d42a380f1157a0cac26f844f023a181c367860f02b50a0e5328191141e161c00480010b220a0c4d18a8d156e151c057849d152629f40a3814108da2a42141c5870322163c2988a65141e164c00482ef05fe0a0c52889f31562337c164889e850729940c88a0f0b26161c00482ef05060c742dc85870b220a621bdc2c913e227e411a89ba863b0bfc2dc831d122622642a3834f14ad0c7617f8311063a0de6529834f859227d218ec0bb018e16ec45083d311260fe41fa804917f50c46000899b132629344d742338b1e161c530853104660b5617d889e8323283c13f800903220b5420a8c4885ab164c2c382ef187e0b2c54785910b0e30fc2388d5d05fe0b541888765063a29445508aaf0592115c44b4311841e070c188431d8b22161c2388765093a295455382c9112e11540a18ab885ab16442c384710b7613cc18882d515550c462dc88990cee295416489f685ab12743d142cb8b26161c17780010b72266c4c989a309b226f20c8c27f0b26161c17780010b7616e44ce8a5d14c629144f3806701ce0b240c88415019e022c390871d07f20f4c38b419193ce16e42c38591187e29842388a6708ae1274461400994ca00240c88a0e858f16ec663428385fe2adc2a385bf152906466648190849310641c88aab156a12743e24191800216e42c785871336268c4d489af05fe151c48984d9195614c44dd89a6801300240958158801300246ae418b8266119a0acc0011355024e049826f04da292a049c3d714b9002653280090125046624e8a84812702ec028c27f1ac100262dd841709e61054000834914d6000400481311359002600080090002161c2c882ff026a04c423384d90ced002609889a2800334940004005990234b419e82ea80032a3c00280090b72024400086d902ca00bc1f5840f000d00260048001082230140178c37141d001600482d500a200146a68731194a178c5558051000a353439885b9011a00040b280f501d600bc0168119059632944fd809300be02240ac81b70161056600482d51a9a08d4035805f0be617dc36986cf0bbe181c0ac854714c227446838039058a01dc08b83b3089e086406683a882b317dc36786070be61b4c2ef806b00be2774554803900ee045c1d9844f0a5a0eb2002c09300a2046400480010b7218e40ac8ca5000a06340c1801313e227842098cf6800b046402880930c7205641658ca5000a0f7467d400580a218e408c809302b2023465282cb0b7200040b2802d01d6062c2c9858705de064400281b7880a2ada002cd2b048a02242dc808d0002059407582cb194a017c05885f30bee1b4c36785e90bbe181c2fd8249000a35cc04a89b700ea095469140058112017c05885f70d9e18a42f986d30c7a17a4122800905aa089c14d8c530a9e08140db821107a600140e382c90132278c12a89b08493017c4f4852f148d06462dc808d0002059407a80eb005e0084652834f06f60c720acc0090002284c3988a03141a282c4ff8089080a05640c680131956277a0acc22701b6023c00482d500be02c42f985f70da61b3c2ef862902b2277c164855f0416153c0e28a1e82b3089c06d800902b203cc67089ca82b301b4047800900be310c03a89fd006a00f40e8803306ae2822049c0510232002416a81911a9a1cc465282cb0bc61cc44fd83911942024c55585b9011a00040b280eb194a27ec00482d500be022411a80b10bee1b3c30386b302b2137a0fec3390355024e39885b9011a00040b280eb194a0e44650800905aa017c0fe8089016217dc3678607046a09242a38093022d092602f865914cd08d62e889f883fb017c53189f3155e021c22b866c83f329cc52c854714f506461c880090db232940c880130d660e820c8c11900a218e436c85b9011a00040b280eb005a161c65282cb072216440c5829900a2) (ReplayFast.packedGroup 6 0x164c2c382ef041e0bf40c4808503320ce406e8d3f07aa07e412089e500c208ca120cd3f00c608ce2a8864283f3295c52180630446314a0ccc5930b0e0bbc5238c8f066e07fa0cac5930b0e0bbc1a582fd032a066450b8a19145a278416482d48333083c0c480850672037469f83d5046a018405885f90d76196c0cc8547148a0b240ff41998312295c53482c9145d06560fc8d531ad5055e004834b0002055c1f5899e82bf16e446d88e3093a151c55e411d8012038417e8189010a16e408e8a5114e62ac45128063067203740ca8205155e069c0cc84db02be186435d85f91a1e02c20ccc3ff033108165128189010a35fc63b419594e6289419c8ab10696298c17f88e30aa215ec472411d8012038408e8a7502ae069c0ca8a2683ff0bec447419585fa294c06e8339031202142dc8063032a101405885f30da6184c0cc815f09b50666031808f019a08fc122825518a6088c51f419580c6037419c8189010a16e412684db09be113c0af86170c321b3c35d86070bf202c4200855501e20f9a0afc4e1035d055e004834b01c2069c0ab8199032a057c52a41998696164c2c383dd1455065606f8049069606541a5815f067206640dcc067049106662c785870a622a9c28d82fb11c106562c98587157a127414f4191811e31fc11f415f8b26161c1ee411d80120d2c070828d023a057c0b08067034e022c06f80cf0826299417f81ff1545058600089af133a265c2a382ff0aad057e00480e106960b7c17e815f1a76295208ec2fd0b26161c0fc8a4714b2354c53d873b11c616fc18b823b1a7229e436a82ef0c4e32ac6858a7081c300040c880e102c213b44d440e1801204740478285047e090c0e88261032203840e2802305fa164c2c380cb032a15bc2b582ef0a2e08cc2978199032a00044cd84d9135a34144c98063040a083407882c903710586004811d011e0a1411f824303a209840c880e100460bf40c4808502c2033c20b841519720e841eb8285011e090c0e8823f048a00044cd84d9189a3414120871318a1064608e8285011e090c0e8823f048a002417e8189010a06445288a73147a28940318223067203740b08c528323002408e808f050a090c0e881c5004600740c880b7019615bc2b5823306f200044cd899719d234140318339196d08ce011801d00020de44cf4191811e0a1411f824303a209840e28023048a0bf40c48085000205841198417019e037c0c8899e84670bf40c4808514ea064406f80cf082a32e4529808503120bf411985f70d9e18a41a585930b0e0b2c177820f093a0a64520822304150b2e042818905fa08cc2fb86cf0c5217cc369863d0596145c2b4857106561274098837a865728ac52080dd04463242165c20d044604c451a41918002266c4cb8ce91a0a018c19c8c52823b062400485930b0e0cac06480cb0ade145c0c88a5114c60b2c0ca819905de27cc08e8aae859700044d480cb019215ac2b780b701860d2c512852f0141064619580cb019215ac2b780b7018606440ca8199078a117c29782ca88bf02dc06180010a5e26721e2c00908be0f1416541918656032c064856b0ade02dc06180090b26161c1a5853903460bbc0c88a6505fe14bc000899b133e265c4c983390592223a0c8c5930b0e0cac06180b7019603242b7856b0a72068c0c8453980120d2c16f81a70a5f01241bcc53901010cae004800106f226a419584ed82822a02195ca6305fe29cc2dd85b90696289419c832b094316e446d85bb155e134426588d91a862372050ca63014229ca242c141068d0e86000899f074229e222fca67093a0dec0008ce68833096c05543eb8b26161c53c83dd893a0dec1ee820e853f0a7c1bd83dd82620bba16fc0010b7226744cf899709b20bfc16f437982b20de41ee814114910f761bc8a4505fe002452385bb0b720d2c50b833911b612741958a5486f305641bc814115050f5e1d08ab4878b16e412e8a6505fe0f1453a8ab5049612743f143c5938a0e8624e814106f7164c2c382e7068e083a1bcc00902b20bf42dd85b902be0cae20b831189b6137c24284f682bf018c0c4808514ca0bfc11985f50daa18346648a2102bd08ce53a8a27156a03746ba41a78b7605da0c8c2ef046500265078009151d024e4d1814114f9002655580090b76069c0cc818b0012164c2c3832b05de0c440c88092869f151c6b5431d80c635b20c8c191016e030c11980490491069e2c9858706560bbc18880930722002406480bd034e0c74121828302ad0c7632282ff063a16e445088990a8e19a2195c0090346001c188ccef0011047616480f104e6018c2dc82ff0396226410984d1023a18b2119c5bb07f2299417f8379015f16e4450889907a6224a049c085001205f40658cb91aba328431c8093151a292c55b8a8b14720d5428d823313da03c4057854714ba117c6a58a37008200542e586d50bea19940588cb301aa1282057c0cb1aba00044d185bb015e12745498a7d03321952119c0cb1aba2adc2dd8113032a31a424e80af0a8e29740c5c09b02ed024e5558009019635742c3858f0a62164c04982ef0316026c55b823314a60b241bd82ff13cd08ce11982d585fe28ea0c8c001133a0bfc188418b8b0e163c2988ab714a616ec1fc834f14be0642049c009019635742c98587032a068c0ab813105ce0d24107849d1569)) (q (ReplayFast.packedGroup 6 0x1b3c3038117089e114c5488aae8143000c0508d4d036a0d2c00380af0276051c0588061031a02b40cf818302b627345148a2b01da114c0ab415b8b0e32942c8846b0b7613c40c6815b01ba0ce40b041838806360a0b0c061011231da0adca7714f2114c271893b06262412056c00700060d2c6a681b5015e02c40c68061011a16ec2dc816502f603ac06f815b015a05840abc157022d0586514844f08a62a44515415b80d60ffc0678289036d02b60018d4d036a02c40c68061011202b40018a7482af182435d85f9030502c604480031a9a06d41a58007194a27844f483390162056c2008a23032a27c2058cd4d00ca1cfc4f88195046902be0448ca50002267c6748993132e01840c68339015e26440768157033e26b420180b10be617dc36986cf0c26181c0d78115022e0b14264820e82af0004652899300c202242dc81ab0c2e186436786bb0c0e17e408b80b1089e0ffc20184df135902be000899d133e05ac4c7825d04960be43ef40a1951e2aac0038003194a164c2c382ef0696083c0aa829d07aa02bc09d8ca501420bf4044815b031a060c0ab81608307022405885cd14e905860c685f30bee1b4c36786130c0e04541648a47142e33cc0fe415b994a27844f48183015b037405640af841e055414e83d501120bf465280a10002267c6748993132e0634056c33918ed024e07681148007000c13d806b000e329404680010b72164c2c38093032603a40b2802d00361b9410d82e906860acc1bc89aa81272a3c5418007000601ac04986e5005a30dc0cf8587194a16440aa829d02b6051c23585bb09e602b451289f3155a2abc2718453118a0c6c48240ad9a9a02b4057415b8006353400089a9133a02b42a389ae81272aac044800304f605640738007033201ac17882b31aa2091409d8147058a353465285bb0b72161c2c884f7012623fc1bc8249043611b44fa81c509aa01840c6815b0d2a18ec05782370c8902be3c88ab6812702b4001c007000632942c9858705de0004049816902aa0a7465280af037a03840aa829d0b760fe455581218242083a070c0e113d504ae00089a0815f0d0c0a0820f000216ec4cd89a913260b241e983f9015d000e0018a8e813704ac107400994b6151c5434003800e32942c9858705de0564004863902aa0a742dd81611a56026c122817b0ca604ec0018a8082c3001c65285930b0e0bbc0ac800902c20d240c8858f0b26078403380e703320204652808d0b1e164412483cd079605341b380f5006506660258198832305640738155053a32942dd804d17fa0fd40c88a80833316ec346416182b204ec0738067194a055414e85bb02c2012404082f707960fd45558191841e08d41e98ab7015e151c1648a4482c316ec0bd415b8c1604540abc0ed13b504ae1e989eb01c202ba001c0890005002613f815901ce00241a48d6082430f4c05740e185922922057c0af1149002613f815901ce0bdc6b040038332083c05083d507a627ac0c680090006004c4e140a180c2018c4f24009816217dc367860702b60452003ca0f001229f40048157000d002605080070012164c2c381590242050409582e902c203845434161851201ac2c9858705d214a410f4121800e0564090848482bf0a2403582208243001c2c98587024202840ac812b02820ba4543815f01c30384540415f837a001a090c009015b09ec2948c7c8143002400380011a9a26740a08a5a800f2a3c003834b001235340358001015a26a45398a2514c6028419c82ff0092037c47184a1062a2ac42a8855911ca0de447040ad8012001c1a580ad1a9a0584662815f00d6064404083c7024106462dd85b9016e02ec18841219a9a0d2c532815f00d616ec2dc85870b2202040c884f709aa11b4098812101c22a1a0c8c5b9092a122426a415f94ca34ec17f8a7914560ce40af416180120a24003834b015a353403585bb191a030405d81a7009214a4040821b0796073c1fa8418815b3534000899f05be0c540b04007951e2aac0fc8007001205641028231015a039c6a688ff04f601ac2dd85b90b0e16440c88571156e151c11d86d50cae1ae40ff856501c2145c10d801d01020f3427b84d502420a0c236420580123534637800703f20564073818911fe01ac11882ff03220814119841304920f1c296801f075508ce65080b100ca1cec2a38aa8840b0bfc073827b00d617d42fc86d50d7618d432d81ff055a091411c8ca9038a072410d8379009a151c52141ff85fe039c0c4827b00d60ccc1538a2f06420b141bc801d0dc90646073827b1a9a01ac2dd85b90b0e164415982b10692064412f804901020bc40988147043e13dc26a83a508d907e6003800904f6105c6ad4199944e03544e14007951e2aac003800904f605640738d61032a0d242dd84f31a9a161c2c88ab514ca0bfc24e8677028e119a0cac4150669064603582f1067d00260048a0e82af00040a089a280130024547411d80ce01340404009950602f400440af862602ba070c2ff069d02f60a081588013038400482fd031202142c985870696047405e80c902ae29445398ab1144a018c19c80dd040a2abc0d182ef13e634fc164888f05fe15742a88a631a52190a0abc11d019202f4004834b01c2164c2c3815703460bbc0ca823f032209540cc8a171436278450a82c9044619040ff4199848a) (ReplayFast.packedGroup 6 0x24721d2c10f0749163625d84f6874b06d42e782f7060e0c1408185ad0b56166c0de8349069a0c3c13e828f0662032c0d284f10b1a0a9c2e983a5101615bc40643a58b560c14183830f074a16363ea87d10ade1f3a1d2c28f04fa0c3c2d685ab0b52166c15383a503c216342e8886e8b1b166c2e9856f0b19174e44085d18aa61b0c2e1458d90b6218c3b984cf0b19173e1828303020616b42d5880910560c6c08788290ade20bc2e6c497097e197a2e5c56f08ea133c2c9830f0cfa0d2434c81a909cd171e27c850a8b27107423a843c8b1b081c2a98b8a8adf10742b7457989f21a8428541b58b5a16ac2d485790369161614f86e28af30c141818103106621ac40882f7037a043c18d8349069a217c13e841d06620694278887d0adf11d4699843d0cfe1b7a278c497097e13c20dac5a910460c2447082f70ade16a42d589070206166c0de810f069223f4187841d087a19ec5f881b50b8915be2d484730ade208c48c830911c213ce0de84bf09ed12ce2d68823061a0c243f388e1079b06f417b8349069a09f41528331033a06840b9814d0292028c1e641b58b56241c2c584c709a2133c4888919096606d40b384f28adf11cc2d5890708ea23f4087858b0986112a2b2c5510b85158621484488abf105c2b6455d85ee16da2abc35f034d0e3e28482df0d690e161c2801f071d15561ac83868a9b12d4214844a8a7f19f435085090b0210ea29cc4c70b8107060e083488a5f19f4267852b8d32139228ec5030a0200ca276c2a70695136638783050e7112c6153857a8947107c25144af8112101416544ad8d9614821f1c1ab07c60252250c05703f5121601f806101aa025404984818ffa17a21cfc39f00ed11ae04a83e30359117e0738419809e2ff208ac18d059204521e6c3cd01010fae26185bc86c70d8c1b0859887d3104c00343e78786069a1f2c271197903ce079812287c7337430a43dd86820e2a171c2e305ba16621ecc28b180d0f5e16785ec86f72f4c1bd8bd887ab104c0c543c5806e01d21d8c03103f50ebe08b8c6b04250eb608b82358a5608d21d5c357070d0ea60188388874b0a2c2b643a386ae001a1d0c2c519e90e76162832686f70d5c0d34379807e02521b3c35707860e2a1a7c51307150d0e078817f0bda17bc64c823f022a06ac1628333064d0d061ae835b0b310bb614f84e485cb0b942c682ec8027020c009433f810e32a219bc0831a31024e0c08092866b0604625432b81062702190c26d19a90c5600084d880f3017c03c407580be01d203dc05f00f501de02f807680fb017c03e420b80c6082a04cc083013108de043823682bb02140ae409581060252188c06507390bfe03283a28427018c109420d80c60832108c0630421045e03081168237018408d411580c2045217ec08907b1025e041809685f71b4435642f98da21a1a177c6d10ca10b7e36886a284671b3c11942d58d9e188a167c6cf0c010b2e3698c5c84431b4c11042c78da619d214fc69d0d350a7634e869285331a74341428d8d3a19ca141c6c50d6d095636286ae849b1b1433842498d8a1a9211cc6db0471073636d81cc84871b6c35442418cba1a2a11fc6bb0c3108c636a8230847b1b54310423b8d9a161211cc6c90b09073630e81cc802b176400a42358ba60052119c5cf002908c62e580148443171c00a40a181b2017c050421f80c6147210ec06b0dc9086e2d58480811f023c11e421981220f8a055c08b0155083e0358218840b02441f241ff81220fa20fec06b043907e6035821a83c301ac10f41b7811e090a0dac5b9095d06be2dc84ac834f01b41d5412380d2048a040c067010106662dc84b0832b01b41d6419180da0eba0c5c06d075100161e880048313023c658418386be30220b2c04d17fd058600089ae82b700044d64157800226a20aac001134d051e00089a4824300044cf41198002266a070c001133102f60008992816300044c840af80022652050cd4500e9026e06d8ce0801318dc36786070312018c1648d02800f01b41d840058006164c2c38007194a0012003c003068216ec0c580070012026c0508003059e16e4467812b0092311c62087b9015e02c44ea89828163163c2c382490a610286507800304fa001c05040098006001c1678009015f000c13e8cef0661028619881a5059e0462003c0a1000e000c2c3859305d60d0416340a1800e04aa04dc0030682069a003c003068205642dd8654800702845408003014229f2001c007194a028404d819302aa164c2c382e9053a000c6a685b9011a0594010802d04320a240044003800e05542c98587194a0284174829d00060d1c04d81690b7603841fc81208137001c00180a1025605542c98587194a0ba414e8347015e29f404d80b11a9a06d2058c0070006028409580af0332019c0aa85930b0e3294174829d068e02342dd820f07aa026c6a680bd186e032405b819f0432073c12d80ab02f604f4058815b143902f60cc8067194a00b407a8219029a02e41e68080815f001c0cc8067014232942dd80bd016e02040a3816b015e05320a3c5bb07f102f6003819900ce0284652808d0b7616e40b280f502f6053406f8081015f0f241fa40ad8106035c12780410129028605e8a8f0006001c00080a1135229cc512813b01ba0ce40a38aad194a27cc4ec80ed00c2289468b81ab0c2e))))) (q (q (q (ReplayFast.packedGroup 6 0x2fca2e5c13f088d13ae2758067025616f2275c3b3004a005c2238443098a0e1a223c68d09d6131c2e5806d0d5a1ad434d81390d66178c5ed83b300da01a433383bb17a22cdc22384530e8d1ace263869b0b960ecc03386b30cce0ee422883b50e8e111c57146b3898e172c0358069004618c41db8bd517062ce4349845716d60894376469b827213d2346c4eb0d361ab435a868d0c621ae426385cb00ce1144277874f02721aca35cc06d00ce2b9a346c4c70b9601b403486bb0d3a1a3459b8b9b08a61ae235dc4c70b9601ac03483b917062ce45d184570d73089c37646b780da019c0aa85bc8d6b01b43258b1107722c52359c4e315991ab603686ad175e0ee45db469b8d3616f2318c06715d5178e26385cb00da01a40338acb15d2178c56284530e9d13ae1d986310cc613ac35c86b7076e0ee435a86b317a91ad635c86b70c62198c27583b90d6a2eda35bc6310cc613ac35c83b300da1a341dd8bd10d6e2eba35cc4eb0cc618c4036806715ce019c57586ad00ce0ecc1da8ae30d6f1acc35ac13909ed1ace0128017088e12f41c346af849e3142090c06702421a6e063806b00ce0094602800502ad13ae34d80010cc618c4275813f17711a6e34d86308d5b019c56c46a9844a2d7a352c13f0d0d1a8e1648bc08d3b01b40358b7e8c6301b4588864b0c621a741db8b0f0d46195c58146a380d62c1411286f08d3b192c1dc806701622c5c58a84eb89d616f2325c067158118c62708662845b192c318822c8d37019c09f8ad88d2b09cc3c446938a261282348c51b17051a360368bda8d1701b4343cbaf0d0b0edc5d6434f804a005c1a746578a26195a341c3f30b7917be0c385ee8cf712d42de43d7812e0f5c083467789f2142233ac41d185d19ce153834c8ce31bfc18287268cd70adc33a46678cce11d423d87408ccf1d0c23b874e884f11e423d86ed084e1baa32cc6590ce2199c339847908f619ac213874a8ccf14dc29a86668ce3145c103867308f211ec33584270e31196633886670a6e150c32c4667802e008c0fd80c5016a0acc3338225044e2d72338c5350a821962333c0b5018a0acc0338017004607ec567806704462b5a331c6670cc619c4334c0c7018601b403484dd0cd2136a33ac4f90b8e1694631442780da01a4213846c8ce71c7c10387548ce3031c06185ab09b9199e3318be500d22cec036866708aa2f72333c66705ee01a4331806d08d21cf418487048cdb15040fd46678cc6199c034806d08d201ac5de8bb316562de422a85b70b5216b4335c7510e36081c3764669885e11b2333c0c7018617ec26e46638b6a031c061848b09ba2ee22e2c5c505da1b8a330c2510559197e25c85bc8cbb1cd4182870a8cb70c1439146598e2a081c3a24657802e008c0fd452b8a7e14aa32acc670235194e25c817a8ca30d441da83108c8b071c13a820c8c8730340d3463d882a069a31dc52d0be518e62538c348c6b076c107462d816a02cc1ac8059006518ae13682128c53037c0404625927a0c0c485428385061a42311c5830585187e1b9858189f614222bfc3710a110a76265829d0b0215fc13bc2770a910a2e55b828b0ad10a76265829d0c3d14fe23d83730a7d188635f8576871f154427d838f0a91187e265849e8c3b153c27e85488c3302a412e42df85be1b0230bc4930b6d1856045808d037a05ca256c2070959184e24385fa8c1b2fc42e1423b8476182e14c843a8c1313141fc46078122022c1fc460389f6142a300c0bf01660aca2ffc019005207ea2fdc5ab0b6d17e62d5848b0b6d17de14081d703f117d613d85f283bf1ebc3d583710f4d07760ee81df0b3117ce0e781f88be3018c0e3822087cf0d5c1f345ef81e212ca2f5c08908060b2a2f1c4e315d907b611281c703d917662ce85c28ba703a40cb80ce8ba310540c845cf972609e45d145cb80d2172a1cfc35508020ee41cf83108b9701b4234459b9a2602522b7c3bb087215bc03b457d84fa0c9a2b7c5ff020d155e1628c5a89670184336445d80b6144c0fd4459819a02ec0fc801d010103ee0cd80fb02450f3622e841303210ad62068556855f060464d811a853b0a743718691050615442a4857d0b8102ae07180aa83870ad405c82ae836b1314054817a829b16b40da84b3060a0c1c0e18459029a0f343ea4459860a0c0c2c383a5105d070e2d681b509660c0c18285ab0b0e070c4158809099e0c6c69986e3053e16f426184591051070e17b83cd0add053617b8497038605341a4834d0342164e13e83308a33125c27944b389660bdc0da85ad0a3215be0de8349069a09f419880b7033a06840ba81730292131402480aa8a3312cc0da85ad079912ce2d685ab0b0e12cc184881b100e0c5c2e6881f099e34cc371829f0b7a130c22c8818896706d425985cd11b912ce2d588d90b5212cc2cd8587099e15bc2e086e3053e14642de456f8ab2238a28cc4c311ae116623a84e4874b12fc2de41b5874a172c08185ad0b56161c0da881b100e205418b810f0b7a206425f856f103d06d61d285cb036a040c2d685ab0b36161c184888f11b2043c15b88d70b7a107425c84bf11b62374264859308ea19ec5f886850472170428c84588b9706f417b83490b5a0d3413e8331034a13c40d080b7051e0c3c087810d074a06d408185ab0b3616c40a880810a86174448589010b96) (q (ReplayFast.packedGroup 6 0x1daa37fc6ff0ed91c460bd81790e1f06c461a470d827a05ca2d7c5af18610b9e2cb82e686330c4c18c45e381521822177c8d70636229a07cc2ef0dbd03de07b80f90b3106ee0dd85e285730ae415b889a8e1716d45d646ff860a1e2a379c80906362052378c207100d0cbe05c80b7065d1bbe1ab81948a9313ec2a444478a9e111a2e9c6a10ba51bb6184830d0eb51af61ba837312a9183630686bc8dd7124441e40a5814a0512351c1e90d451ba626186e88a5711ec295428d851a1a9a374c06b0b16043c249844a8a9713ec2a546e78ab2330a372c4fd0b4a153c36dc2070a41135e20784d685070a0c2a446d9806210ca346c373106d1a2e346868a8daf0d8c003450f8bb2143a36ac0bb09b91b4e1e8836907e914be23d852f18311b4661187e88d9f133c2e546cd86de3062365c01d00620e1a1c1c4c5014a0e0a02ec5a100b91b262b481488d8b133c26588648d771db418587568d73038c15846b79796138c5a746b5819a02ec15841bf87a606fa321c5510ae513fe28184ff0c851ace2a985728d5b07ac0f487608d4b2ddc1138ad88d4707ac3af461f83ca1eea305c3730c3e182c353469d83d607a43ad469b86ea0dcc4a9443b88f60dcc21d469580b60e2a307c60f059e04122e0c5590b3a1702346c309061a1faa345c82d06161f4a11cc2b70b4a08e2343c375182d1a0e1af840d0409199e065832e8cb300bc54d42d385a60c2418288d48caf0c14472464b805a00bc0db80cd153518f618188228c73207c181882e8c630c2418288da8c572074181882c8c530adc16145c38b420c5c2e145e38362033a2ecc2990d4d174e35f85728b9716742a985c08b07171c2ba82230a4115ae2a8855912d50cd62a8833489e30cdc23b886689bf007c0fd43d987b20542235c46b060a0c2446b446b90320c0c41444478736147a222c37318310d3e1a7896c818b031401943a18aa617620c9c193019d0e0e1c183fc855f0184157433f84f20aca19bc47b08ea20ea19ac55911150cae142856a85a7209c14ec303102d086606a846a835b03640d641ed81160cd20ecc0630b9506fe2a8829c837306fc2784187807607b20adc27d0ba5055e137833e82ab00dc19b412183b20b4a063c19f043102f601f8446815f1314518406b85ee185a012c0e70371008e069832a8043008c06281b70042030c61b8c6f00d2019c05e80af01e201b40aa80250b72031c54d815708020484035811904ce11140ad84df089e061c0018c7119d20e841984101833e04022b4c0490c51159e17b85f88a670c24182872489d7136429a870c899b122423444b384f60782255c02d003607ea169c2d303f911c60e781fc884f165c17543e3809a34721ecc0f302a50e7620b81a509b50dee0e5862a869f154c2a889688687039c159433d86ea0dcc3d24101820218e219ac06701be0f6218ec5270c79092e08084ab1869086620784a909b5023e2b380cd0ad101762a985c30dbe0bbc17d82cd0b06148200bc06900ba005c047847107722ce20a2c4c502f50456313820c816b126c26b40b183020374259409b807e03541f14017802e023e2da808e812700042de401780ba0ecc04d83b9076e00045ea85bd004a005c26280928137017403580670c62115456980b10136023c3a782f705ea16cc32c8426816302c4081806900ce06fc0a5409b80da01a423484c70cc5023e0338ad9011e034c033812b076601b4356868715ee16f4012801707e6178a047c06d00d6023c3438b771886195c5af408f8bc21a2c04780b100d22ca407683b318ca337401c8025002e04541f683f1012e2bda047c0b100ba01a459480ed00d62ddc2f08c650bbe00e41d98bb501120d542f88b5f016a0d3a02ec06d175e017435c80b100da08645cd83b3028a02c435c803900da019c0aa831d01da023c34e809b0bc231943418025002e045605a8386811f036c01c83b300da1a74113809b0bbe17843fe8cdd047a195c5b48afd038e009400b808f049e0fb40f785070711023e0368023013213ac122824b022a023c5ac431d80da01a459b411580da01a458d8b6301da04520a2c05d0d7201b40a283348433040c18e80c517f205141d980c700da009400b869d066a0da41c383890a9a144c299821916d2089437986e90dde0f4c1bd433597b60eec5e8431d898a1ada083c18d0d29017602e806d16a1017602e86b9016201b4035806916fe2cdc5cd809b044e099c3738334816b10d4083405d8d7202c4036806b00d22ebc5bf8b3701da0174199833d0d46315202ec06d00ba2d0c036806702aa030c01085bd097230d2049c4c3070d0176042806900da2cdc0358b7f00720314061805d016a177c19a87fd04e60e7404940b580d201b459b806b16fe036406280c3016a310c5b482ad04ae352c1228afd1722025418e834317810cd60c080ed01b201742ef85e50ffa0b2c11f8335035a138426686628bc7110c1c3439d873a2f022e5c087039608c2223c0d5012d0f5e01f80d507ad02c6058806715b2111c058813f0c9511c60348067158d111626380c7018601b40348067004a00842c885870b7202f46028c3708e2115c18a874c8163111405885cb00da2c42275c24f013102c6058868a888b0edc058844700da1a9458740b1888e0ecc00b802509d6019c1c384450162110c2de44eb89d6111c09f80670162) (ReplayFast.packedGroup 6 0x1d92195c4110655160e22886508a03066c62c406780ce1d7a278c3b309e113fe28084fe8953256c267895e833f12a40cf44bd897a13da295c0d70d5d109e2c584268a2314443ee83b9076a2b8a288cbdb17a20eec57344ed8b1216542c7864889cf0a1c0f042ed85da20d2146c28d17d50fee26785c4873b169c1cd84f9040e148a176c56710da167c2e6887f099e0e7444682ed108614ec295439d87f60e74258c1bd09d90e761ce865f10ed0e762b3886d0b0617341fd887f0936132434b84e7035212c4339839d0a6e1444179877f051222245c4820710251a5e2b3886d0b9a21fc187869717e234ca371c4cb0b891b3e2a9860c8b07173443f84790a86210a295c54111121dfc2c1888485db173443f82ed0dc61b3c444882d0a6a124c442852b10c10bb62e6887f08f20bb225bc4b70b79070617981c0905f16742c1c5530b06172a07fc761024503ce07f80f308950bee17d8572905b16a42ae47d789f21292288c5b50ce514261ba86870bb214221fdcd150fad07560ea851109410f8625b83e106fe0fea31fc223038e093c06b80410c7d148627e85590a4120a6142856c8c1b18342b9481b8aa60b7a40cc0871a211b063c38362822b072c08a42fb8d820bec2524815872211b2408c2f50bf11eb6261817a8f3307dc6b281fa87930f241c246bd8d7a25641b889708a530c143cc433d91e60c1442240a183020282144c5290511077e19e81df0f5920361b1818a901720fc3d4c83706ea20e20efc1df067a0dbc3d443dd80b20f7219ec33d03bd11be178846e8ee30eec0d68d010ee115be077856e8deb017c11382670de900260e5800902ad19261b181948c470c64454450b8d421924311850a8fff13042de44d780ae01340a7419f833e135a174c58b0b2e0ba216fc4f905bd1fae482830510cd1f9e1b480ae8fbf0c1c40f4197833a065a3d3c3f7182612dc1fe420f8172083a392c3570315091e13282468cc309e433045ef83b607e2123c247053517ae04084590f4d0ebe1ab87de871306142f54271880e17ba109c2710e4906de0ee81b6801f036c1c4400d8342048a005c18d00c20b240058cbd19ea342400782128017002c00683ae8fcb0f1c2968459034d09be043826f19790d96207836486030c1418047df87860c723eecbd5076e2baa185c7b9060e0c2c40a47cf8f9e22bc18d88de8f9f0c5c189889c8def1bdc18b8313113d1d0e3a187dd06361f7a3e4c46108c6076a3e2c8ad063623723ddc4f90a450a0e21282828f730c2418683050fbd1ede58983ef15e51ebe3d78b5504d22d5a3d7c26504de2d6a3d5c18108aa046a3d3c01f034d0b0e04382c28f4b016c1c647a386260c5c44d4717862e1c5a3cbc76d0d3a1e723c8c92f061221023c5c0e70f13013c040449f803a00c41c5428387a60a0c24f42c384de1752116c22d05851e1e018802f057d0e3e1fe83f906d20f441c7478586ea16023c1cd1300451a36346884e8d5b1de443d81e70fa90ec602d83b10715187e356861f0ffd1dc606c80768db7318c284461b838e0836133820c8483090430d44a58b4a1b6a1b2c365094a2a6a385c70b17a90ea600e83a88ecf2da42048b6e8ecb03645a5472d839e128233dc5b90cf50d66390835900051c1660b841d183d18fe3138d09047a18fc64946fb8aa6167460e42e78b160b9a37bc8e1063622c236fc285036d0e2601d86de805700ac1c446e19816128236fc22900e903fe07f81228d87006c361448f891e13da08ac26d02291b0e017838885031adc5e441d783ae0a04107440d81ce09ec159435f881a0d7c00343a18aa60e8414b86c284ff09fc10b8bf683b3102c272411583b2045211ac2d10c06018411a428985120782273c4c909cd180e16682d1031a045a2e9c5510ba6180a36bc37105bf15cc16f85088cc7159418786de8cbb09543704345837a0d12201c40308162f8a32dc1db03f90b6609080070dae00c416c81fc8ca3101c328415d81de05fc0ae41ad89c606140d6456f807215ba2a5c67d0cdd0f6632e83d90a961c12061c0c30b8f171c32d86fa8b8f0c2418186f68a970c1439643d9899e198a061c5ab0b6216b4061806705ee06f41ec40f98b8603e460d422f8d42317c2e3854b03c608bc12d46df851e0d1a2c1c4f90dba1b7c37086a105f6176c2c141ed834a07b21bcc0d506f1158625a85608ec316b417a87548bab01842ea472783021c9a3afc04d18511d6e2b482588eab125c2db475380b20e1a150c26104be0a840db42eb823e0baa062c313102d02fe05f80c4887f107c21f432d834a0cb20ffc1ff0005065e0cb81728ea3032c2e480028e9f0c0c18b88068e9b216c3f488708e97097c13082a3036d1d1e18187c88e8b1dcc3b7836f0ee11cc604887308e870c5c18987da8e833494001473f860a236239ec5bd1a9e05da39dc0cd01760ab239cc1a106611cd60ce8c34804300840bb817b011a1c8c07a8d2100b2000c398c35900651c6618687188e4f03b408b41ab81b206aa392c547046d1c8e018802d0b7230d463680cb0e4330140014169850e07e20a9c16902d6054a38fc413034d17be22b85ee8cbf16e432f471786262242320c7170c821e1238ec85b060a23ea38dc0b9016e0cb238cc3050fc91c5e18b831b0f151c5614481f88e2722cc2ac88b0866f0cdc42b847910711bfe37f83030612))) (q (q (ReplayFast.packedGroup 6 0x126c26a417b82f607d23e3c01f02b21e762b4808101763104001479790760c14473442d892610b231fc763129a1e7414987ec81cb039420c40c5818a209a0f9c1f303e200ca2f5c697173911a6420830511dd082e0e382230c7e099c105420d838e18fc111820c85bb0b743cb883103ca1fb2217c46d08d210bc2f547c584f20d0a362c05b00aa012a351c6a30d89042e085818a88c7118c2308c0a8ba3149c2e8446588ca03ea223c44718151b2624c86c88f0f2ea434bc697164e114459043c581921e1a061c3c5018515f62be827d0f0f02dc1594217819a085a00dc01b0f0d03a607482b28f7f16b42db47638ec60a4440047638ec60a543df479581521d1a3c0c4911855140e28181f10a2912de2dc84b6891f12ec247476985c605222c2c4cb0b09172e267858589ca16142e54747898a1cf22bdc1cf0af51a8e0f481e70f99143e0f4850e877f0e6c1df84448cd70a5c14887d8891b12343ca8768891b079c0f5878085d319ac35181e70fa50b962d682e905c90c962468c2a83670c940d9471586e6211a146c371051a00aa305c41d08ee182a052c1bd014908ee20e85a304750b7628382dc866b0cd4176457b8e2a17d42bd463d809e0e2a2b2c7470c7915262a885650a921b723dcc4c5028a1ee40bb46598cb230d238ccc7306911c5e06d8ad8814b043405244df8062137a053c0a707150a0e26882828b3f1c6438b43fb8b3e0fea3dcc0f50e691e8e18288f48f2b07a43ec434783c20a1c1a34215842a1d7236fc0cd18650bc617887948a63353436f85308f070c143f146438bb6190a3a6c85b109a20f41b7874c8e2f1f7c3ea46cf8f060442334c3130e2e0e6c37b42598ad2117c12c42158bee085435644ad99a608da055c05301550aee15d84ac8c3b0f4c2e3c61d0b8e1b92117c4fb045e19a2333c7a30f89188e2e08559045e1b721fec0cd0ccd0c6605c80bb0ad90c4e311831b06322362177c2ef06260c5c44a43598b3a1b3a001c5bb0b72000c1ac83fc8f3f2ca45d582c916ed18d613d86348f1b1edc5874787805e0e2a2b5c4c507090d3e2b5834e8eff2d8456d822516f1172602c838a87fb0ff42e4476b807200dc579471195aa2b942a38ae08deb104c392460d8aa21832342cbaf0d0a2b62369cbbb176a151c5c64593819a33b2287c3730a1e11122c0c34d0692164c13e876a8a931a8462f85810da61522376c163006515ce2a8855911a509ae181880683b315cc27484e50aee0764135818518f1129627e855909491a7628980ae8ab7215c41c839b10bd09862b4845f04c10cfe036833f0ab5198e103883285bb1a743cb81e70f95033e3a38832813b02740674189832a0d8422440218b76008207ec2dd01f9012e130818904bd012600d85bb0b72012402587108c7f099c31f427381b61bd2005c273001501a62d180688a570d0402c838c8107020c29545758aa21afc36e86630ae91aee37686ba8eb31d6446f830510611ae613e86b8834b06942c940ab84ae02aa31ec63d10651d1e182830911c10c1e3a38307060a1f1a3a3c7db061a201a185c7b906161d1c3e54777804216f23aec5f70eb905ee029805702f51dbe064876b816e0ac2294c5290f011d760fc827b04b51cfe39f882a8eb30c0c18488208eaf1e7c184877c85d30ba42f741b383660d2236ac6d5060a0c343ac46d58ed60c1c3ab466b8d461dda2f5c0b70176136a1c0c0b70da90df61848774802f13041c0844b08920df400b4381898210ac33580170702113212ec25b0bd60972175c01b0146163a15ec2bd05d51d2e19280ce895312a426584d112b91cc605484c502ed1c5e38b88a30e2e0c6c46a470f861a1fd22a6c66b089510b6261854d089610b438846d995ee2ed41f78bac8d8b1dbc0f5875c89e713cc3c646ad84b6097c07182b282171e1c4064017802e042a28ec0170a3906ee00b81ba8cdb005c398415b802e056a067c017019d00ce00b80328cd7005c5f746698d5612922e3cc5f0d5513360f4866a892b133424a44f3860a1dba266c307060a1f3224ac7e1061a205a223c02d0db10f7e182883e811b005c054806d05460aa426281b502f202342f183df0e9600b4387433f81d20cfa034c4fd088d005e0348016891306a427443d996e22bc41128b8880bb081c02e406980d2125427985c6818719b4599406d81520982034c0c300da01a41ec84890cd21332338c4571649005e00b86708c3f19b4598424989f209220c9c61f0d59023604681928ca7202c42e836f109d1406362850110e1035e57b80d717291436205840517c10f8e1f1865302ca15a42864771830206345a747659ac6160a161c0ed05851d7e1f682048d5f0c6c472469788aa114c5cf4271810a09c2336c66d08ae114c5e1466d978a11545e74653839e1946026866c8a1b353412e42c3831a0b0a1dfc4f90d020926124824d04aa14341df82250a45185e17a85ad0c2d17ae02981fa846f072c13682368b8b0f1c3f2852d006217ac05c81f88b2b13e40f4850c8a031344433420f841e02020b9c50102e5163e0b9817b09721cd2280c6530a010996043826519790f162288453165900ae27c857e80330064015436780b6144c1b3411181a60f1203cc3b300f1026606a809881fb03f4006410b8216044401945218b3a14822c4c03d0ee106ae0c081aa86170914185441181b6) (ReplayFast.packedGroup 6 0x197c18b81bf070611cc28b834f067a08bc4b1858512cd08be19e84fd05f613ca0dfc931125624b40df89288373145c002834f067a22fc28188b703720e9445d81bf0cbe22e20dcc28b03fd001632f822f1172001426384cb037222ea002c4950cbe08bc45c841f0ab2145c29e828309f2075c2ce82770c460f4c0028bf3116d08be20f85590a2e1254279853d0506075c32f8207045e0fbc08c838f054e24ac1d284cb1259107e28b849509e614f414181d70cbe22fc4b1820702320fac4ab841f099a0bb2281c33d092a023407a8282894b145c25243a18b5a204417a875509aa12a45b040c5904e03141d04317862e0174279443d867a10f440b44ad82e605221bdc4ad06f508e611c886a8a03198c40443ad811a0c2a001c71b0005021604283ac83b302140ec4273810a09ca11ac085046913ee04286108163021405844f1810a1752276c0850be10abe04282ae802b021400a4231810a08c2110c085044113ae0428d588597021416544d9810a32f2119c085046513065d6851316bd02fe05f81f883af11c40eb446d81121512218c5ab086211b225dc7a906e21c52251c385175910ee43c830512290dfe318862a85f3232c4c0837f0f6902be1868782811312641c14085810a14cc37e83030df1021628c865f04aa021438483050e6502161c184930932159c042830501110216042868f05f219fc38387010e061094264843b015e13aa044c0850d1e0be433f872b0e5e1ca420f84c9087602bc39b853509b10216042808909462fb43a444b78a360832191c3230e950d562d0860c85ff0d5420082fe89631e8c4254361860a0d82237c05b009a0f3a221c44d009e153221ec1e90ba50f5621e83d485b3078406682d883af075c259825a887b14ec1f443df860a1e3a1c1c2f707050d160f481e50fed090e378882284730c1448341e78472079c434423983d20d12089c2b70b4a3094121823905a2148c20d81131029046608c83bf80921e7200bc0170d850e765ed869117cd0e0e0a685b6868b07943fc431b85260a5c3f840278d522b6200bc02d004e005c00d41758a7e1882095c2f30255054e2628175028a15a40a986c9091603ea15dc36f0a5d05ee2dd872302f6095c39e819d0b7235240fd808d0ea109861e5826084b30f2c12c41ff8b721f1c0ff428387be23b212ac06b01230c141a2406b8c720244440877904aa20f4141887d0b3a159c433853d10f60e741c1806b109a161c3ff42b988860e12141c0910a6e220212ac0910a862202048c2ed0c8618e412a82f30aa230ac239809110f613ec3408283109a1b5c41e87810c261c7434388668507167c04880f510f5024629a859f04aa15c431c887d0a9e0bcc615854108e6023c2ce8a870aea19f404883eb0cbe1d3212ac25510f60a0c2cf82b901d2203c2b8853510fa07f43bc854f040e023c5c342b985061c7412a887b101e12dc4388779083e14d443e84fd0a9e169415d83448507167c12a887b0506023442642838cf621c41e9825510f6203c29a887d0b8e1de212ac80f077e219c12a85a70636213427d85510dae0a0c41e88710a760ae440d887c863713041a2831b0a910956433871d04aa182c426883d096e14ec3bc887d0a0220ba12ac71d09f618e43c285090d3e11cc121882d04aa1de21dfc5670c710e7638e837310ce13c41df438389f215fc34f8243088a0e7438e8617101d0ae61b483710dd6158212ac6e510f9092658585b5162901a612a824900d20bdc6014249922e09242d682b886c3207c2d68309057223721a2c255029a0ae2124c81f0f26092429b8918857301a42ae4255903e0c2446e42499136169410382b904aa193c12482cc84ab07a42bc4249861e199c258859e80d3159c48284730932124c475871d06c20d1448c86810b460e6c12a87930492245c29e891d00d2246a124c37304910d16239871d083a10f4081834486c3207c475871d0a061e4a1a2c79305ee159c25d8345120a126424988eb0e3a207c281891906c2226c273837e86c3159c48284bb093223ac3c982f709261c7440f850312320e6c2d1847306c2131c1c083cd0e0a0da41b783730d0a23dc48b838301010d861a28567120a12ec24c88eb0f260bdc249871d103e140c48c839b037a0d845d984d10cbe24321b0c191032a13b405d801f06c202040958768868b159c48284bb093223ac3c984930e3a207c281846f0689140e29a850f122d0d163c9889b05ee24641038b7709660d1225dc2f70f2630ac416889b123212961038b77068f12cc1a34445888a176401543ef8ab2129432e85c287c3146c5d743d789da14521c7c5c10cba1482170c2e10bdd03d626280f486ff081c5bb433f83e21f0a14ac29505261db2188c2970d75079e3ba81e70fa107c62a985510f8100461dc845500ee00442ef41b183a60afa0bcc3ef07ad058e25d8384802319e43fe83110022045a07ac0a9071d03a628185410d9502be23b8674811b02a404681b50e6203d45f9865f0e8e1cd40658002811b024405484c503620e0c05786090c0e0dfc28e8179011a07c40f9816307c2192c06686190a7a03a2046c08d067d147629e80af06fe13143038109012207cc19f43e18cb20f8437640918d3a024426280a9037a06d439880f5014a14743bb8514812302442f143e58a260e12061c0c30c3d021e04383e48f97)) (q (ReplayFast.packedGroup 6 0x13043778baf07360764437833d0cfa1fa404e433d8cde1afc19e82290aed076617b83990a6a146429e806b0ace2eb43778baf073601941c184730666305c17086810cfa0764445439b8ace1ba42ad4397872e1ba43b985670eea0e0c239853505161df21ccc2f7072a1ba41c28bad072a1ba425d8652872f0e543748744813f0ac404f8746872b02241ca804917e50e560de82f7069a02943268089098a2fcc0cec27d05ee0e0c3e38c3d0e7206740a4431580962fca0d2c0d300f106762de8593034a067414a8c0506290e4e0c880ae871f0654057419d833a059c38c437f8a6a127a1bec239118a25f402e87b2857716a41b182bb0a490dce1c18281062619a41698bb086e32f745f282f315d90dbe29481e912410dae0c181ae84cb32ec132429385c22eba0d7c283035d03260648c2c83b3176c34c81d8800b07ac002428b982e152c002c2e10009029e05385bd05260e2c14587c6814f0e140c18357014d0a2e1c583850b5a127c28285310516006c33687410b790d86268823886b32f241ce86f6869f118422d8152813b0a742de408b811602721a3c3471769088611085e8868f2ee424e8b3e853303cc0a541af853206ba120c2830532112a0d6c4e3035a09041a3407d876601f21a5c3b308f90d1e1d9847e800b0ef4002433d87820012192c39500090c6e1cb8004862f0e64002430f8726001217dc36b00090be61db800485e70ee4002407180e20012039c07300090bc61dd800485d30ed400242e187360012169c47900090b0e23d80048577126c21942a78936136a0ccc49b186900ae0cc802a853f129c015429d897200aa14cc4b500550a562dc802a8527007436242918b4a3082143c28709cd06e61ad81b8810b088c30d406180c20212146c517067d0a1e14382e085170fcc1d8825e818b1b040d3406780ce0312141c429005509de13b8803052e1fba13bc2910526253a001c0bb0005029e1fc80a707e909563ae8b768437197c01541af835e00aa0bdc36f0009012e0ac81bd02f6012c0448568809716ec025872302ed05ee2dd81bd02f606f41a58d1b069905ee12b817b02ed07ae23b80048383302c0fd41b9888217220d4c40505920b0a0bac2f503f9058e0f5829482ab0c6c40241538a220f3c00240f586fa1cfa070c4bd02c613da034c67b00570dfc28c838308e600ac37485670c9a1c744bb830f07f500ae07a80e10ace1ec432682f70ace01a40ba800506de10d428c83ed070611cc01586cd0d0219f4126869917d22eb41c28c150a6a00344bf86ef16521394095c457175d03d628c8069005605d400288c90ace0aec46140e181c203d4015856705ee129429a823881eb01a40ba800506de10d41f6838505ee2eb2070c06902ea00141b7843507da1b3434081bd05ee176c1a6828f094600ac29e8535068e2ddc1038577130901a603484b1005605d40de82f70c9a054c3dc858102d61cc2057c685000901a60ba853d070600ac0de82f70c9a19cc29b84e703ee0be4174806902a62fcc09e80e080d302bc425402b82ea0dfc02483a501ea0d8401580f50a0e01a40aa86c70d6604aa0aac29f06fe0e0c23984e906fe0bcc0d48349061e00ac07a850700d20d64095c30502a903d61bf802b0a7a01a41c1847305e621e41ac86b3061e1b1c0e08349053e1224035402b80d205d41bf8049000a2fcc095887310960dc401586a7053206e442c8c1901e906e60ba8005025621cc034837f00922fcc42582f3064a086c12a828d10c904ae0ba837f00922fcc182890f11ea04ac1f588f882570dfc0348175000a11142b3890280d301a429b828280d310ec0348535050501a613b837f037a05d41bf828b053a0124179838308e60d3414783eb074a01a418281b880930bcc1c1812b0092050c61e8348853b0bcc0d981bd0f290a2e0fb82e906fe0bcc5af417582ea150c1458487070625142a08941054e0a7429d89430fce206a14ec175090e0e0c1458543128a15044a08933090611ac1ba881b05390a9e0ba848707061a2a0bac5410b9a05d214ec53b128505d60ba828b0112150c49c893f0a761e6c4a284cf105e250a0bac28b01122502034c0050a0e23e40ba806885170c0c184881c850721d4182891084ef243c1828872845f11d41fd41bf86e600120aac90f0a7a245207ac56710c902f63938481017901de1d9807680f70ecc03d40678ab2019a062c9890aa2262a033c55313190016002851905a50016002861700cd001607a80c50506001418288f1087a13ca002c537000903d60aa829d000a03141418827070614dc239833d037203d41764155818a197c033828303ee1a8c1d04005818a019c00288410e1e00144208309125e0bc4153846c818b14d4002846880cf197c0df80c505a60bdc29a828309e61ba418681e90ace16a425484d5150a2d842ff84ab09be111c219806703f62b6c029815515f106fe06282d305ee14d414185670f2e1ba41c1847300d6133c0dc865f09aa2a145f941b9870a12ec38540c5800a22f406285a1070611cc00289650cbe19344b0830f0dc503163c88005818a001424a82f505a605860de8672818b001428b833d011e0d3c2798bbb05e6031418480050a2e023c1a7833d17760bcc0b083a51262140c32f81be82c30bd454340058a2e0014047834f03720efc0b041b997e60e940dc8005067a) (ReplayFast.packedGroup 6 0x33405d83ff0826105408e8bb915b20d9c5d6803d009209cc5ca8661042e309c369853d07ee1b644b7869b12e5012600b818f030a027201fc00f005e02ec08e8ad903c6005c249839105f202bc26083b0805f003c00b848b013e14d40c88085002e122c04d809f0a6a06445d7853d16ee018c099813d0ad2050c0178b2916162bdc06b8b4d172a03b401f818104ce0124050830f064a02c2024c01702662ca40a18b4d030204f4585856915ee00fc007804d0136122c29a8b77038a07d412284850432082410080490471028627d831b00c1027e04d8b7700c6003c00b848b09260ec426f81f7175a062c1228baf015e0d44099813d0ad2050c0268b2916162bdc5a681fb01da01141bc81c504410276594812f1699026e00780170926026c1f185350a5a0ec4057409b87c6122c2f980cd0af606442a280858a2602ba007c00f0a7a021404d8b95005e009c04e8b76805f00340e182450ad200bc57b409d801a003c29a853d01362e540e1827b0bee1ab204dc00d0136021400785350a7a2d7c1118229013e2ddc56c82770b8a0a4a04dc085001e14f45af80170916026c43781e50ff6027404fc085001e14d45af828f044608a45bb8ad90bee1d6a04ec00d001e026c00b848b0a7a2d7c042886f03ca1fec29a823909262e5410b8bf703222eec0468baf0a3603a412a409b801a005c042800f0a6a122c11c873f0a7a0a5c5ca821717ee2eec2a78824810b003400b848b01ea003c29a8017092e124c245847300921c743de82e105162ebc1b483d68093003429e85290eae005c23985ca801f003c36a800d16be003c0248ad9002e125c0c9848b004e079c1148b77172a09ec15683810139012600b84970916124c099813d0ad2050c5948b0b169a03b41918145079201240f38085033e060c0958bb8810b2eb457b8bb50db205e41a2868c801f2d7c00b824501422e540078af7010a2b64099813d02862ca45858b4d03020cec04d40858452027a007c245002e124c2b48ad9001e08a42ef80491906028c2a28517014a02145bb40a5802e122c249852d015e0fcc05340a395b2003c2f385d704521c5c2b88537048e0a6c5c682670bee2dda050c00d002e122c54180a115ee15a407180a3004e2ddc13d85bd056614dc05481f9057200c41c740a3802e124c0548048814309145af801709160104050853705520a8c0518133027a050c3c5808116522c2c5a68bad003a007c076837903f206542f48b77175e0d4427640a3802e122c2498ad9013e009c5bb81f90062127c1c740a1848a005c2498a83005e2b6404f802716ee151429680af0ad616f204fc017092601241f686ce805f003400b8133027a050c1a1840d16522c2c5a6827d0f3e121200bcc01176e005c0178ad905e22eb42fc86ee805f003400b85c516ee02845af809f058a17e40c8819501960ff401781230f3d028600b85f9032202ec08e409f8ad22bdc04f80e704162e5204fc0170102007c2fc8194802f2edc5d782f315b215a40068bb705e62b641748bad08be2e5406b809f0a7a17ec2db8017083203942d680b9016e02ec5a680e1065e078426e812317562ee4594879f04d2101c22982ae813f2eb457b8789001a2eb422f8b95063215145dd84c10a26093c25b8b770bee09643738155067d02762678bb8812f1f2c034408989061bd41b540718986120c3778188809711ac006c2f7037a0032024c38503be2eb2006c5cd069a027400680ab011205941c1833300962b645a68af7006e02840248b28809702241a6800d02ca2b64038807300be02740558af7169a0d2413e8567009602bc5d681830db22ed431d85d1012e0d4c5bb8bbb0bd209d420282c705960e2417e817d1772104c05a404b813a003404486e907c901260948172801b0294044809d0092012c1a486e90ace058405185bd043605bc0b881490342003404f811f0e31027e07e86e9070602bc15d809e801b30541c3835d06b60b8c00641618ace0294044809d0092012c37484ad021205842de816d032e1b2c1504197869a012410d80a50112012c1a4827d0dd20e0c057809f0b620aec2cb81b682c3097c02440a5869a0124152808906920e0c09e82eb010101261a4834d04fa012461c80890dd202740528385069a01241a486b903b2159c0578bad0306077c36c834516bd02960248349069a1ae4052834d00921dbc1a4827d0562022404e86e9182a1b2c01083490b1e18b41d2821b0ace0e040cc8346814b14d41a680490d6a02242b38392813f02bc0b082b5068d027618a834d00921dbc1a4827d013d0126044809d098a2fcc024864d037a02940ce834c82c30f34057409d813a06f43398567011214f40fb86e9070a2eb40ef81e716bd02760b081bd0c9a146429e81f7070616c422786e901120e1429b8197009206cc04e82ab05b62eb415e81de85b70b6c22c8649015d0af622787cb057a066419184d10efd0c8e2b4870c855706f41a682ab0c9a022429b838303220c8c057813d0c29065e0de834d0c9a09f4227853d0dd202241c2853707060cc42c98191015e15a409e819683b3022428c806b072a0e0c23983990a7a14d40ec833d072e05ec42a85cb10a10e5e0ec833d0732146429e806b0a6a1ba41c1847310be172c431433d872a159c374885702f621220ecc2f707320e5c29e8a830a6a159c1c18473175a)))) (q (q (ReplayFast.packedGroup 6 0x4c00b827f03d2019c58c404381b6099c4df818680830034581800b0a7615040098009002e00fc11181e9160a0bd427387cf161900fe00686fe8057003400585410a86070c58481f716061aec013c00d0c7e07a433582dc803f04c457f401393b60faa005c2490016004c58882f3158203942b487ad001209240098b1105e62b04005813115fe03945808181083203442b48af305ea117c584806506d2007c5828267004a2c0c0208223096e093c0e3820d062e136404182d505be07ba012c5130761007e20c80b9009e083c1bf81e0802700340058357003e1c7c58b800900262b0401383af163216fc58682f507f9007e006800b00262b0400485b50a6e14b4582801f0906130c12087250dea085c58b84ef1612089c26884cb0f65007e006852d160a14d429b85170016004c56083af16320d5c1c58695070a015458183ed15e6089410686451612189c0e18cdd048a008a009c357083202ec1f387250a6a120c31e400b801209242da8b0f05e20ba45608b110b8a15a4582800b1612004c29e8537056a01c41fb81df04462c0c02684df003d004e0048249161e0ba458885b313b6004c17a86c1003f092458782f11582020405d82e916221714582800b161215a457981a70a2e14d410687991605004e0058b0904922c3c1788ac10ad22bcc1748b110b8a2c1400f804d063a2c0c58c8223051a0832005c00d161e002412482f1158215a4579804305d22c442e28b0500c6039c0a0802502620144580801f15fe2c640c080d504ea004c29b82b304fa2c3400582170315002e28b844f074e1e9c102800b080a2c4a009c00d15e60ad40d3871f0f1a143439d82450025009e12482f105e62c3c1f38b10802f002417a800f0066005c0138b0d008e00ac3b982c3087215042a1877b0a52206c29d877c8057009c019804700560b0c025402b809200cc00b8b0d007e15040238473151e012c21c8bbf07960f0c015843117e61e92024c0270066005c5868047066e150c2a0853b009608bc21c88690472206c4374047801216d45e4403f801204b40198017004e138401f800f00122c345a78bcb034604c456f805f01b200e40248b4102fe03bc0238105054e1f2c2fe82cf07fe104c20b840f089e19e426c8bc1179a2f1c2b182fe8093002409a8bc901f61194063844f17820e7c5e3404781de183c0ae403f8012131c0078135050100ce0068c890011005e00680091912002409c813f05ea009c0078bc90d6e131c01987730586150c29d80170a5100ce00680090272009c09f82f5001e2f2435b813b02b200cc01582c308d500ce2d981d501ee06c42cc802f02a60d3c36083d4805f144c5fa852a80572b7c5b28229044a2e5c5bd853b0965009e2e6806a802f1bec3be4015801216d4575400f801a1d3c3794009801e14ec00b8009011e2eea004c017001e14ec00a8b5f0012009c0f48334804f009c0078541002e00ac00a8b5f110e0c141b7402b9776003c2a0853b0aa6220c182891e804f003c29d8017011d002600784990f7e003c309800d001e12645db800901f62ca40138baf08aa03d2013c00f0932002407d83c702a2059c0a740178a86003a00ac00f0a86005c2fc800f0a82137c2558009150600540cd80fb01fe16b424c802717720fa43e5846f053e0702013c00d001e12645db854109be009c2288baf07860f1c0038bad15b203341ff8217007a17cc5ca8b7709a609ca013c00d0472009c5ca8625001a1cfc14b83df0ee9009e006800f0a82137c13f85f5042e2eec5bb800707c100560078541002a11c45bb8b2909be12645db802b17720fa45d78455004d00ae5bb8b2908a6009e04782391776009c103828c804f15cc4634015801e2a0c2d6849909ae07040fd81cf084d0026006800f0a8615040048b5f002a070c16e8b950ec60c442464015801a0024007853b0a8600545c685f716ee009c0178033177620a4195855f0dbe0d1c5d5802b05ce1902019c00f0a8614a429d81f0805f003c29d8543050a0cfc5dd4027801a2d7c11180270f8a2e5200ac00d048a00245af800f0a862cfc0e48015005e2ddc0318223004e2e541e583c7068601245d68baf04fa011c1a88bab046618dc0ab402f8012003c29d854300650056122800f093200545bb802f0b6d00ce006821503ad00be006800f0a762a0c2c585ad050e19045d54015801e12642a1852900122d7c0e48bb7167e018c02b85df005e2b641e583c700922eb45d7804706a2045400a87650df500be01d807a8013003c2a08543167e17fc26f84ab03ee09140178033038a07440e78b8d16ee002456c803f0a52015c2ef807d0222036c57b82571729015e3198c8302ae08dc1aa821e8013003400785410bfe12ac26f802f0066073c5bb806303a22e340e981c503ee091424c8bb7167e0f2c1e38bad175e0d440248009046608c431b866502ae160c5d58bb906520cb43b085af0191002659f800f009209b41228499176e010c0228af71616095c0928137172a2ca45a680dd08aa002413880b117562ee420481ed1775012607880ef16520494585403f801a09140078543167e2b643528b95078a095c63a8af71756034c01b815712f601da017c00f09322edc59f807f00b6014c02b8ad9175a2bdc58580d30add005e29d800f801e00fc5d7400f801a005c245818301362ddc0078493005e) (q (ReplayFast.packedGroup 6 0x14c00f8bd5177e01dc1618084803f014c00d8bc905e22b7a00dc077037e01f2003c04b037e05ec02b400580120004009813b0b660564002849f00360afc1ee40058a6a004c02c83690002002409d8159024e001c2de8bf302da0a742aa804b087e1a04126800505862f7c5a2849d0da1001603583090fd60014036400797e601641d584310ea5000601f80010026007c04c84910986028c00380a509ed001e0538ac7014a001c56640a7824e0022003c49115d62b4c24184350012029c29d835f000e104c57681af06c2114c271820705ea2312003c4c30906001c1d1842b0891029e5758ae708aa14ec1a582390d12081c3fe87aa814b04e40044099803e004c000800901462b4c17a812702722b1c566805315be01dc16480a500a62b7c164854100fa06040ac80090b66150c29d809300822fdc03d824515de080c28d8ae707861b040038ae3089e0ddc1ba836d0236018430280f119ba2b2404c816b157d02960298adf15ae0ce4023802f860a00ba051c0110025007e00980090276004c000801f001214ec17a84b2801b003406740a1801a0d62001c00d0005027e00683ac813b0034357409b801a180204ac00d0ac9024e0068216811f00343204085801a199a041c00d06250206006875880ff0034185407d801a1f3a03dc00d0ded01e6006874280ef00341774071801a1c6a037c00d0e2501b6006894680cf00344524065801a1cfa02dc00d1269015e006893680a700341944051801a0c9a027c00d129101360068950809300343d04047801a2022021c00d1169010600681c2807b00343f6403b801a1fca01bc00d115900d6006894a805f0034447402b801a237a013c00d11c9008e00688e0803f15043968acf15ae150c013853b0bee096a008c13b0011000600880130012007c17a800d0a7615042a180090b660004093813900562dd458f8b49038603640c080350dc2008c01d80770bc2337406c8001005e091401e4035801a2dd40e1824501b200d412b8af5006e012201ac00d16ea070c06c8217078a017c011803b00ee177c2f08cff0c663374020857d006901061228253007b025457a403596f609145b981c904de055c59e810104962fdc2018b84805714ec2a080090b66000402f84b30e5a0a2432d84e703c22d745918411174e098c01d877100ee177c16584af08162e841b28ba480472d4c2598b5c803f00fc00f853b003a003428083030485007e006803f044a150c008801f0612195a00fc00d0a8215dc35f850b0eb1004606d8011044e007c01d81c700f217842f3823d0bae150c2a08529004600340b182270085008e00681ef048a18fa00fc00905ea007c008801301b6089c004801700fa179c2eb812704ce150401181f7048a26fa011c00d01b6089c58e810706522d9200fc10f0025004600884c30125007617a80088023004c00e801f00b200440118031001a0a3c2a0838d00da1aea011c031000200241148b530b6615040ed8bf507190046009801f00b2007406d828f00020024008822916a616cc29d83c302be0f6c2fb812103fa1d9c5b287af06820b1416b80bf163a03ac0c684f08023004c00f801d001216d429d83c302ea016406d800916a62e0c5bf803b00f2177c3fe812702722c7c5a484550302045c00880eb080219b45c0401f803a007c01180db002614ec0158b7d16a600f403c85e119ba00040568af5005f05c42de402b82ea0022011c0db000201bc004822916a62d9c2da85b30a7605a40fc8121007a054c0fe8b65019a0d8c16282d7000e2c74227818d0caa01da00fc01d000201bc009800905ea126409c81530a76007c1148b6b16a62d9c5a382d90b121f245b6401f801a01bc00984990a76054c0048139024e0bd406d800100fa179411f801f09ce0b64320844f0f922f245e581ad169d007e58f8b49067606aa00ec00100de004c004801d0a82128439684df093204e45be8b4902a62e0c29d8589009a2e1200ec013001200042d986930a821b840e9802e8027002c2a0853b0056091402080471612004c00e8ac101b607ec01a805315e6007c1138b050bee097200fc59b00f1007600980410ca2002a009c01f1626011c58480410016002412485b313b6302c0e781d1160a2c1c031801315820f1c1e5814106ca2c445878b01162e160c06e8185080e0992009c04103a22c1c0e78b05038a00c400e801f1626011c584802b048a002c2a08013044e005c0288b0f071a0fb41f88af30ed6008c68981a4803f011c5848041001614ec2a1801f1582013c0e78b05044e14a404781f116310146113826701b600f403c85df0c660c02027c00b0a82010400f8ac1008e2c2406d83d1005609140fd845d006a014c5878af30f6e008c2f68cff00ed013623183e8803f01040058541009a07ec00583c71622100400f8cd1008200ac122853b0a8607140e88b070426023c58c401f808e2c2402083e3160a099c00481411602037400583c7162201942758181003d011e0068041001614ec2fa8b050a86002413f8b19008e2b041e38343162209f417a851b0dee2c32023c0410056095c579800b0ed6034c03b800d0016150402084df0a8614ec13f8b190bea2c140158251160e072c12b8af3042e09142ef85e10c66337410980230ebe2c4a020cb030082011c01f40498b3601da023cb09001a002c2a1853b0a82) (ReplayFast.packedGroup 5 0x13e415b859d005a044c291869f0d621774166809d004a1654024402d840e0122013c04d004b120c2a181bf0095007e0df84f903d608ea00dc5530612020429e8019860a009a00ac0a50986112c2c885bc801316d40044007801204e4004853b0a6a00b400a83a9003216d400384c3004a153200ac0090b6a001c26181390899001e004802d0a76050429a85370b6a145c1c2801f02a614b40038b7d002a2e640208bf90136024c0ad8279048a098c341801b15ba2b54388837b059204b4561401b80c62f5c5df8b8f17a6072c2a3840506420dec039831f1031005600480070a76050429a802d070a2b8c0048267000e14ec29a802d070a145c06d822700ae00e403a85df025a320c59a8211020e155c5df40078012006c29b85350a7600b400381df0b6a05041c281530a5a007c02b8ba3002a2e0c5f38bf90136024c0ad80730b9e2f24341812d17be06a402c401b8036015a016c009028205645f9400783be001c14b86bd12ea05ec4bc40298bd61e1c34b86708017042c005402580aa10b200fc527001216d40a9401b8872012a005c00306e21344041400395be2f041798bc8800300c405d8001000614f429b81a7003e3104036863d0059000e00f80b701720144036800101be00a405d81c50062000c09d8131004a14d431e802d0316113c00d8bbf00162d3c5978afb008a1dc407680bd05f60182016c02d003701dc00d8bd505861734042402d97922f041748bbe804b000400181310b6601b401480bb0062069c2e680b903c202ec2b680b700a210bc26e8025050201dc16180a08007000406f8003005202ec05b8031005a17e42db818b024616a42e684dd00e101b6036808b821e0902038c0b900e20b941b9802480db00042618029016e00b40cc80df02ed0006000801f8b5a022a000c0b7005200b404c801f0246052c0818000803f01b405d8031003e069c0a98483013e1b2a04cc0290b1a02ec018801f034e00a425e86cb02a501b605b8099005a048c014806d0295026605d8031003e069c241849f02a5022e17a85b6803f007c17a85350a6e300a00fc031017602640c584830052022c23084f50a6a127c00f4099811614d401480b702a6127c0dc848309860a62045c0310b5202ec620872103ba302c03f80bb016e02e4045825e80db040c02b4029817602e401481ba80af1734000402580a60214061837c8027144c37040018012004c09f8000800b00945b58229044a2e8c5c1821d06fe12ca000c00900260bd408780010012004c09d800502a6015c29a85b302b2042408684ff018a1b0428a80c103e601fa02ccac705e22ce202bc0050012004c000813b003f))) (q (q (ReplayFast.packedGroup 4 0x126401f84f9099a081c20e80130b2a1a7c18480650b56044a009c4cd083a1084211820703d2169415b84f906ee10dc314822d0a16191c02f862f0c9e1aac11582910c060b4411a87d70f76036c64c818d039a1024043400f8016004c0df800f0036169415b84f90d561b7428f85c30722019436d814d0012106c29c84668027002c15b801e801f1a8433b400b8002005a001c2c31705000600e8015005a000424184e1012d000603480010a76150401680530906000c041807d00f61094007808f099a009a001c49105010006249802f005a138400080530906000c3e582808007014c12080890022000a000c08b005a120c041802f098613843e584c90026002c3c480b30002110a005c02d0906020c16984c909c21f2c0178013157205342618053029603cc065800a802700b4241808305a62ae40a680a7002211045788013011e0f645b8865b0c6a08a42968028805f130c01684e100a6120c22482830f960a0404182d309922f92016c02d002b124c00a402d891e01ac2478090804f00941358046804b0c24017401b8ab2006c00e8517104a01ba00dc01b0ab20bb200dc30900360094266803e804b009402584830986019421282950b7900960a68009003613e42ac8553083a0194012851b02261a7c0138676804b1074032814d0012) (ReplayFast.packedGroup 3 0x1429d830500450016000804b0b9a020400581bf070a1c2c161809080070054001800f00160c1401540038002004c00a804b007e145c29e85410012001400e81d70086081c08c83a5000600d2002c01d002602342a080050b7a00cc0ff4005800200fc2a080150026023400b8067009605ec004800b097e00dc161805717aa144c002826105822b4200bc001001202342a0804b0a2e0b1410381d702320e942de829d17060b0c02d861d009d0056184800a80271b54009801d060d004e005830d0016003c00982c500f1004e00d82b7040e03e402e830d007a14f401d400f8002012c005800f003a0092007c00b001e)) (q (ReplayFast.packedGroup 1 0x32000c0010102012c0018005037e14ec00640058016000c18280050a76008a002c571000a1514003807f17e602a40da80210022051a002c0030016) (ReplayFast.packedGroup 0 0x10a6a000c04a400180160c240058001000a14dc00c40058006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25020 : (runProg 6 (evenMask 217) (s25020,get4 s25020 0) p25020).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h63 h64 h76 h78 h84 h90 h93 h104 h116 h117 h118 h124 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u14 := (R u78 Z652 78)
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s25020 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5300,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z919,Z6248,Z919,Z919⟩,(R u7 Z1990 7),Z3415⟩,⟨⟨(R Z190 u84 84),(R Z5400 u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1167 71),(R Z6548 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u124 Z2271 124),Z3712⟩,⟨⟨(R u65 Z431 65),(R Z5548 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1473 u61 61),(R (R Z7077 u40 40) u104 104),(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R u121 Z2541 121),(R Z4267 u90 90)⟩,⟨⟨(R u7 Z710 7),Z5823,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1756,(R (R Z7618 u40 40) u104 104),Z1756,Z1756⟩,(R u57 Z2945 57),(R (R Z5085 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z5334 u90 90) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,Z6320,Z969,Z969⟩,(R u57 Z2091 57),Z3489⟩,⟨⟨Z289,(R (R Z5427 u93 93) u117 117),Z289,Z289⟩,⟨Z1210,Z6632,Z1210,Z1210⟩,(R (R Z2318 u46 46) u61 61),Z3776⟩,⟨⟨(R u76 Z529 76),(R Z5574 u93 93),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1574,Z7241,Z1574,Z1574⟩,(R Z2635 u52 52),(R Z4356 u117 117)⟩,⟨⟨(R u71 Z748 71),(R Z5992 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1789,(R (R Z7718 u40 40) u104 104),Z1789,Z1789⟩,(R u63 (R u57 Z3031 57) 63),(R (R Z5123 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5358 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z6392,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,Z2171,Z3548⟩,⟨⟨(R u71 Z326 71),Z5459,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u30 Z1305 30),(R (R Z6743 u40 40) u104 104),(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R u126 Z2391 126),Z3828⟩,⟨⟨(R u76 Z589 76),Z5626,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1640,(R (R Z7365 u40 40) u104 104),Z1640,Z1640⟩,(R u124 (R u116 Z2706 116) 124),Z4478⟩,⟨⟨(R u78 Z800 78),Z6080,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R (R Z1844 u40 40) u52 52),(R (R Z7777 u40 40) u104 104),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z5183 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5378 u90 90) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z6468,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,Z2226,Z3632⟩,⟨⟨(R u71 Z362 71),(R Z5516 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1385,Z6857,Z1385,Z1385⟩,Z2454,Z3884⟩,⟨⟨Z625,Z5682,Z625,Z625⟩,⟨(R u65 Z1700 65),(R Z7528 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u63 Z2842 63),(R Z5066 u84 84)⟩,⟨⟨Z859,Z6176,Z859,Z859⟩,⟨Z1902,(R (R Z7834 u40 40) u104 104),Z1902,Z1902⟩,Z3352,(R Z5223 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5314 u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z932,Z6264,Z932,Z932⟩,(R u7 Z1996 7),Z3427⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5408 u90 90) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1174 71),Z6572,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u76 Z2277 76),Z3725⟩,⟨⟨(R u78 (R u76 Z467 76) 78),(R (R Z5555 u93 93) u117 117),(R u78 (R u76 Z467 76) 78),(R u78 (R u76 Z467 76) 78)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z7123 u40 40) u104 104),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4283 u90 90)⟩,⟨⟨(R u7 Z719 7),(R Z5853 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1761,Z7627,Z1761,Z1761⟩,(R u121 Z2955 121),(R Z5094 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5342 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z982,Z6336,Z982,Z982⟩,(R u121 Z2115 121),Z3501⟩,⟨⟨(R u78 Z293 78),Z5434,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1224,Z6652,Z1224,Z1224⟩,Z2336,Z3784⟩,⟨⟨(R u76 Z576 76),Z5587,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R (R Z7252 u28 28) u40 40) u104 104),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R u116 Z2646 116),(R Z4375 u93 93)⟩,⟨⟨Z758,Z6008,Z758,Z758⟩,⟨Z1813,Z7727,Z1813,Z1813⟩,(R u124 (R u121 Z3046 121) 124),(R Z5132 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5364 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u30 Z1078 30),(R Z6412 u28 28),(R u30 Z1078 30),(R u30 Z1078 30)⟩,(R Z2183 u122 122),Z3564⟩,⟨⟨(R u71 Z330 71),Z5481,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1358,(R (R Z6774 u40 40) u104 104),Z1358,Z1358⟩,Z2402,Z3833⟩,⟨⟨(R u76 Z593 76),(R Z5634 u117 117),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z7418 u40 40) u104 104),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R (R Z2740 u54 54) u61 61),Z4555⟩,⟨⟨(R u1 Z817 1),Z6104,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1859,(R (R Z7787 u40 40) u104 104),Z1859,Z1859⟩,Z3318,(R (R Z5194 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5384 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1137 7),Z6492,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2237,Z3647⟩,⟨⟨(R u71 Z368 71),(R Z5524 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1390,Z6865,Z1390,Z1390⟩,(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z4146 u84 84)⟩,⟨⟨(R u78 Z680 78),(R Z5698 u117 117),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1712,(R (R Z7547 u40 40) u104 104),Z1712,Z1712⟩,(R (R Z2873 u117 117) u127 127),(R Z5070 u84 84)⟩,⟨⟨Z879,Z6192,Z879,Z879⟩,(R Z1922 u117 117),Z3372,(R (R Z5231 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5322 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z942,Z6284,Z942,Z942⟩,(R u71 Z2019 71),Z3446⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5419 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1193,Z6588,Z1193,Z1193⟩,(R u124 Z2282 124),Z3738⟩,⟨⟨(R u76 Z481 76),(R Z5561 u93 93),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1554,(R (R Z7153 u40 40) u104 104),Z1554,Z1554⟩,(R u116 Z2590 116),(R Z4313 u93 93)⟩,⟨⟨(R u7 Z725 7),Z5960,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,(R (R Z7668 u40 40) u104 104),Z1765,Z1765⟩,(R u121 Z2959 121),(R (R Z5107 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5346 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1027,Z6356,Z1027,Z1027⟩,(R u121 Z2123 121),Z3512⟩,⟨⟨(R u7 Z317 7),Z5438,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1231 u84 84),Z6672,(R Z1231 u84 84),(R Z1231 u84 84)⟩,Z2347,Z3792⟩,⟨⟨(R u76 Z580 76),(R Z5594 u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1605 u93 93) u127 127),Z7261,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,Z2665,(R Z4390 u93 93)⟩,⟨⟨(R u78 (R u76 Z785 76) 78),Z6036,(R u78 (R u76 Z785 76) 78),(R u78 (R u76 Z785 76) 78)⟩,⟨Z1817,(R Z7750 u28 28),Z1817,Z1817⟩,(R u124 (R u116 Z3105 116) 124),(R Z5157 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5368 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1103,Z6428,Z1103,Z1103⟩,Z2194,Z3575⟩,⟨⟨Z334,(R Z5499 u117 117),Z334,Z334⟩,⟨(R Z1365 u28 28),Z6802,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u63 Z2413 63),Z3861⟩,⟨⟨(R u76 Z597 76),(R Z5647 u117 117),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u1 Z1663 1),(R (R Z7469 u40 40) u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u63 Z2827 63),Z4602⟩,⟨⟨(R u65 Z843 65),Z6124,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,(R (R Z7798 u40 40) u104 104),Z1871,Z1871⟩,Z3322,(R Z5199 u90 90)⟩⟩,⟨⟨⟨Z157,(R Z5390 u90 90),Z157,Z157⟩,⟨(R u7 Z1145 7),Z6508,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2241,Z3656⟩,⟨⟨(R u1 Z398 1),(R (R Z5528 u93 93) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u76 Z1426 76),Z6878,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R Z2503 u128 128),(R Z4162 u84 84)⟩,⟨⟨(R u78 Z696 78),Z5714,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1724,Z7561,Z1724,Z1724⟩,Z2878,(R (R Z5077 u84 84) u90 90)⟩,⟨⟨Z897,Z6208,Z897,Z897⟩,Z1957,Z3378,(R Z5243 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5330 u90 90) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z964 u84 84),Z6304,(R Z964 u84 84),(R Z964 u84 84)⟩,(R Z2024 u104 104),Z3472⟩,⟨⟨Z270,(R Z5423 u93 93),Z270,Z270⟩,⟨Z1203,(R (R Z6612 u40 40) u104 104),Z1203,Z1203⟩,(R u124 (R u76 Z2288 76) 124),Z3759⟩,⟨⟨(R Z517 u12 12),(R Z5567 u93 93),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1564,(R (R Z7166 u40 40) u104 104),Z1564,Z1564⟩,Z2625,Z4330⟩,⟨⟨(R u71 Z740 71),Z5976,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1771,(R (R Z7707 u40 40) u104 104),Z1771,Z1771⟩,(R (R u121 Z2964 121) u122 122),(R (R Z5112 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5353 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1047,Z6372,Z1047,Z1047⟩,Z2151,Z3522⟩,⟨⟨(R u71 Z321 71),Z5446,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1242 57),Z6692,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u126 (R u78 Z2384 78) 126),Z3820⟩,⟨⟨(R u76 Z584 76),Z5617,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1614,(R (R Z7283 u40 40) u104 104),Z1614,Z1614⟩,(R u116 Z2698 116),(R Z4403 u93 93)⟩,⟨⟨Z794,Z6056,Z794,Z794⟩,⟨Z1827,(R (R (R Z7760 u28 28) u40 40) u104 104),Z1827,Z1827⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z5168 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5374 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1123 u94 94),Z6452,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2210,Z3609⟩,⟨⟨(R u7 Z339 7),(R Z5512 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1376,(R (R (R Z6843 u28 28) u40 40) u104 104),Z1376,Z1376⟩,(R Z2450 u127 127),Z3880⟩,⟨⟨Z618,Z5669,Z618,Z618⟩,⟨(R u65 Z1692 65),Z7505,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u63 Z2836 63),(R (R Z5059 u84 84) u93 93)⟩,⟨⟨(R u65 Z851 65),Z6148,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,(R (R Z7818 u40 40) u104 104),Z1893,Z1893⟩,Z3327,(R Z5205 u90 90)⟩⟩,⟨⟨⟨Z164,(R Z5394 u90 90),Z164,Z164⟩,⟨(R u71 Z1158 71),Z6524,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2247,Z3666⟩,⟨⟨(R u65 Z422 65),(R Z5543 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u30 Z1449 30),(R Z6998 u28 28),(R u30 Z1449 30),(R u30 Z1449 30)⟩,(R u57 Z2509 57),(R (R Z4259 u90 90) u93 93)⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5776,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1734,(R Z7594 u28 28),Z1734,Z1734⟩,(R u116 Z2911 116),(R (R Z5081 u84 84) u90 90)⟩,⟨⟨(R Z913 u84 84),Z6232,(R Z913 u84 84),(R Z913 u84 84)⟩,(R (R Z1974 u104 104) u118 118),Z3386,Z5279⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5304,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z921,Z6252,Z921,Z921⟩,(R u7 Z1992 7),Z3422⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5403 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z6552 u28 28) u40 40) u104 104),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u76 Z2272 76),Z3713⟩,⟨⟨Z440,(R Z5551 u93 93),Z440,Z440⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z7090 u40 40) u104 104),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,(R u121 Z2542 121),(R Z4275 u90 90)⟩,⟨⟨(R u7 Z713 7),(R Z5828 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1757,(R (R Z7623 u40 40) u104 104),Z1757,Z1757⟩,(R u57 Z2946 57),(R (R Z5088 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5335 u90 90) u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z971,Z6324,Z971,Z971⟩,(R u57 Z2093 57),Z3491⟩,⟨⟨(R u78 Z290 78),Z5431,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1212,(R (R Z6636 u40 40) u104 104),Z1212,Z1212⟩,(R (R Z2320 u46 46) u61 61),Z3778⟩,⟨⟨Z545,(R (R Z5577 u93 93) u117 117),Z545,Z545⟩,⟨Z1584,(R (R Z7243 u40 40) u104 104),Z1584,Z1584⟩,(R Z2637 u52 52),(R Z4370 u93 93)⟩,⟨⟨(R u71 Z749 71),Z5996,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1791,(R (R Z7723 u40 40) u104 104),Z1791,Z1791⟩,(R u57 Z3032 57),(R Z5124 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5359 u90 90) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1075 u93 93) u117 117),Z6400,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,Z2173,Z3550⟩,⟨⟨(R u71 Z327 71),Z5473,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6756,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u126 (R u78 Z2393 78) 126),Z3829⟩,⟨⟨(R u76 Z590 76),Z5627,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1649,(R (R Z7378 u40 40) u104 104),Z1649,Z1649⟩,(R u124 (R u116 Z2709 116) 124),Z4486⟩,⟨⟨(R u76 Z803 76),(R (R Z6084 u40 40) u104 104),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u116 Z1847 116),Z7778,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z5184 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5379 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,Z6472,Z1129,Z1129⟩,Z2232,Z3642⟩,⟨⟨(R u71 Z363 71),(R (R Z5517 u93 93) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1386,(R (R Z6858 u40 40) u104 104),Z1386,Z1386⟩,Z2461,Z3885⟩,⟨⟨(R u78 Z632 78),(R Z5683 u117 117),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u65 Z1701 65),Z7532,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u63 Z2843 63),(R Z5067 u84 84)⟩,⟨⟨Z864,Z6180,Z864,Z864⟩,⟨Z1919,(R (R Z7836 u40 40) u104 104),Z1919,Z1919⟩,Z3353,(R Z5227 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5317 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z938,Z6268,Z938,Z938⟩,(R u7 Z1997 7),Z3428⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5409 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1175 71),Z6576,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u124 (R u76 Z2278 76) 124),Z3732⟩,⟨⟨(R u76 Z470 76),(R Z5556 u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R (R Z7132 u28 28) u40 40) u104 104),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4286 u90 90)⟩,⟨⟨(R u7 Z720 7),Z5854,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1762,Z7631,Z1762,Z1762⟩,(R u121 Z2956 121),(R (R Z5102 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5343 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z6340,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,(R u121 Z2117 121),Z3503⟩,⟨⟨Z296,Z5435,Z296,Z296⟩,⟨Z1228,(R (R Z6656 u40 40) u104 104),Z1228,Z1228⟩,Z2339,Z3786⟩,⟨⟨(R u76 Z577 76),Z5590,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z7254 u28 28),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R u116 Z2647 116),(R Z4383 u93 93)⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R (R Z6012 u40 40) u104 104),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨Z1814,(R (R (R Z7736 u28 28) u40 40) u104 104),Z1814,Z1814⟩,(R u124 (R u121 Z3047 121) 124),(R Z5138 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5365 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1079,Z6416,Z1079,Z1079⟩,(R Z2185 u122 122),Z3568⟩,⟨⟨(R u71 Z331 71),Z5482,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1359,Z6786,Z1359,Z1359⟩,(R u63 Z2404 63),Z3835⟩,⟨⟨(R u76 Z594 76),Z5635,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z7439 u40 40) u104 104),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R (R Z2741 u54 54) u61 61),Z4570⟩,⟨⟨(R u1 Z823 1),Z6108,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 Z1860 116),(R (R Z7788 u40 40) u104 104),(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z3319,(R Z5195 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5385 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1139 7),(R Z6496 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2238,Z3649⟩,⟨⟨Z387,(R Z5525 u93 93),Z387,Z387⟩,⟨Z1391,(R (R Z6874 u40 40) u104 104),Z1391,Z1391⟩,Z2481,(R Z4150 u84 84)⟩,⟨⟨(R u78 Z683 78),Z5699,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1713,(R (R Z7557 u40 40) u104 104),Z1713,Z1713⟩,(R (R Z2875 u117 117) u127 127),(R (R (R Z5074 u84 84) u90 90) u93 93)⟩,⟨⟨Z882,(R Z6196 u28 28),Z882,Z882⟩,(R Z1923 u117 117),Z3373,Z5239⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5323 u90 90) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z943,Z6292,Z943,Z943⟩,(R u71 Z2021 71),Z3469⟩,⟨⟨Z247,(R Z5420 u93 93),Z247,Z247⟩,⟨Z1195,Z6592,Z1195,Z1195⟩,(R u124 (R u76 Z2284 76) 124),Z3739⟩,⟨⟨Z493,(R (R Z5562 u93 93) u117 117),Z493,Z493⟩,⟨(R u63 Z1557 63),(R (R Z7158 u40 40) u104 104),(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u116 Z2602 116),Z4319⟩,⟨⟨(R u71 Z733 71),Z5964,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1766,(R (R Z7678 u40 40) u104 104),Z1766,Z1766⟩,(R u121 Z2960 121),(R (R Z5108 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5347 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1032,Z6360,Z1032,Z1032⟩,Z2131,Z3517⟩,⟨⟨(R u71 Z318 71),(R Z5439 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1233 u84 84),(R (R Z6676 u40 40) u104 104),(R Z1233 u84 84),(R Z1233 u84 84)⟩,(R u126 Z2377 126),Z3803⟩,⟨⟨(R u76 Z581 76),Z5600,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1606,Z7262,Z1606,Z1606⟩,(R u116 Z2693 116),(R Z4391 u93 93)⟩,⟨⟨(R u78 Z787 78),Z6044,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1818,(R Z7751 u28 28),Z1818,Z1818⟩,(R u124 (R u116 Z3106 116) 124),(R Z5158 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5369 u90 90) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1105,(R (R Z6432 u40 40) u104 104),Z1105,Z1105⟩,Z2196,Z3579⟩,⟨⟨(R u7 Z335 7),Z5500,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1369,(R (R Z6813 u40 40) u104 104),Z1369,Z1369⟩,(R u63 Z2420 63),Z3866⟩,⟨⟨(R u76 Z598 76),(R Z5659 u117 117),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u1 Z1666 1),(R (R Z7496 u40 40) u104 104),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u63 Z2830 63),Z4603⟩,⟨⟨(R u65 Z845 65),Z6128,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,(R (R Z7803 u40 40) u104 104),Z1879,Z1879⟩,Z3323,(R Z5200 u90 90)⟩⟩,⟨⟨⟨Z160,(R Z5391 u90 90),Z160,Z160⟩,⟨(R u7 Z1146 7),Z6512,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2242,Z3658⟩,⟨⟨(R u65 Z415 65),(R Z5529 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u124 Z1427 124),(R (R Z6896 u40 40) u104 104),(R u124 Z1427 124),(R u124 Z1427 124)⟩,(R (R Z2504 u104 104) u128 128),(R (R Z4174 u84 84) u117 117)⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5739 u117 117),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1726,(R (R Z7573 u40 40) u104 104),Z1726,Z1726⟩,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R Z5078 u84 84) u90 90)⟩,⟨⟨Z909,Z6212,Z909,Z909⟩,Z1968,Z3382,Z5244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5331 u90 90) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),Z6308,(R Z966 u84 84),(R Z966 u84 84)⟩,Z2083,Z3475⟩,⟨⟨(R Z271 u14 14),(R Z5424 u93 93),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1205,Z6616,Z1205,Z1205⟩,Z2295,Z3762⟩,⟨⟨(R Z518 u12 12),(R (R Z5568 u93 93) u117 117),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u63 Z1566 63),Z7208,(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2632,Z4334⟩,⟨⟨(R u71 Z742 71),Z5980,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1773,(R (R Z7713 u40 40) u104 104),Z1773,Z1773⟩,Z3018,(R Z5119 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5354 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1049,Z6376,Z1049,Z1049⟩,(R (R Z2157 u46 46) u58 58),Z3524⟩,⟨⟨(R u71 Z322 71),Z5447,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1248 57),Z6700,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u126 Z2386 126),Z3823⟩,⟨⟨(R u76 Z586 76),Z5618,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u30 Z1620 30),(R (R Z7284 u40 40) u104 104),(R u30 Z1620 30),(R u30 Z1620 30)⟩,(R u124 (R u116 Z2700 116) 124),(R (R Z4405 u93 93) u117 117)⟩,⟨⟨(R u78 (R u76 Z795 76) 78),Z6060,(R u78 (R u76 Z795 76) 78),(R u78 (R u76 Z795 76) 78)⟩,⟨Z1833,(R (R (R Z7762 u28 28) u40 40) u104 104),Z1833,Z1833⟩,(R u126 Z3198 126),(R Z5172 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5375 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z6456 u28 28),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,Z2216,Z3610⟩,⟨⟨(R u7 Z340 7),(R Z5513 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1378,(R Z6845 u28 28),Z1378,Z1378⟩,(R Z2451 u127 127),Z3881⟩,⟨⟨(R Z620 u14 14),Z5672,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u65 Z1694 65),Z7513,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2837,(R Z5060 u84 84)⟩,⟨⟨(R u65 Z853 65),(R (R Z6152 u40 40) u104 104),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1895,(R (R Z7823 u40 40) u104 104),Z1895,Z1895⟩,Z3335,(R Z5208 u93 93)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5397 u90 90),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u71 Z1161 71),Z6532,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2253,Z3707⟩,⟨⟨(R u65 Z424 65),(R Z5544 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u30 Z1450 30),(R (R Z7004 u40 40) u104 104),(R u30 Z1450 30),(R u30 Z1450 30)⟩,(R u57 Z2512 57),(R Z4262 u90 90)⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z5792 u117 117),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1735,(R (R Z7600 u40 40) u104 104),Z1735,Z1735⟩,(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R Z5082 u84 84) u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6236,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R Z1975 u118 118),Z3388,Z5282⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5307 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z922,(R Z6256 u28 28),Z922,Z922⟩,(R u7 Z1993 7),Z3424⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5404 u90 90) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1171 71),(R Z6560 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u76 Z2275 76),Z3716⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R Z5552 u93 93),(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z7102 u40 40) u104 104),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,(R u121 Z2547 121),(R Z4278 u90 90)⟩,⟨⟨(R u7 Z714 7),Z5829,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1759,(R (R Z7624 u40 40) u104 104),Z1759,Z1759⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5089 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z973,Z6328,Z973,Z973⟩,(R u57 Z2095 57),Z3498⟩,⟨⟨(R u78 Z291 78),Z5432,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1222,Z6640,Z1222,Z1222⟩,Z2332,Z3780⟩,⟨⟨(R u76 Z574 76),(R Z5578 u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1585,Z7244,Z1585,Z1585⟩,(R u116 Z2642 116),(R Z4371 u93 93)⟩,⟨⟨(R u71 Z751 71),Z6000,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1799,(R (R Z7724 u40 40) u104 104),Z1799,Z1799⟩,(R u57 Z3033 57),(R Z5127 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5360 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1076,Z6404,Z1076,Z1076⟩,Z2177,Z3551⟩,⟨⟨(R u71 Z328 71),Z5474,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1341,Z6757,Z1341,Z1341⟩,(R u126 (R u78 Z2394 78) 126),Z3830⟩,⟨⟨(R u76 Z591 76),Z5629,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1653 u94 94),(R (R Z7388 u40 40) u104 104),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R u116 (R Z2715 u84 84) 116),Z4494⟩,⟨⟨Z811,Z6092,Z811,Z811⟩,⟨(R u116 Z1852 116),Z7779,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5187 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5382 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z6476 u40 40) u104 104),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2233,Z3644⟩,⟨⟨(R u71 Z365 71),(R Z5518 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1388,Z6862,Z1388,Z1388⟩,(R (R (R Z2475 u40 40) u46 46) u64 64),Z3886⟩,⟨⟨(R Z651 u93 93),Z5688,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1703 65),(R (R Z7534 u40 40) u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2848,(R Z5068 u84 84)⟩,⟨⟨Z875,Z6184,Z875,Z875⟩,⟨(R Z1920 u117 117),(R (R Z7843 u40 40) u104 104),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3355,(R Z5228 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5318 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z940,Z6272,Z940,Z940⟩,(R u71 Z2016 71),Z3443⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5412 u90 90) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1177,Z6580,Z1177,Z1177⟩,(R u124 Z2280 124),Z3735⟩,⟨⟨(R u78 (R u76 Z477 76) 78),(R Z5559 u93 93),(R u78 (R u76 Z477 76) 78),(R u78 (R u76 Z477 76) 78)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z7140 u40 40) u104 104),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,(R (R Z2584 u52 52) u58 58),(R Z4291 u90 90)⟩,⟨⟨(R u7 Z722 7),(R Z5857 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1763,(R (R (R Z7647 u28 28) u40 40) u104 104),Z1763,Z1763⟩,(R u121 Z2957 121),(R (R Z5103 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5344 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z994 u28 28) u52 52),Z6348,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,(R u121 Z2119 121),Z3505⟩,⟨⟨(R u7 Z306 7),Z5436,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1229 u84 84),Z6660,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2342,Z3787⟩,⟨⟨(R u76 Z578 76),Z5591,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1603 u93 93) u127 127),Z7258,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R u116 Z2649 116),(R Z4386 u93 93)⟩,⟨⟨(R (R Z780 u12 12) u14 14),Z6020,(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨Z1815,(R (R (R Z7743 u28 28) u40 40) u104 104),Z1815,Z1815⟩,(R u124 (R u121 Z3048 121) 124),(R Z5142 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5366 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1082,Z6420,Z1082,Z1082⟩,(R Z2188 u122 122),Z3572⟩,⟨⟨(R u71 Z332 71),Z5483,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1363 u28 28),(R (R Z6788 u40 40) u104 104),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2406,Z3840⟩,⟨⟨(R u76 Z595 76),Z5640,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R (R Z7448 u28 28) u40 40) u104 104),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,Z2825,Z4590⟩,⟨⟨Z833,Z6112,Z833,Z833⟩,⟨(R u116 Z1864 116),(R (R Z7790 u40 40) u104 104),(R u116 Z1864 116),(R u116 Z1864 116)⟩,Z3320,(R Z5196 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5386 u90 90) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1141 7),Z6500,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2239,Z3651⟩,⟨⟨(R u1 Z389 1),(R Z5526 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1392,(R (R Z6875 u40 40) u104 104),Z1392,Z1392⟩,Z2487,(R Z4154 u84 84)⟩,⟨⟨(R u78 Z685 78),(R Z5702 u117 117),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1720,(R (R Z7558 u40 40) u104 104),Z1720,Z1720⟩,(R Z2876 u127 127),(R (R Z5075 u84 84) u90 90)⟩,⟨⟨Z885,Z6200,Z885,Z885⟩,Z1924,Z3375,Z5241⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5327 u90 90) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z954,Z6296,Z954,Z954⟩,(R u71 Z2022 71),Z3470⟩,⟨⟨(R Z268 u14 14),(R Z5421 u93 93),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1197,Z6600,Z1197,Z1197⟩,(R u76 Z2286 76),Z3756⟩,⟨⟨(R Z514 u12 12),(R Z5563 u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1558,(R (R Z7163 u40 40) u104 104),Z1558,Z1558⟩,(R (R Z2611 u118 118) u122 122),Z4322⟩,⟨⟨(R u71 Z736 71),Z5968,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1767,(R (R (R Z7692 u28 28) u40 40) u104 104),Z1767,Z1767⟩,(R u121 Z2962 121),(R (R Z5110 u84 84) u93 93)⟩⟩,⟨⟨⟨Z35,(R (R Z5348 u90 90) u117 117),Z35,Z35⟩,⟨Z1044,(R Z6364 u28 28),Z1044,Z1044⟩,Z2136,Z3519⟩,⟨⟨(R u71 Z319 71),Z5440,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1234 u84 84),(R (R Z6680 u40 40) u104 104),(R Z1234 u84 84),(R Z1234 u84 84)⟩,(R u126 Z2380 126),Z3805⟩,⟨⟨(R u76 Z582 76),Z5601,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u30 Z1608 30),(R (R Z7267 u40 40) u104 104),(R u30 Z1608 30),(R u30 Z1608 30)⟩,(R u124 (R u116 Z2694 116) 124),(R Z4394 u93 93)⟩,⟨⟨(R u78 Z788 78),Z6048,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1820,(R (R (R Z7754 u28 28) u40 40) u104 104),Z1820,Z1820⟩,(R u124 (R u116 Z3117 116) 124),(R Z5166 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5370 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,Z6440,Z1108,Z1108⟩,Z2198,Z3591⟩,⟨⟨(R u7 Z336 7),(R Z5509 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1372,Z6821,Z1372,Z1372⟩,(R Z2448 u127 127),Z3868⟩,⟨⟨Z599,Z5660,Z599,Z599⟩,⟨(R u1 Z1672 1),Z7501,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2831,Z4654⟩,⟨⟨(R u65 Z847 65),Z6136,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1885,(R (R Z7808 u40 40) u104 104),Z1885,Z1885⟩,Z3324,(R Z5201 u90 90)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5392 u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1148 7),(R (R Z6516 u40 40) u104 104),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2243,Z3661⟩,⟨⟨(R u65 Z418 65),(R Z5534 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u124 (R u76 Z1430 76) 124),(R (R Z6966 u40 40) u104 104),(R u124 (R u76 Z1430 76) 124),(R u124 (R u76 Z1430 76) 124)⟩,(R (R Z2505 u104 104) u128 128),Z4221⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z5740,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1729,(R (R Z7583 u40 40) u104 104),Z1729,Z1729⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z5079 u84 84) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z6216 u40 40) u104 104),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R (R Z1971 u104 104) u118 118),Z3384,Z5253⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5332 u90 90) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z967 u84 84),(R Z6312 u28 28),(R Z967 u84 84),(R Z967 u84 84)⟩,(R u57 Z2086 57),Z3477⟩,⟨⟨(R u78 Z287 78),(R Z5425 u93 93),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1206,Z6620,Z1206,Z1206⟩,Z2310,Z3763⟩,⟨⟨Z519,(R Z5569 u93 93),Z519,Z519⟩,⟨(R u63 Z1568 63),(R (R Z7210 u40 40) u104 104),(R u63 Z1568 63),(R u63 Z1568 63)⟩,Z2633,Z4340⟩,⟨⟨(R u71 Z745 71),Z5984,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1787,Z7714,Z1787,Z1787⟩,(R u63 (R u57 Z3029 57) 63),(R Z5121 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5356 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1070 u93 93),Z6380,(R Z1070 u93 93),(R Z1070 u93 93)⟩,(R (R Z2159 u46 46) u58 58),Z3545⟩,⟨⟨(R u71 Z324 71),Z5449,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1277 121),Z6708,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u126 Z2388 126),Z3826⟩,⟨⟨(R u76 Z587 76),Z5622,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1637,(R (R Z7327 u40 40) u104 104),Z1637,Z1637⟩,(R u124 (R u116 Z2703 116) 124),Z4434⟩,⟨⟨(R u78 (R u76 Z796 76) 78),Z6068,(R u78 (R u76 Z796 76) 78),(R u78 (R u76 Z796 76) 78)⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z7763 u28 28),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R Z5173 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z5376 u90 90),Z88,Z88⟩,⟨(R (R Z1126 u94 94) u118 118),Z6460,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2220,Z3613⟩,⟨⟨(R u7 Z342 7),(R Z5514 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1379,Z6848,Z1379,Z1379⟩,(R Z2452 u127 127),Z3882⟩,⟨⟨(R Z621 u14 14),Z5673,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u65 Z1695 65),(R (R Z7517 u40 40) u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u63 Z2839 63),(R Z5061 u84 84)⟩,⟨⟨(R u65 Z854 65),Z6168,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1897,(R (R Z7824 u40 40) u104 104),Z1897,Z1897⟩,Z3339,Z5209⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5398 u90 90),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u71 Z1163 71),(R Z6536 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2266 u12 12) u60 60),Z3708⟩,⟨⟨(R u65 Z427 65),(R Z5546 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u30 Z1455 30),(R (R Z7017 u40 40) u104 104),(R u30 Z1455 30),(R u30 Z1455 30)⟩,(R u57 Z2518 57),(R Z4263 u90 90)⟩,⟨⟨Z705,Z5799,Z705,Z705⟩,⟨Z1743,(R (R Z7607 u40 40) u104 104),Z1743,Z1743⟩,(R u57 Z2939 57),(R (R Z5083 u84 84) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6240,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R (R Z1976 u104 104) u118 118),Z3412,(R Z5288 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5313 u90 90) u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z926,Z6260,Z926,Z926⟩,(R u7 Z1995 7),Z3425⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5405 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1172 71),(R Z6568 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u124 Z2276 124),Z3719⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R Z5554 u93 93),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z7113 u40 40) u104 104),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,Z2560,(R Z4279 u90 90)⟩,⟨⟨(R u7 Z716 7),(R Z5832 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1760,(R (R Z7626 u40 40) u104 104),Z1760,Z1760⟩,(R u121 Z2954 121),(R Z5093 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5340 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z976,(R (R Z6332 u40 40) u104 104),Z976,Z976⟩,(R u121 Z2112 121),Z3500⟩,⟨⟨Z292,Z5433,Z292,Z292⟩,⟨Z1223,Z6644,Z1223,Z1223⟩,Z2334,Z3782⟩,⟨⟨(R u76 Z575 76),(R (R Z5581 u93 93) u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1600 u93 93),Z7245,(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u116 Z2645 116),(R Z4374 u93 93)⟩,⟨⟨Z754,Z6004,Z754,Z754⟩,⟨Z1808,(R (R Z7726 u40 40) u104 104),Z1808,Z1808⟩,(R u57 Z3034 57),(R Z5128 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5363 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1077,Z6408,Z1077,Z1077⟩,Z2180,Z3563⟩,⟨⟨(R u71 Z329 71),(R Z5477 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1352,(R (R Z6759 u40 40) u104 104),Z1352,Z1352⟩,Z2401,Z3831⟩,⟨⟨(R u76 Z592 76),Z5633,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z7406 u40 40) u104 104),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2735,Z4554⟩,⟨⟨(R u1 Z814 1),Z6100,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 Z1854 116),(R (R Z7782 u40 40) u104 104),(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z3317,(R Z5193 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5383 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1135 7),Z6484,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2236,Z3645⟩,⟨⟨(R u71 Z366 71),(R Z5523 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1389,(R (R Z6864 u40 40) u104 104),Z1389,Z1389⟩,(R (R Z2477 u46 46) u64 64),(R Z3903 u84 84)⟩,⟨⟨(R u78 Z679 78),(R Z5689 u117 117),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1706,(R (R Z7541 u40 40) u104 104),Z1706,Z1706⟩,(R (R Z2872 u117 117) u127 127),(R (R Z5069 u84 84) u117 117)⟩,⟨⟨Z877,Z6188,Z877,Z877⟩,⟨(R Z1921 u117 117),(R (R Z7845 u40 40) u104 104),(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3357,(R Z5230 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5320 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z941,(R (R Z6276 u40 40) u104 104),Z941,Z941⟩,(R u71 Z2018 71),Z3445⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5418 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,(R (R Z6584 u40 40) u104 104),Z1182,Z1182⟩,(R u76 Z2281 76),Z3737⟩,⟨⟨(R u78 (R u76 Z479 76) 78),(R Z5560 u93 93),(R u78 (R u76 Z479 76) 78),(R u78 (R u76 Z479 76) 78)⟩,⟨Z1553,(R (R Z7147 u40 40) u104 104),Z1553,Z1553⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4295 u90 90)⟩,⟨⟨(R u7 Z723 7),Z5956,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1764,(R (R Z7662 u40 40) u104 104),Z1764,Z1764⟩,(R u121 Z2958 121),(R (R Z5106 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5345 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,Z6352,Z1023,Z1023⟩,(R u121 Z2121 121),Z3509⟩,⟨⟨(R u7 Z315 7),Z5437,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1230 u84 84),Z6664,(R Z1230 u84 84),(R Z1230 u84 84)⟩,Z2344,Z3789⟩,⟨⟨(R u76 Z579 76),Z5593,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1604 u127 127),(R (R Z7260 u40 40) u104 104),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2658,(R Z4387 u93 93)⟩,⟨⟨(R Z783 u12 12),Z6028,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1816,(R (R (R Z7749 u28 28) u40 40) u104 104),Z1816,Z1816⟩,(R u121 Z3060 121),(R Z5151 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5367 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1088,Z6424,Z1088,Z1088⟩,Z2189,Z3574⟩,⟨⟨(R u71 Z333 71),(R Z5484 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1364 u28 28),(R (R Z6801 u40 40) u104 104),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u63 Z2407 63),Z3854⟩,⟨⟨(R u76 Z596 76),Z5644,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1659,(R (R Z7456 u40 40) u104 104),Z1659,Z1659⟩,Z2826,Z4594⟩,⟨⟨(R u65 Z840 65),Z6120,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1866 u104 104),Z7791,(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z3321,(R Z5198 u90 90)⟩⟩,⟨⟨⟨Z141,(R Z5387 u90 90),Z141,Z141⟩,⟨(R u7 Z1143 7),Z6504,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2240,Z3653⟩,⟨⟨(R u1 Z392 1),(R Z5527 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1393,(R (R Z6877 u40 40) u104 104),Z1393,Z1393⟩,(R (R Z2501 u104 104) u128 128),(R Z4158 u84 84)⟩,⟨⟨(R u78 Z687 78),(R Z5713 u117 117),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1723,(R (R Z7560 u40 40) u104 104),Z1723,Z1723⟩,(R (R Z2877 u117 117) u127 127),(R (R Z5076 u84 84) u90 90)⟩,⟨⟨Z887,Z6204,Z887,Z887⟩,Z1931,Z3376,Z5242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5328 u90 90) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z958,Z6300,Z958,Z958⟩,(R u71 Z2023 71),Z3471⟩,⟨⟨(R Z269 u14 14),(R Z5422 u93 93),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1200,Z6608,Z1200,Z1200⟩,(R u124 (R u76 Z2287 76) 124),Z3758⟩,⟨⟨(R Z515 u12 12),(R Z5566 u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u63 Z1560 63),(R (R Z7164 u40 40) u104 104),(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z2613,Z4328⟩,⟨⟨(R u71 Z739 71),Z5972,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1770,(R (R Z7700 u40 40) u104 104),Z1770,Z1770⟩,(R u121 Z2963 121),(R (R (R Z5111 u84 84) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5352 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1046,Z6368,Z1046,Z1046⟩,Z2145,Z3521⟩,⟨⟨(R u71 Z320 71),Z5443,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1239 57),(R (R Z6688 u40 40) u104 104),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u126 Z2382 126),Z3806⟩,⟨⟨(R u76 Z583 76),Z5602,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u30 Z1609 30),(R (R Z7273 u40 40) u104 104),(R u30 Z1609 30),(R u30 Z1609 30)⟩,(R u124 (R u116 Z2697 116) 124),(R Z4399 u93 93)⟩,⟨⟨(R u76 Z791 76),Z6052,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1822,(R (R (R Z7759 u28 28) u40 40) u104 104),Z1822,Z1822⟩,(R (R u124 (R Z3120 u122 122) 124) u128 128),(R Z5167 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5373 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,Z6448,Z1114,Z1114⟩,Z2207,Z3608⟩,⟨⟨(R u7 Z337 7),(R Z5511 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1375,(R (R Z6834 u40 40) u104 104),Z1375,Z1375⟩,Z2449,Z3875⟩,⟨⟨Z615,(R Z5668 u117 117),Z615,Z615⟩,⟨(R u65 Z1689 65),Z7503,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u63 Z2833 63),(R (R Z5057 u84 84) u90 90)⟩,⟨⟨(R u65 Z849 65),Z6144,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1888,(R (R Z7811 u40 40) u104 104),Z1888,Z1888⟩,Z3326,(R (R Z5204 u90 90) u117 117)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5393 u90 90) u117 117),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1149 7),Z6520,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2244,Z3663⟩,⟨⟨(R u65 Z421 65),(R Z5535 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u124 (R u76 Z1439 76) 124),(R (R (R Z6996 u28 28) u40 40) u104 104),(R u124 (R u76 Z1439 76) 124),(R u124 (R u76 Z1439 76) 124)⟩,(R (R Z2506 u104 104) u128 128),(R (R Z4258 u90 90) u93 93)⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z5753,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1732,(R (R (R Z7592 u28 28) u40 40) u104 104),Z1732,Z1732⟩,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R Z5080 u84 84) u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6224,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R (R Z1973 u104 104) u118 118),Z3385,Z5262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5333 u90 90) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z968 u84 84),Z6316,(R Z968 u84 84),(R Z968 u84 84)⟩,(R u57 Z2089 57),Z3488⟩,⟨⟨(R u78 Z288 78),(R Z5426 u93 93),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1207,Z6628,Z1207,Z1207⟩,(R (R Z2316 u46 46) u61 61),Z3775⟩,⟨⟨(R u76 Z522 76),(R Z5572 u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u63 Z1572 63),(R (R Z7222 u40 40) u104 104),(R u63 Z1572 63),(R u63 Z1572 63)⟩,(R Z2634 u52 52),Z4342⟩,⟨⟨(R u71 Z746 71),Z5988,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1788,Z7715,Z1788,Z1788⟩,(R u63 (R u57 Z3030 57) 63),(R Z5122 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5357 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z6384 u40 40) u104 104),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,(R (R Z2161 u46 46) u58 58),Z3547⟩,⟨⟨(R u71 Z325 71),(R Z5450 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z6726 u40 40) u104 104),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R u126 (R u78 Z2390 78) 126),Z3827⟩,⟨⟨(R u76 Z588 76),Z5625,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1638,(R (R (R Z7357 u28 28) u40 40) u104 104),Z1638,Z1638⟩,(R u116 Z2704 116),(R Z4453 u117 117)⟩,⟨⟨(R u78 (R u76 Z797 76) 78),Z6076,(R u78 (R u76 Z797 76) 78),(R u78 (R u76 Z797 76) 78)⟩,⟨(R Z1842 u52 52),(R (R Z7771 u40 40) u104 104),(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R u63 Z3231 63),(R Z5180 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5377 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z6464,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2222,Z3620⟩,⟨⟨(R u71 Z361 71),(R Z5515 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1384,(R (R Z6851 u40 40) u104 104),Z1384,Z1384⟩,(R Z2453 u127 127),Z3883⟩,⟨⟨(R Z623 u14 14),Z5680,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u65 Z1698 65),(R (R (R Z7526 u28 28) u40 40) u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u63 Z2840 63),(R Z5065 u84 84)⟩,⟨⟨(R u65 Z856 65),Z6172,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1899,(R (R Z7833 u40 40) u104 104),Z1899,Z1899⟩,Z3351,(R Z5222 u93 93)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5399 u90 90) u117 117),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u71 Z1165 71),(R Z6544 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2267 u12 12) u60 60),Z3710⟩,⟨⟨(R u65 Z428 65),(R (R Z5547 u93 93) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1461,(R (R Z7048 u40 40) u104 104),Z1461,Z1461⟩,(R u121 Z2535 121),(R Z4266 u90 90)⟩,⟨⟨(R u7 Z707 7),Z5818,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1744,(R (R Z7613 u40 40) u104 104),Z1744,Z1744⟩,(R u57 Z2940 57),(R (R (R Z5084 u84 84) u90 90) u117 117)⟩,⟨⟨Z917,Z6244,Z917,Z917⟩,Z1977,Z3413,Z5292⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25020 ok25020)
