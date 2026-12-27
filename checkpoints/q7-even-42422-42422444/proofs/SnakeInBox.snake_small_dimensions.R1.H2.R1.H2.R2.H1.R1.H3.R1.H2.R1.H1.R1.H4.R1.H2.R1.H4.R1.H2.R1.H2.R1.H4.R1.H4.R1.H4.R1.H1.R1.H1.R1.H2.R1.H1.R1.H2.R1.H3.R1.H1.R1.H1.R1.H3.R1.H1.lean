import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s37625 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178845) (lf 7010528436916257636364) (lf 57349)) (node (lf 6644129827) (lf 963882476215304216) (lf 972885277557702724) (lf 6644129827)) (node (lf 7822338331541218279556) (lf 1026915280154820652) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135255434215590) (lf 137998105100300) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 79174032212100) (lf 196619) (lf 1071939182069088278) (lf 79174032212100)) (node (lf 90068884532267569981440010) (lf 864776894657544220) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132458639373) (lf 105559156588602) (lf 51132458639373) (lf 51132458639373)) (node (lf 2023651) (lf 91267317694502) (lf 2023651) (lf 2023651))) (node (node (lf 2214731785) (lf 105557411708939) (lf 7010528450110397169700) (lf 2214731785)) (node (lf 12282388643) (lf 900819985864507432) (lf 12282388643) (lf 12282388643)) (node (lf 12544308438262711230532) (lf 125357211287616) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 3195139) (lf 8190984947447971807240) (lf 3195139) (lf 3195139))) (node (node (lf 85232590957989897410068490) (lf 774704900767711256) (lf 7231979454286396899370) (lf 85232590957989897410068490)) (node (lf 4228341807) (lf 819749694074175532) (lf 4228341807) (lf 4228341807)) (node (lf 12765561280206010400794) (lf 8486529211176512684116) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3457325) (lf 855758700152225800) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597573) (lf 3539303) (lf 882782499758440460) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 126450683035672) (lf 1071978764487606342) (lf 88255274378863047984037892)) (node (lf 57729259987013) (lf 7379562420672666271798) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030076801099) (lf 1130525562327777302) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 24740957921293) (lf 94560953106439) (lf 8191210137324945391642) (lf 24740957921293)) (node (lf 59926672416781) (lf 8412580074508629049372) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436465227) (lf 1035940071326974010) (lf 5436465227) (lf 5436465227)) (node (lf 8121147479) (lf 138002265882672) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237139) (lf 954868683447631936) (lf 7969876235535350530084) (lf 1237139)) (node (lf 105015777091751) (lf 126450682773544) (lf 105015777091751) (lf 105015777091751)) (node (lf 47834326425623) (lf 9150539933640156676168) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293449) (lf 6272586614173472079880) (lf 3293449) (lf 3293449))) (node (node (lf 10805813389) (lf 116553870016536) (lf 104458302767152) (lf 10805813389)) (node (lf 1441187619047702560) (lf 1026915279751823404) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6376087583) (lf 1035953265466703962) (lf 6376087583) (lf 6376087583)) (node (lf 3522875) (lf 7674701293364533772296) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 7010501420816051503126) (lf 2483134469)) (node (lf 88859811120685952419553286) (lf 954848888546983964) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 57729796874249) (lf 7822338321638029361206) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941709) (lf 1130534358689366042) (lf 1941709) (lf 1941709))) (node (node (lf 112711552835717) (lf 126453166161960) (lf 87967909937184) (lf 112711552835717)) (node (lf 7449485359) (lf 8412670146501176623132) (lf 7449485359) (lf 7449485359)) (node (lf 1071978771065200842) (lf 136347495645242) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1693419988264583272) (lf 999903578733396030) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1237015) (lf 14228217940) (lf 855785095410728998) (lf 1237015)) (node (lf 9076653869361651826838) (lf 1026930672914726952) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 954875277229064268) (lf 1777753) (lf 1777753)) (node (lf 3227927) (lf 720650714149552136) (lf 3227927) (lf 3227927))) (node (node (lf 10805829787) (lf 1116987273641295896) (lf 107764488126532) (lf 10805829787)) (node (lf 13624713411) (lf 7896107278036934131756) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 137999716098084) (lf 15504007363) (lf 15504007363)) (node (lf 3211591) (lf 1071931485487415304) (lf 3211591) (lf 3211591)))) (node (node (node (lf 319495) (lf 3441023) (lf 999900282413105174) (lf 319495)) (node (lf 26940786647049) (lf 94568469331996) (lf 26940786647049) (lf 26940786647049)) (node (lf 58829979639883) (lf 9150548930943806783542) (lf 58829979639883) (lf 58829979639883)) (node (lf 140753462198480) (lf 138001058660388) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 1695889) (lf 100064886734902) (lf 999887084515278880) (lf 1695889)) (node (lf 26941055115281) (lf 9150611967044938924060) (lf 26941055115281) (lf 26941055115281)) (node (lf 6107603027) (lf 112163071557696) (lf 6107603027) (lf 6107603027)) (node (lf 2056413) (lf 1130534361910591562) (lf 2056413) (lf 2056413))) (node (node (lf 963870386419851398) (lf 15301959780) (lf 909818389160575014) (lf 963870386419851398)) (node (lf 11584825526706189451290) (lf 1026938369496236072) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1117012018962530504) (lf 8486529206778466173004) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3326241) (lf 7231871349203642138632) (lf 3326241) (lf 3326241))) (node (node (lf 10625473221738958618640) (lf 136347495383064) (lf 999917876880851032) (lf 10625473221738958618640)) (node (lf 112713432342723) (lf 8412670155297269645356) (lf 112713432342723) (lf 112713432342723)) (node (lf 1062975421309026468) (lf 1130511267736879112) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3342675) (lf 7674521151578461880332) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 548869) (lf 3318163) (lf 855760899175481356) (lf 548869)) (node (lf 15235063971) (lf 116554273030168) (lf 936856481612562500) (lf 15235063971)) (node (lf 8412670172896167501956) (lf 1116987273641803820) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 57731273498697) (lf 137998105378828) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 109960827576454) (lf 136348770959384) (lf 738675004505620506) (lf 109960827576454)) (node (lf 94569476931722) (lf 963856087936090140) (lf 94569476931722) (lf 94569476931722)) (node (lf 112713566560397) (lf 105560230330426) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056403) (lf 138001058709546) (lf 2056403) (lf 2056403))) (node (node (lf 5436088337) (lf 9060433978) (lf 101166076002340) (lf 5436088337)) (node (lf 1515685) (lf 12214255656) (lf 1515685) (lf 1515685)) (node (lf 14295916741) (lf 8486529200181396406336) (lf 14295916741) (lf 14295916741)) (node (lf 3293443) (lf 6272568599774962565128) (lf 3293443) (lf 3293443))) (node (node (lf 86871821664394) (lf 918820090991050776) (lf 7453367404769078444074) (lf 86871821664394)) (node (lf 106115691372703) (lf 819749696221659180) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241869853) (lf 1026938369496268886) (lf 6241869853) (lf 6241869853)) (node (lf 3244337) (lf 1071931485487235080) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597575) (lf 3457387) (lf 972854492306014220) (lf 1597575)) (node (lf 11611185285) (lf 15435874328) (lf 972891875701358672) (lf 11611185285)) (node (lf 44535120453641) (lf 864791190053584950) (lf 44535120453641) (lf 44535120453641)) (node (lf 13355938164705535475754) (lf 1130493676758532122) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 42334217674757) (lf 9060171816) (lf 972862188887408666) (lf 42334217674757)) (node (lf 90673421238059478307602444) (lf 7822320292945868685340) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5302214727) (lf 116554273030202) (lf 5302214727) (lf 5302214727)) (node (lf 974903) (lf 16845176880) (lf 974903) (lf 974903))) (node (node (lf 10403111059) (lf 1026926277485690944) (lf 972867686445547556) (lf 10403111059)) (node (lf 135802102669479) (lf 918839882200645672) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610110882003) (lf 13422510152) (lf 122610110882003) (lf 122610110882003)) (node (lf 3244301) (lf 693629114103578632) (lf 3244301) (lf 3244301))) (node (node (lf 990879889489084556) (lf 7113867288) (lf 972885277557686320) (lf 990879889489084556)) (node (lf 141300197744801) (lf 7379562415175108132908) (lf 141300197744801) (lf 141300197744801)) (node (lf 14967029918) (lf 126459138850916) (lf 14967029918) (lf 14967029918)) (node (lf 3350935) (lf 8781505937789120135176) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122437) (lf 3187075) (lf 7010510428015306260502) (lf 1122437)) (node (lf 127005875364007) (lf 1026906483658653724) (lf 127005875364007) (lf 127005875364007)) (node (lf 119310502109321) (lf 8486421108292781178934) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906480301) (lf 137999447097376) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046280383705464964) (lf 94561892663303) (lf 936849888300892192) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 117658213859356) (lf 7449468967) (lf 7449468967)) (node (lf 1513254010252492816) (lf 16643981370) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 141303956054201) (lf 138001863196740) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 47832447000599) (lf 14362402902) (lf 936849888703545382) (lf 47832447000599)) (node (lf 136902151184567) (lf 954875276826345512) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426882121) (lf 954875278302806092) (lf 66526426882121) (lf 66526426882121)) (node (lf 3424537) (lf 828752500516749320) (lf 3424537) (lf 3424537))) (node (node (lf 10671579287) (lf 100061598367768) (lf 999906881764573252) (lf 10671579287)) (node (lf 15235375299) (lf 900814490588217388) (lf 15235375299) (lf 15235375299)) (node (lf 59930430972003) (lf 138002266234954) (lf 59930430972003) (lf 59930430972003)) (node (lf 3342663) (lf 7969930263337716285448) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1368199) (lf 85771235328007) (lf 7969849206241004863510) (lf 1368199)) (node (lf 10920940892388331929636) (lf 9150359765465805717532) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 99740291233317385788735498) (lf 1116992771199811638) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17181819088) (lf 1130517866685792292) (lf 17181819088) (lf 17181819088))) (node (node (lf 1302663) (lf 963870384875814966) (lf 972865487422292000) (lf 1302663)) (node (lf 11215908654132681342992) (lf 900814488306286632) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916739) (lf 7896161332227578953792) (lf 14295916739) (lf 14295916739)) (node (lf 140754267504860) (lf 138003205652568) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 48929945346057) (lf 868359) (lf 91266445000742) (lf 48929945346057)) (node (lf 4094124061) (lf 7114276904) (lf 4094124061) (lf 4094124061)) (node (lf 136354006221000) (lf 1117004865827848268) (lf 136354006221000) (lf 136354006221000)) (node (lf 3211559) (lf 8191102041038283653128) (lf 3211559) (lf 3211559))) (node (node (lf 106113677893777) (lf 963875879145439256) (lf 882809985267433534) (lf 106113677893777)) (node (lf 125907840311491) (lf 117659287601196) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616103) (lf 1130522262853320712) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473749) (lf 6272586616372495335436) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 286739) (lf 3424613) (lf 882806691430170636) (lf 286739)) (node (lf 12013887651) (lf 116555346771992) (lf 972888576092618822) (lf 12013887651)) (node (lf 98530627489893313900199942) (lf 954863182198292534) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273269289) (lf 1130493676490096662) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 221195) (lf 918820095219302428) (lf 747682205236772890) (lf 221195)) (node (lf 33538393350187) (lf 1035913683047759900) (lf 33538393350187) (lf 33538393350187)) (node (lf 121510062301325) (lf 109957203165242) (lf 121510062301325) (lf 121510062301325)) (node (lf 1728691) (lf 1130517867088445482) (lf 1728691) (lf 1728691))) (node (node (lf 14026940557) (lf 125351036928011) (lf 1071946878650023972) (lf 14026940557)) (node (lf 34638307581975) (lf 1116992771199516712) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832804037) (lf 112163608428616) (lf 14832804037) (lf 14832804037)) (node (lf 3449251) (lf 7231799291609604079624) (lf 3449251) (lf 3449251))) (node (node (lf 51129505521677) (lf 10469212184) (lf 8191327239711350259754) (lf 51129505521677)) (node (lf 105565935485086) (lf 9150404810258172526636) (lf 105565935485086) (lf 105565935485086)) (node (lf 12839352759550854397980) (lf 14362165334) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3424567) (lf 909828288926007304) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335443) (lf 3391859) (lf 8191048005539336503318) (lf 1335443)) (node (lf 1026915284114751620) (lf 125351439925272) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852101) (lf 864791191127326774) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941613) (lf 138001058578458) (lf 1941613) (lf 1941613))) (node (node (lf 81000834017446539126980612) (lf 112159514787880) (lf 7969732118148251156512) (lf 81000834017446539126980612)) (node (lf 129753983303844) (lf 918820091930968092) (lf 129753983303844) (lf 129753983303844)) (node (lf 7449731143) (lf 117653784674362) (lf 7449731143) (lf 7449731143)) (node (lf 16712130775) (lf 138002266783818) (lf 16712130775) (lf 16712130775))) (node (node (lf 1286291) (lf 13422911560) (lf 7010528451209908797478) (lf 1286291)) (node (lf 100617327796375) (lf 1026926274868150312) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976631447) (lf 126457259802696) (lf 122609976631447) (lf 122609976631447)) (node (lf 3162383) (lf 6125039683181291503624) (lf 3162383) (lf 3162383))) (node (node (lf 4228128799) (lf 918828887084204056) (lf 118754235842608) (lf 4228128799)) (node (lf 1153027620231119008) (lf 864785692495446060) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1859683) (lf 136354877866086) (lf 1859683) (lf 1859683)) (node (lf 3473729) (lf 7969876220142187741192) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 747680008495218710) (lf 11074117765)) (node (lf 1035927981531652230) (lf 6715389547731715719196) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114362699776136) (lf 8412670160794827784246) (lf 114362699776136) (lf 114362699776136)) (node (lf 7449960527) (lf 1130514567882424352) (lf 7449960527) (lf 7449960527))) (node (node (lf 647179) (lf 94564040146955) (lf 7231979448788838760480) (lf 647179)) (node (lf 16040452267) (lf 1035913683048022044) (lf 16040452267) (lf 16040452267)) (node (lf 14027448521) (lf 126450951569466) (lf 14027448521) (lf 14027448521)) (node (lf 136905708208312) (lf 138002265882694) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 84023517438318590189256710) (lf 1117010364661170262) (lf 1071957877524906022) (lf 84023517438318590189256710)) (node (lf 34638710399003) (lf 1117004865827602472) (lf 34638710399003) (lf 34638710399003)) (node (lf 48933972287513) (lf 13690945612) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195163) (lf 7969732104954111623176) (lf 3195163) (lf 3195163))) (node (node (lf 14966579351) (lf 105557411708952) (lf 122058139484230) (lf 14966579351)) (node (lf 46734412161093) (lf 112161729380396) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678058756990325784612) (lf 1130488177992351752) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3260747) (lf 972852293282758664) (lf 3260747) (lf 3260747)))) (node (node (node (lf 40134926016521) (lf 94567328481304) (lf 7969876227838769135638) (lf 40134926016521)) (node (lf 1400875) (lf 7527091322972686172188) (lf 1400875) (lf 1400875)) (node (lf 112163810721930) (lf 136351656640566) (lf 112163810721930) (lf 112163810721930)) (node (lf 974947) (lf 1130496976098770982) (lf 974947) (lf 974947))) (node (node (lf 1695903) (lf 12214255627) (lf 6272640672762163413028) (lf 1695903)) (node (lf 3959873587) (lf 94564040146984) (lf 3959873587) (lf 3959873587)) (node (lf 963886882651390098) (lf 954868681233039424) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 210014640652382) (lf 5682227753418909384712) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 50029859676187) (lf 16644104312) (lf 999890383721447462) (lf 50029859676187)) (node (lf 1564735) (lf 868392) (lf 1564735) (lf 1564735)) (node (lf 51133398278171) (lf 1026937269984641108) (lf 51133398278171) (lf 51133398278171)) (node (lf 3424553) (lf 828755799051681800) (lf 3424553) (lf 3424553))) (node (node (lf 864779649745649808) (lf 1035933474257109016) (lf 8781532989073698357310) (lf 864779649745649808)) (node (lf 112713432342661) (lf 1035922479141044268) (lf 112713432342661) (lf 112713432342661)) (node (lf 108203214782563847118798886) (lf 1130488178260787212) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424599) (lf 720652913172807692) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1106053) (lf 3359079) (lf 101164465848332) (lf 1106053)) (node (lf 55528357404707) (lf 1035945568885194776) (lf 114356189265990) (lf 55528357404707)) (node (lf 98531217821735768159698950) (lf 1026920777309962294) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500509225) (lf 138001058545686) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1269899) (lf 10470121500) (lf 828755800259641370) (lf 1269899)) (node (lf 24741897609229) (lf 7527136358968959959068) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132620) (lf 1117002666804314170) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958549) (lf 16845832240) (lf 958549) (lf 958549))) (node (node (lf 1204243) (lf 7114014731) (lf 855774093852000292) (lf 1204243)) (node (lf 11437512784544503578646) (lf 116553870164008) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232775721031) (lf 116561655005256) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178761) (lf 7969669054559328321544) (lf 3178761) (lf 3178761))) (node (node (lf 10478164998020239958028) (lf 3892641816) (lf 12348604464) (lf 10478164998020239958028)) (node (lf 35738356260897) (lf 954857684640153644) (lf 35738356260897) (lf 35738356260897)) (node (lf 121510263619740) (lf 15301640282) (lf 121510263619740) (lf 121510263619740)) (node (lf 3391803) (lf 101164197412872) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1089541) (lf 3252619) (lf 720658410730946582) (lf 1089541)) (node (lf 56628540153895) (lf 85765799608348) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933166948361) (lf 109963377180726) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693645) (lf 1130514567479771162) (lf 7315693645) (lf 7315693645))) (node (node (lf 112710479126669) (lf 1105960) (lf 828753601639006240) (lf 112710479126669)) (node (lf 1433647) (lf 918820093004709916) (lf 1433647) (lf 1433647)) (node (lf 16040730831) (lf 737338) (lf 16040730831) (lf 16040730831)) (node (lf 16577650871) (lf 1130511271360757822) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295474309) (lf 1026932874555457612) (lf 101166210220070) (lf 14295474309)) (node (lf 7010591510958326464662) (lf 954873077803057192) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571222) (lf 1026930673317609544) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293455) (lf 7231844327605877866504) (lf 3293455) (lf 3293455))) (node (node (lf 6375596059) (lf 11543085080) (lf 936853188446388286) (lf 6375596059)) (node (lf 4765294659) (lf 864785693569187884) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 1117018059967381604) (lf 7181492323) (lf 7181492323)) (node (lf 3178821) (lf 936823494653034504) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221798021) (lf 3539325) (lf 972859988790083606) (lf 13221798021)) (node (lf 57727112241189) (lf 7527046286976412385308) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 117659958689846) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 1130534359092019232) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187979) (lf 11543863340) (lf 8191237162221244547104) (lf 1187979)) (node (lf 1071961176664260774) (lf 126454307012636) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14027399313) (lf 8412616123096857378880) (lf 14027399313) (lf 14027399313)) (node (lf 761917) (lf 138004682096710) (lf 761917) (lf 761917))) (node (node (lf 118209782210711) (lf 125353654517850) (lf 7674701309857208188966) (lf 118209782210711)) (node (lf 32439015923739) (lf 1035944469373550632) (lf 32439015923739) (lf 32439015923739)) (node (lf 119311441764553) (lf 125358016593996) (lf 119311441764553) (lf 119311441764553)) (node (lf 3490077) (lf 6272640657369000624136) (lf 3490077) (lf 3490077))) (node (node (lf 35736342749213) (lf 6040272920) (lf 111063023288394) (lf 35736342749213)) (node (lf 55531042021381) (lf 9150503889449974857772) (lf 55531042021381) (lf 55531042021381)) (node (lf 130307497435301) (lf 1130496974085505032) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211601) (lf 6124994649384040972300) (lf 3211601) (lf 3211601)))) (node (node (node (lf 79791760605864921497911300) (lf 105562444922904) (lf 82470351978518) (lf 79791760605864921497911300)) (node (lf 58827831861283) (lf 100066027552796) (lf 58827831861283) (lf 58827831861283)) (node (lf 51132727140427) (lf 900825483422728250) (lf 51132727140427) (lf 51132727140427)) (node (lf 811059) (lf 137999849930790) (lf 811059) (lf 811059))) (node (node (lf 1140957193) (lf 1035927978913873974) (lf 7969741127546529169444) (lf 1140957193)) (node (lf 3959840787) (lf 94565113888808) (lf 3959840787) (lf 3959840787)) (node (lf 102762974726248130400632900) (lf 12885639232) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17249018049) (lf 828739306377019400) (lf 17249018049) (lf 17249018049))) (node (node (lf 50031738707987) (lf 1117018061242564708) (lf 855785095679164458) (lf 50031738707987)) (node (lf 35738356211759) (lf 1117018059967332392) (lf 35738356211759) (lf 35738356211759)) (node (lf 52232909840411) (lf 125358553464916) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244331) (lf 7969759126551875895304) (lf 3244331) (lf 3244331))) (node (node (lf 2617548835) (lf 963880277192015896) (lf 936853183077679166) (lf 2617548835)) (node (lf 125908377247941) (lf 126455380754476) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805726941351) (lf 1130494775330652172) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391835) (lf 738667311682322444) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 90117) (lf 3211615) (lf 7453250294686092181516) (lf 90117)) (node (lf 11208532131) (lf 112156226453528) (lf 107759119417412) (lf 11208532131)) (node (lf 8412634141899923931268) (lf 9150611975841031946284) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135255904018598) (lf 1130514566540247052) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 900799099506311300) (lf 1138712) (lf 7010483408616565243930) (lf 900799099506311300)) (node (lf 96218878664867) (lf 900805692213379100) (lf 96218878664867) (lf 96218878664867)) (node (lf 114912724082885) (lf 12885426234) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023635) (lf 137999850209318) (lf 2023635) (lf 2023635))) (node (node (lf 3288473609) (lf 105562444922938) (lf 7453250307880231714852) (lf 3288473609)) (node (lf 12282388627) (lf 918834384642424872) (lf 12282388627) (lf 12282388627)) (node (lf 119311307530437) (lf 126456722931776) (lf 119311307530437) (lf 119311307530437)) (node (lf 3227907) (lf 5682272789415183171592) (lf 3227907) (lf 3227907))) (node (node (lf 711654513434574986) (lf 85765799510040) (lf 855777392386883626) (lf 711654513434574986)) (node (lf 4228309039) (lf 7084369473998944649260) (lf 4228309039) (lf 4228309039)) (node (lf 1810525) (lf 1026937270387376212) (lf 1810525) (lf 1810525)) (node (lf 3522861) (lf 882780298319101960) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1138823) (lf 3359083) (lf 972854491232124940) (lf 1138823)) (node (lf 11611185315) (lf 7114276888) (lf 130849266532422) (lf 11611185315)) (node (lf 40136939708425) (lf 7527136373262611120182) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076604459) (lf 137998776467478) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 42333143965709) (lf 94567328481320) (lf 882790196339834906) (lf 42333143965709)) (node (lf 90673421238059478307651620) (lf 8486367050803601473564) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436465223) (lf 112157300195386) (lf 5436465223) (lf 5436465223)) (node (lf 8121147447) (lf 138002668585008) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269907) (lf 105562445135936) (lf 936838887815823396) (lf 1269907)) (node (lf 105015777091735) (lf 7114014760) (lf 105015777091735) (lf 105015777091735)) (node (lf 65427317907527) (lf 117661166649416) (lf 65427317907527) (lf 65427317907527)) (node (lf 3326217) (lf 693629112627183624) (lf 3326217) (lf 3326217))) (node (node (lf 14832378013) (lf 6040125464) (lf 936853181466918960) (lf 14832378013)) (node (lf 1441187618913386528) (lf 1035922479140782124) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 12913148743045081579550) (lf 125351439925338) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3211583) (lf 7969849198544423469064) (lf 3211583) (lf 3211583)))) (node (node (node (lf 4630618117) (lf 3473785) (lf 7969732112650693017622) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 963856087935942684) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745161) (lf 918834385582129206) (lf 57730333745161) (lf 57730333745161)) (node (lf 1941677) (lf 1130493677161185312) (lf 1941677) (lf 1941677))) (node (node (lf 112711552966797) (lf 9329000488) (lf 855785095008075808) (lf 112711552966797)) (node (lf 3154468903) (lf 8486457122796149047324) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 15301640250) (lf 1712209) (lf 1712209)) (node (lf 1693419988264583256) (lf 1130525565012131902) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 30238247673875) (lf 1117009265149542484) (lf 882806693175001126) (lf 30238247673875)) (node (lf 9076653868811560468630) (lf 1035937872303685672) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603593) (lf 116561923440716) (lf 48934106603593) (lf 48934106603593)) (node (lf 3277079) (lf 6125057697579801018376) (lf 3277079) (lf 3277079))) (node (node (lf 10805829783) (lf 100059450884120) (lf 909834889216999492) (lf 10805829783)) (node (lf 14161584323) (lf 109962706092076) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 138000118751274) (lf 15504007331) (lf 15504007331)) (node (lf 3227975) (lf 7969903241739952013320) (lf 3227975) (lf 3227975)))) (node (node (node (lf 581639) (lf 3473791) (lf 101165136936982) (lf 581639)) (node (lf 57727649128485) (lf 8412490002516081475612) (lf 57727649128485) (lf 57727649128485)) (node (lf 58829979607107) (lf 12214550582) (lf 58829979607107) (lf 58829979607107)) (node (lf 17181819116) (lf 1130507971080994852) (lf 17181819116) (lf 17181819116))) (node (node (lf 1302667) (lf 864791188308672523) (lf 87967910117408) (lf 1302667)) (node (lf 35737416572945) (lf 819749693805658152) (lf 35737416572945) (lf 35737416572945)) (node (lf 6107619411) (lf 8412634137495366893632) (lf 6107619411) (lf 6107619411)) (node (lf 2105581) (lf 1130525566220091472) (lf 2105581) (lf 2105581))) (node (node (lf 7896026205551422750854) (lf 15436144742) (lf 936839987327451174) (lf 7896026205551422750854)) (node (lf 11584834533905444192282) (lf 1117010363385823272) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 119311374647496) (lf 1026932872340865100) (lf 119311374647496) (lf 119311374647496)) (node (lf 3195173) (lf 747672309632122888) (lf 3195173) (lf 3195173))) (node (node (lf 10625612834976808796176) (lf 900825483422728216) (lf 118759604682840) (lf 10625612834976808796176)) (node (lf 117111478853827) (lf 954857686116761644) (lf 117111478853827) (lf 117111478853827)) (node (lf 129757741613220) (lf 137997836664840) (lf 129757741613220) (lf 129757741613220)) (node (lf 3375445) (lf 7969669056758351577100) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 155659) (lf 3514795) (lf 972854491231944716) (lf 155659)) (node (lf 11476983971) (lf 14227767320) (lf 8191327254005001420868) (lf 11476983971)) (node (lf 56629748359235) (lf 864791188308705334) (lf 56629748359235) (lf 56629748359235)) (node (lf 57731273498665) (lf 1130534357749841932) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 109960827576452) (lf 85771235426332) (lf 6272640667264605274138) (lf 109960827576452)) (node (lf 95668988559498) (lf 85767947239452) (lf 95668988559498) (lf 95668988559498)) (node (lf 121510062301381) (lf 1116998268757737530) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056371) (lf 1130507971483648042) (lf 2056371) (lf 2056371))) (node (node (lf 5436219409) (lf 9328869434) (lf 855774093315014692) (lf 5436219409)) (node (lf 12349489316) (lf 1026920777309929512) (lf 12349489316) (lf 12349489316)) (node (lf 121510599237829) (lf 1026926275271098432) (lf 121510599237829) (lf 121510599237829)) (node (lf 3318163) (lf 675614714117668872) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 954848888546885656) (lf 882798992432857130) (lf 1286173)) (node (lf 864796144030826654) (lf 100067101294636) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6241820749) (lf 1117010363385856086) (lf 6241820749) (lf 6241820749)) (node (lf 3309873) (lf 855785093397463048) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204363) (lf 3285391) (lf 6125012669280108625942) (lf 1204363)) (node (lf 15369347237) (lf 868376) (lf 999917871512141912) (lf 15369347237)) (node (lf 57730333745223) (lf 105565330604086) (lf 57730333745223) (lf 57730333745223)) (node (lf 13355938164705535279146) (lf 1130494776270176282) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 42334217805837) (lf 9328607272) (lf 6125057710773940551712) (lf 42334217805837)) (node (lf 95119232770189) (lf 109961632350236) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 14227767354) (lf 6375989323) (lf 6375989323)) (node (lf 7986798647) (lf 138004682096688) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013723795) (lf 1116998270033264704) (lf 999889284209819684) (lf 12013723795)) (node (lf 135802102669463) (lf 954868679756480552) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748119) (lf 109958277054536) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260685) (lf 7453178234893030866952) (lf 3260685) (lf 3260685))) (node (node (lf 1302559) (lf 94561892663320) (lf 114354578571312) (lf 1302559)) (node (lf 141300197695649) (lf 7527136367765052981292) (lf 141300197695649) (lf 141300197695649)) (node (lf 14966964382) (lf 15301689444) (lf 14966964382) (lf 14966964382)) (node (lf 3375425) (lf 882780298453483528) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074084997) (lf 3219847) (lf 747680006213517334) (lf 11074084997)) (node (lf 819750800901554310) (lf 1035913683047612444) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119311039013001) (lf 7896161326730020814902) (lf 119311039013001) (lf 119311039013001)) (node (lf 1957999) (lf 138001058627616) (lf 1957999) (lf 1957999))) (node (node (lf 7527046286980976582794) (lf 94567328596012) (lf 972878685319921696) (lf 7527046286980976582794)) (node (lf 7449600047) (lf 9150548916650155622428) (lf 7449600047) (lf 7449600047)) (node (lf 1513254010118275088) (lf 1035953265466703930) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 140754200477912) (lf 1130517868833275972) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 47832446984211) (lf 14362001419) (lf 972878685722574886) (lf 47832446984211)) (node (lf 16711688377) (lf 13690830888) (lf 16711688377) (lf 16711688377)) (node (lf 48934106505241) (lf 9150539935839179931724) (lf 48934106505241) (lf 48934106505241)) (node (lf 3490073) (lf 7010501413119470108680) (lf 3490073) (lf 3490073))) (node (node (lf 12819095707) (lf 12214255640) (lf 107764488405060) (lf 12819095707)) (node (lf 1017928978064244931) (lf 9150485875051465343020) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 57731139018789) (lf 138003608412254) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162443) (lf 8191291192222633558024) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1122313) (lf 1105931) (lf 8191210135125922136086) (lf 1122313)) (node (lf 10920940888539839889416) (lf 819740897981153308) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 927853687049044106) (lf 125356540198966) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17181802704) (lf 1130525563267301412) (lf 17181802704) (lf 17181802704))) (node (node (lf 1433735) (lf 100064886997046) (lf 8781623044573571514400) (lf 1433735)) (node (lf 11215908654132681310224) (lf 918828887084204072) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14295916691) (lf 116561118134336) (lf 14295916691) (lf 14295916691)) (node (lf 7986864191) (lf 138003608305758) (lf 7986864191) (lf 7986864191))) (node (node (lf 48930482233353) (lf 1106026) (lf 8781559997477323096102) (lf 48930482233353)) (node (lf 4362575917) (lf 136347495645224) (lf 4362575917) (lf 4362575917)) (node (lf 136354006204616) (lf 117661971955796) (lf 136354006204616) (lf 136354006204616)) (node (lf 3227943) (lf 747672311913824264) (lf 3227943) (lf 3227943))) (node (node (lf 864779649745649808) (lf 105559156588568) (lf 7674728344649111994430) (lf 864779649745649808)) (node (lf 125908377182403) (lf 9150548925446248644652) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273252903) (lf 1130525561388253192) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490133) (lf 828747003226963980) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548883) (lf 3457381) (lf 101164465569804) (lf 548883)) (node (lf 15235113123) (lf 1117009263874179096) (lf 111057654333510) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 963870381587251254) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738633) (lf 1130494776001740822) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 352267) (lf 85771235835932) (lf 7453232287984164061210) (lf 352267)) (node (lf 26941055131661) (lf 85769020981276) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132676) (lf 13422362682) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1126035161941164210) (lf 1130525563669954602) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10805715081) (lf 125353654517818) (lf 855785095276511268) (lf 10805715081)) (node (lf 65425170161703) (lf 105557411708968) (lf 65425170161703) (lf 65425170161703)) (node (lf 990910679573217476) (lf 8412634141893413404744) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3514795) (lf 675614715594063880) (lf 3514795) (lf 3514795))) (node (node (lf 10478164998020239958042) (lf 1116978477548142616) (lf 972870984980430890) (lf 10478164998020239958042)) (node (lf 864796144030826654) (lf 864785690750566444) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832804045) (lf 136353804124246) (lf 14832804045) (lf 14832804045)) (node (lf 3473719) (lf 936849886690279432) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597587) (lf 3424627) (lf 828750302432985110) (lf 1597587)) (node (lf 1368103) (lf 1117018059967332376) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 9150449851752004452406) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742821) (lf 1130507970409906202) (lf 7315742821) (lf 7315742821))) (node (node (lf 81000834017453136398098442) (lf 117656804573224) (lf 8191093047033168429088) (lf 81000834017453136398098442)) (node (lf 129753983303820) (lf 112160655638556) (lf 129753983303820) (lf 129753983303820)) (node (lf 7449862223) (lf 14362001466) (lf 7449862223) (lf 7449862223)) (node (lf 16712130743) (lf 138002669437008) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295474323) (lf 1117002667811340360) (lf 7453250308979743342630) (lf 14295474323)) (node (lf 105015642742935) (lf 1035933474257109032) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068439) (lf 13422641224) (lf 135804653068439) (lf 135804653068439)) (node (lf 3211535) (lf 720650710391455752) (lf 3211535) (lf 3211535))) (node (node (lf 6375612447) (lf 954857684640038936) (lf 130849266532400) (lf 6375612447)) (node (lf 140750441922720) (lf 105564659515436) (lf 140750441922720) (lf 140750441922720)) (node (lf 6913040483) (lf 16643981418) (lf 6913040483) (lf 6913040483)) (node (lf 3506497) (lf 8191237149027105013768) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221601413) (lf 3441021) (lf 765694403246637078) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 774704901707366428) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118760746287240) (lf 8486457137089800208438) (lf 118760746287240) (lf 118760746287240)) (node (lf 7449960495) (lf 1130517866417356832) (lf 7449960495) (lf 7449960495))) (node (node (lf 385055) (lf 11543085063) (lf 7969849211738563002400) (lf 385055)) (node (lf 12819226791) (lf 85769021243420) (lf 12819226791) (lf 12819226791)) (node (lf 14027432137) (lf 7527172407557188288576) (lf 14027432137) (lf 14027432137)) (node (lf 140754200232120) (lf 138002668585030) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 84023517546408279848181766) (lf 1106010) (lf 7231979452087373643814) (lf 84023517546408279848181766)) (node (lf 34638576115755) (lf 116554273030184) (lf 34638576115755) (lf 34638576115755)) (node (lf 66526426865689) (lf 1026932871938129996) (lf 66526426865689) (lf 66526426865689)) (node (lf 3277083) (lf 8191093033839028895752) (lf 3277083) (lf 3277083))) (node (node (lf 14966841503) (lf 109955995090968) (lf 12348883014) (lf 14966841503)) (node (lf 55530505183301) (lf 8412634126500250615852) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076771388835266596) (lf 1130491476527284232) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293515) (lf 999873891047030792) (lf 3293515) (lf 3293515)))) (node (node (node (lf 40134926082057) (lf 100064618266648) (lf 936831191234428950) (lf 40134926082057)) (node (lf 58827831877675) (lf 7822239228152575868956) (lf 58827831877675) (lf 58827831877675)) (node (lf 113263322349706) (lf 8486529194683838267446) (lf 113263322349706) (lf 113263322349706)) (node (lf 974931) (lf 137999849750566) (lf 974931) (lf 974931))) (node (node (lf 1695919) (lf 12214951990) (lf 747687701318516772) (lf 1695919)) (node (lf 3691405347) (lf 11543085096) (lf 3691405347) (lf 3691405347)) (node (lf 1744981) (lf 9150539929242110165056) (lf 1744981) (lf 1744981)) (node (lf 210014640652350) (lf 6051162634893771505672) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 50031738724379) (lf 16643981323) (lf 855777391849898026) (lf 50031738724379)) (node (lf 35738356244535) (lf 16643981352) (lf 35738356244535) (lf 35738356244535)) (node (lf 51133398212635) (lf 1035944469373599828) (lf 51133398212635) (lf 51133398212635)) (node (lf 3457321) (lf 7010528434717234380808) (lf 3457321) (lf 3457321))) (node (node (lf 105563922088080) (lf 105560230330392) (lf 972881979022819390) (lf 105563922088080)) (node (lf 125908377215173) (lf 94565114265644) (lf 125908377215173) (lf 125908377215173)) (node (lf 108203214755541699262988326) (lf 720652914045222924) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490135) (lf 6272631652368769122316) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138821) (lf 3408231) (lf 7231979437793722482700) (lf 1138821)) (node (lf 24741763391493) (lf 1117010363385823256) (lf 999917870841004102) (lf 24741763391493)) (node (lf 1646665) (lf 1035927976698921014) (lf 1646665) (lf 1646665)) (node (lf 61030211084363) (lf 1130507970141470742) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1400971) (lf 1026906486276390940) (lf 765696606027989018) (lf 1400971)) (node (lf 59926403964941) (lf 7822284264148849655836) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854107422429315212) (lf 112156226453562) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023543) (lf 138001460478000) (lf 2023543) (lf 2023543))) (node (node (lf 1812127763) (lf 9329000506) (lf 7674701308757696561188) (lf 1812127763)) (node (lf 11437512780695877238806) (lf 6040272936) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232775720983) (lf 8412670170690432434248) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211529) (lf 8191029983444245594120) (lf 3211529) (lf 3211529))) (node (node (lf 10805813403) (lf 105557411561496) (lf 118759604551728) (lf 10805813403)) (node (lf 35738356162593) (lf 963864884029112364) (lf 35738356162593) (lf 35738356162593)) (node (lf 1826911) (lf 15435874394) (lf 1826911) (lf 1826911)) (node (lf 3440955) (lf 7231979435594699227144) (lf 3440955) (lf 3440955)))) (node (node (node (lf 872488965) (lf 3375481) (lf 6125057705276382412822) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 864776894657396764) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259970569) (lf 8412616117599299239990) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693613) (lf 1130517866014703642) (lf 7315693613) (lf 7315693613))) (node (node (lf 112711552868493) (lf 327691) (lf 8191102054232423186464) (lf 112711552868493)) (node (lf 3288719403) (lf 9150503880653881835548) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 125351037190202) (lf 14966972619) (lf 14966972619)) (node (lf 1117028512710705334) (lf 138001460543550) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1745053) (lf 112159515033676) (lf 855775192826642470) (lf 1745053)) (node (lf 9076653869361651925158) (lf 963880277192015912) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108004270019068054) (lf 9150611991234194735176) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3326223) (lf 720650711867850760) (lf 3326223) (lf 3326223))) (node (node (lf 4228112407) (lf 1026915279751708696) (lf 972881985465417790) (lf 4228112407)) (node (lf 5033730115) (lf 9150449846254446313516) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 137997837049864) (lf 15504023779) (lf 15504023779)) (node (lf 3195205) (lf 972852292208869384) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1105927) (lf 3359103) (lf 855785094336987158) (lf 1105927)) (node (lf 26940786663433) (lf 7822194192156302082076) (lf 26940786663433) (lf 26940786663433)) (node (lf 58829174317131) (lf 8412679167994082541622) (lf 58829174317131) (lf 58829174317131)) (node (lf 131407076245678) (lf 1130494776941264932) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187975) (lf 1026915282369413164) (lf 882793494874718240) (lf 1187975)) (node (lf 35737416622125) (lf 10469851164) (lf 35737416622125) (lf 35737416622125)) (node (lf 941365585509941392) (lf 900825485704495168) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1711431637323710524) (lf 1130517869235929162) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 819742003734659206) (lf 9329000538) (lf 8191210143922015158310) (lf 819742003734659206)) (node (lf 11584834534455804051498) (lf 116555346772008) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 136903762043093) (lf 126457528238156) (lf 136903762043093) (lf 136903762043093)) (node (lf 3178785) (lf 747672308155727880) (lf 3178785) (lf 3178785))) (node (node (lf 35736342749209) (lf 475160) (lf 972891881070067792) (lf 35736342749209)) (node (lf 97926090784102505085681668) (lf 7896161321232462676012) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 129757741859012) (lf 137997836484616) (lf 129757741859012) (lf 129757741859012)) (node (lf 3244369) (lf 6272568601973985820684) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79791760605869319544422404) (lf 109960223064088) (lf 8191327228716233981974) (lf 79791760605869319544422404)) (node (lf 90067113590792198824411146) (lf 8412535038512355262492) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 918839882200645690) (lf 44535388921869) (lf 44535388921869)) (node (lf 679987) (lf 1130514568285077542) (lf 679987) (lf 679987))) (node (node (lf 2214731789) (lf 1035927979182309430) (lf 8191102056431446442020) (lf 2214731789)) (node (lf 1499315) (lf 1116987273641295912) (lf 1499315) (lf 1499315)) (node (lf 12544308438262711230546) (lf 1026926274868363328) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2105537) (lf 7010393326728413020168) (lf 2105537) (lf 2105537))) (node (node (lf 85231410240267290920763402) (lf 126453166194790) (lf 909828291207708714) (lf 85231410240267290920763402)) (node (lf 4362592311) (lf 126450951569448) (lf 4362592311) (lf 4362592311)) (node (lf 50033349713947) (lf 126458065109076) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260715) (lf 8191120055436793167880) (lf 3260715) (lf 3260715))) (node (node (lf 2885984291) (lf 13422362648) (lf 8191327250706466537534) (lf 2885984291)) (node (lf 125907840311429) (lf 11543593004) (lf 125907840311429) (lf 125907840311429)) (node (lf 135255904018658) (lf 1130496974353940492) (lf 135255904018658) (lf 135255904018658)) (node (lf 3440987) (lf 828753600296828940) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 155653) (lf 3244383) (lf 7969759128750899150860) (lf 155653)) (node (lf 11476967587) (lf 13690830872) (lf 909834883848290372) (lf 11476967587)) (node (lf 8412670170696942895236) (lf 1035922479409578028) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365720846502) (lf 1130517865075179532) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 900799099506311300) (lf 125353654517784) (lf 720660609754202138) (lf 900799099506311300)) (node (lf 783720904639398026) (lf 918820090991296540) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912724082829) (lf 1026926274868150330) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023603) (lf 1130534359494672422) (lf 2023603) (lf 2023603))) (node (node (lf 5435957257) (lf 112159514787898) (lf 7969759141945038684196) (lf 5435957257)) (node (lf 1515699) (lf 954863182198259752) (lf 1515699) (lf 1515699)) (node (lf 14564368595) (lf 12885770304) (lf 14564368595) (lf 14564368595)) (node (lf 3252619) (lf 6051207670890045292552) (lf 3252619) (lf 3252619))) (node (node (lf 86871888846986) (lf 864776894657298456) (lf 7453340383171314171946) (lf 86871888846986)) (node (lf 96111964126363120197550110) (lf 7379517379178834346028) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6241869909) (lf 9150611997831264501844) (lf 6241869909) (lf 6241869909)) (node (lf 3178801) (lf 972852292208689160) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1204359) (lf 3391851) (lf 76972793839628) (lf 1204359)) (node (lf 125905692565667) (lf 136347495645208) (lf 8191327257303536304202) (lf 125905692565667)) (node (lf 48933703852103) (lf 7822284278442500816950) (lf 48933703852103) (lf 48933703852103)) (node (lf 58830516477995) (lf 1130534358420930582) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 42334217707533) (lf 100064618266664) (lf 84669375234074) (lf 42334217707533)) (node (lf 90673421238059478307651596) (lf 864776897476165660) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6376005711) (lf 1117004865827602490) (lf 6376005711) (lf 6376005711)) (node (lf 974951) (lf 138003205521456) (lf 974951) (lf 974951))) (node (node (lf 1466515) (lf 12886007872) (lf 972867685371658276) (lf 1466515)) (node (lf 135802505339063) (lf 136347495383080) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232641372183) (lf 8412679177889687191624) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178765) (lf 828747002958528520) (lf 3178765) (lf 3178765))) (node (node (lf 121506840682637) (lf 327704) (lf 972881979022753840) (lf 121506840682637)) (node (lf 106115691389089) (lf 94565114003500) (lf 106115691389089) (lf 106115691389089)) (node (lf 14967029966) (lf 1117018059967332442) (lf 14967029966) (lf 14967029966)) (node (lf 3277119) (lf 8191210127429340741640) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630814725) (lf 3506553) (lf 6272640665065582018582) (lf 4630814725)) (node (lf 100617059360931) (lf 85767947091996) (lf 100617059360931) (lf 100617059360931)) (node (lf 119311039013061) (lf 112162400469046) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906676941) (lf 1130494776672829472) (lf 15906676941) (lf 15906676941))) (node (node (lf 6346382602072256233604) (lf 136348770959400) (lf 882806692772347936) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 954848890023739420) (lf 4228243499) (lf 4228243499)) (node (lf 12396576851988690042896) (lf 15435874362) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1693419988130267224) (lf 138001460822078) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 30238650343447) (lf 117656804606038) (lf 101166210400294) (lf 30238650343447)) (node (lf 12953526455) (lf 109958276907048) (lf 12953526455) (lf 12953526455)) (node (lf 66526426882133) (lf 8412670172889455689804) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293463) (lf 6272631650169745866760) (lf 3293463) (lf 3293463))) (node (node (lf 12819112095) (lf 864791188308672536) (lf 936856486981271620) (lf 12819112095)) (node (lf 15235326147) (lf 8412616112101741101100) (lf 15235326147) (lf 15235326147)) (node (lf 1035953273856082082) (lf 16845283376) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3260743) (lf 8191264170624869285896) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1122439) (lf 3506559) (lf 7231979443291280621590) (lf 1122439)) (node (lf 57727112224777) (lf 8486276978811053899804) (lf 57727112224777) (lf 57727112224777)) (node (lf 99739700883462732043010058) (lf 1026920777310224438) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15973843152) (lf 137999715713060) (lf 15973843152) (lf 15973843152))) (node (node (lf 1433739) (lf 864791193341919286) (lf 936836690403262496) (lf 1433739)) (node (lf 91880723694654925561987088) (lf 94561892663336) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 102157552558725185994768402) (lf 8486421113790339317824) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2105565) (lf 138002668781648) (lf 2105565) (lf 2105565))) (node (node (lf 18143619768329) (lf 15435874315) (lf 972868784883286054) (lf 18143619768329)) (node (lf 4362575931) (lf 737320) (lf 4362575931) (lf 4362575931)) (node (lf 136354006221012) (lf 9150611993433217990732) (lf 136354006221012) (lf 136354006221012)) (node (lf 3227941) (lf 7453232278088559411208) (lf 3227941) (lf 3227941))) (node (node (lf 10625612834976808763408) (lf 918839882200645656) (lf 122058139566174) (lf 10625612834976808763408)) (node (lf 125907571876035) (lf 9150539918246993887276) (lf 125907571876035) (lf 125907571876035)) (node (lf 1892455) (lf 1130514566271811592) (lf 1892455) (lf 1892455)) (node (lf 3391829) (lf 6051225687487578062860) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 286731) (lf 3375461) (lf 76972793659404) (lf 286731)) (node (lf 12013854883) (lf 1026937269984591896) (lf 972885278631592004) (lf 12013854883)) (node (lf 47834058006599) (lf 900819985864540214) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500755017) (lf 1130488178931875862) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1138699) (lf 819740903416971292) (lf 828753601236353050) (lf 1138699)) (node (lf 1417261) (lf 10469457948) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 954873077803057210) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859795) (lf 138000118366250) (lf 1859795) (lf 1859795))) (node (node (lf 9731940489) (lf 1105978) (lf 972867685371478052) (lf 9731940489)) (node (lf 1499191) (lf 1035927976698888232) (lf 1499191) (lf 1499191)) (node (lf 14832836821) (lf 1035933474525855808) (lf 14832836821) (lf 14832836821)) (node (lf 3326211) (lf 828744803935240200) (lf 3326211) (lf 3326211))) (node (node (lf 18143888236557) (lf 963856087935844376) (lf 93465468256298) (lf 18143888236557)) (node (lf 105565935550638) (lf 8412535047308448284716) (lf 105565935550638) (lf 105565935550638)) (node (lf 6241820701) (lf 125358687682646) (lf 6241820701) (lf 6241820701)) (node (lf 3359031) (lf 882806691161735176) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335435) (lf 3482023) (lf 828747003898052630) (lf 1335435)) (node (lf 125905692565637) (lf 16643981336) (lf 1071975465952804952) (lf 125905692565637)) (node (lf 48933166964745) (lf 8412580088802280210486) (lf 48933166964745) (lf 48933166964745)) (node (lf 13355929156955920744490) (lf 1130496975293464602) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 80999653353768227677749252) (lf 105562444922920) (lf 6272631663363885400096) (lf 80999653353768227677749252)) (node (lf 130303739076749) (lf 900805694495195164) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731147) (lf 1035944469373550650) (lf 7449731147) (lf 7449731147)) (node (lf 7986667575) (lf 138001461477438) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 109960491647048) (lf 1071946878650482724) (lf 14161207443)) (node (lf 105015642841255) (lf 105559156588584) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610110881943) (lf 1117002666804461640) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293453) (lf 8191047997842755108872) (lf 3293453) (lf 3293453))) (node (node (lf 2214846491) (lf 864785690750451736) (lf 118753161953328) (lf 2214846491)) (node (lf 106115624272032) (lf 7822284272944942678060) (lf 106115624272032) (lf 106115624272032)) (node (lf 122609909481630) (lf 136354743648356) (lf 122609909481630) (lf 122609909481630)) (node (lf 3408193) (lf 7453367386077380771848) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221568645) (lf 3375485) (lf 7969741119849947774998) (lf 13221568645)) (node (lf 1035923583015338118) (lf 85769020833820) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118761216090308) (lf 954863182601158710) (lf 118761216090308) (lf 118761216090308)) (node (lf 7449960551) (lf 1130507970812559392) (lf 7449960551) (lf 7449960551))) (node (node (lf 7527046286980775231620) (lf 900814492534374444) (lf 999900283084193824) (lf 7527046286980775231620)) (node (lf 11745452199) (lf 10469720092) (lf 11745452199) (lf 11745452199)) (node (lf 114912858317001) (lf 125351439925306) (lf 114912858317001) (lf 114912858317001)) (node (lf 140754200477880) (lf 1130525565414785092) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 47832447049751) (lf 14362435670) (lf 999900283486847014) (lf 47832447049751)) (node (lf 136352328261814) (lf 1026932871938015272) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426882073) (lf 117661435084876) (lf 66526426882073) (lf 66526426882073)) (node (lf 3522841) (lf 738665110377365512) (lf 3522841) (lf 3522841))) (node (node (lf 14966579355) (lf 1026920777309929496) (lf 114361557975110) (lf 14966579355)) (node (lf 1613893) (lf 7822338316140471222316) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280644) (lf 1130480481410842632) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195211) (lf 936823496263729160) (lf 3195211) (lf 3195211)))) (node (node (node (lf 22541666230281) (lf 136348770959367) (lf 855766399552307222) (lf 22541666230281)) (node (lf 10920940892388331929608) (lf 7084369465202851627036) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 927853687049044106) (lf 126456051843126) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 958547) (lf 137999715991588) (lf 958547) (lf 958547))) (node (node (lf 1695879) (lf 12214255623) (lf 999887085186564128) (lf 1695879)) (node (lf 11215908654132547092496) (lf 954857684640038952) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14430134467) (lf 8412670166292385923136) (lf 14430134467) (lf 14430134467)) (node (lf 7986733119) (lf 1130534363252768862) (lf 7986733119) (lf 7986733119))) (node (node (lf 1261056276323049480) (lf 868363) (lf 8191327237512327004198) (lf 1261056276323049480)) (node (lf 4362575901) (lf 15301640232) (lf 4362575901) (lf 4362575901)) (node (lf 52233044189259) (lf 9150548947436481200212) (lf 52233044189259) (lf 52233044189259)) (node (lf 3260711) (lf 8781397851398063046664) (lf 3260711) (lf 3260711))) (node (node (lf 88521290514576) (lf 12885426200) (lf 7969876249829001691198) (lf 88521290514576)) (node (lf 117111747322053) (lf 11543461932) (lf 117111747322053) (lf 117111747322053)) (node (lf 61029808136231) (lf 137997836943368) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539285) (lf 828750301761896460) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 548899) (lf 3506533) (lf 936849886958714892) (lf 548899)) (node (lf 8338730055520019054755) (lf 14362001432) (lf 1071967769371164742) (lf 8338730055520019054755)) (node (lf 98531217821732469624815622) (lf 100061598400566) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500738601) (lf 1130496975025029142) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 614411) (lf 10470088732) (lf 8191102050933888303130) (lf 614411)) (node (lf 59926672416811) (lf 1116978477548388380) (lf 59926672416811) (lf 59926672416811)) (node (lf 8117504253868195217548) (lf 1035937872303685690) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 991349) (lf 138000118644778) (lf 991349) (lf 991349))) (node (node (lf 14026940553) (lf 126453166161978) (lf 101166076461092) (lf 14026940553)) (node (lf 11437260579116744491030) (lf 109955995090984) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1761367) (lf 8486421118188385828936) (lf 1761367) (lf 1761367)) (node (lf 3547567) (lf 7453160220494521352200) (lf 3547567) (lf 3547567))) (node (node (lf 85837127663781805736280076) (lf 94560953106456) (lf 104465953177648) (lf 85837127663781805736280076)) (node (lf 105015575691422) (lf 900814488306401324) (lf 105015575691422) (lf 105015575691422)) (node (lf 14832803997) (lf 1026938369899003990) (lf 14832803997) (lf 14832803997)) (node (lf 3522871) (lf 972878683709308936) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597603) (lf 3506547) (lf 7010483406417541988374) (lf 1597603)) (node (lf 30239321546787) (lf 774704900767809564) (lf 30239321546787) (lf 30239321546787)) (node (lf 44535120437257) (lf 7822320307239519846454) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742797) (lf 1130511268944838682) (lf 7315742797) (lf 7315742797))) (node (node (lf 95117487743109) (lf 117657073008680) (lf 738678306798600224) (lf 95117487743109)) (node (lf 1062944631225090188) (lf 8412634117704157593628) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027448523) (lf 1026938369496236090) (lf 14027448523) (lf 14027448523)) (node (lf 16577781975) (lf 138003608961118) (lf 16577781975) (lf 16577781975))) (node (node (lf 1745043) (lf 13691314252) (lf 8191120071929467584550) (lf 1745043)) (node (lf 135802505322647) (lf 105560230330408) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108007568621101266) (lf 136352864600136) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3244303) (lf 828750301493461000) (lf 3244303) (lf 3244303))) (node (node (lf 2080595991) (lf 963864884028997656) (lf 882809992917844030) (lf 2080595991)) (node (lf 140750441873568) (lf 8412580083304722071596) (lf 140750441873568) (lf 140750441873568)) (node (lf 7181475939) (lf 1035953265735155812) (lf 7181475939) (lf 7181475939)) (node (lf 3522881) (lf 882780300735184904) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1351813) (lf 3473789) (lf 7453250300183650320406) (lf 1351813)) (node (lf 26940786663461) (lf 7084324429206577840156) (lf 26940786663461) (lf 26940786663461)) (node (lf 118761216090248) (lf 9150539923744552026166) (lf 118761216090248) (lf 118761216090248)) (node (lf 7449927727) (lf 1130525562998865952) (lf 7449927727) (lf 7449927727))) (node (node (lf 647215) (lf 11543830572) (lf 882793492593016864) (lf 647215)) (node (lf 16040452263) (lf 1116978477548650524) (lf 16040452263) (lf 16040452263)) (node (lf 114912724066449) (lf 7822320312737077985344) (lf 114912724066449) (lf 114912724066449)) (node (lf 893021) (lf 138003608223814) (lf 893021) (lf 893021))) (node (node (lf 84023517546408279781031942) (lf 737291) (lf 855775193363628070) (lf 84023517546408279781031942)) (node (lf 34638576115739) (lf 14227767336) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526426767385) (lf 1035940071327088716) (lf 66526426767385) (lf 66526426767385)) (node (lf 3375389) (lf 738665112659066888) (lf 3375389) (lf 3375389))) (node (node (lf 8191210140627843104918) (lf 116553870163992) (lf 130854232637510) (lf 8191210140627843104918)) (node (lf 55531042054213) (lf 8486421102795223040044) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076773038304034852) (lf 1130493675550572552) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3342667) (lf 1071931485487693832) (lf 3342667) (lf 3342667)))) (node (node (node (lf 79790579942186610048679940) (lf 9328607256) (lf 972859988790263830) (lf 79790579942186610048679940)) (node (lf 32438747488291) (lf 7896026204447548293148) (lf 32438747488291) (lf 32438747488291)) (node (lf 1679437) (lf 1026920777712959542) (lf 1679437) (lf 1679437)) (node (lf 974899) (lf 138001058676774) (lf 974899) (lf 974899))) (node (node (lf 7600842271574581133446) (lf 1026920777309929483) (lf 828753601907441700) (lf 7600842271574581133446)) (node (lf 3691405331) (lf 1026915279751708712) (lf 3691405331) (lf 3691405331)) (node (lf 51132995625029) (lf 117660629778496) (lf 51132995625029) (lf 51132995625029)) (node (lf 210014640521278) (lf 6272523563778688778248) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 50029859659795) (lf 16644137080) (lf 972870983906361386) (lf 50029859659795)) (node (lf 35738356244527) (lf 1035953265466703912) (lf 35738356244527) (lf 35738356244527)) (node (lf 52232909905995) (lf 116555346821204) (lf 52232909905995) (lf 52232909905995)) (node (lf 3522857) (lf 765686708141637640) (lf 3522857) (lf 3522857))) (node (node (lf 105563922071696) (lf 1116998268757737496) (lf 999903577189695550) (lf 105563922071696)) (node (lf 117111478853765) (lf 1116987273641672748) (lf 117111478853765) (lf 117111478853765)) (node (lf 108203214782563847118569510) (lf 1130491476795719692) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3178841) (lf 7010501415318493364236) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1204357) (lf 3424615) (lf 855760901994168332) (lf 1204357)) (node (lf 55528357437477) (lf 737304) (lf 118754235842630) (lf 55528357437477)) (node (lf 44535120453701) (lf 100062672142390) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030211084331) (lf 137998776188950) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1663115) (lf 85771235967004) (lf 882806692369694746) (lf 1663115)) (node (lf 26941055082509) (lf 864776896402423836) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898083468) (lf 13690830906) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 991351) (lf 138001863180336) (lf 991351) (lf 991351))) (node (node (lf 3422773267) (lf 136348770959418) (lf 7969849213937586257956) (lf 3422773267)) (node (lf 11437512784544503480342) (lf 475176) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 48934106488855) (lf 8486457146985404858440) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227913) (lf 675614717875765256) (lf 3227913) (lf 3227913))) (node (node (lf 88521223397517) (lf 109955994943512) (lf 12348882992) (lf 88521223397517)) (node (lf 35738221944865) (lf 94564040261676) (lf 35738221944865) (lf 35738221944865)) (node (lf 6376087639) (lf 868442) (lf 6376087639) (lf 6376087639)) (node (lf 3473723) (lf 855758700689211400) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483101701) (lf 3408249) (lf 6272631657866327261206) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 900805692213231644) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333810761) (lf 900819988146356278) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315497005) (lf 1130525562596212762) (lf 7315497005) (lf 7315497005))) (node (node (lf 95118293049477) (lf 1138728) (lf 747685506053357600) (lf 95118293049477)) (node (lf 3288719399) (lf 954848888949997596) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 126450683035706) (lf 16040714443) (lf 16040714443)) (node (lf 2039929) (lf 1130514569895690302) (lf 2039929) (lf 2039929))) (node (node (lf 1745029) (lf 1117004867103031372) (lf 972868784883105830) (lf 1745029)) (node (lf 9076653869361651925142) (lf 109957203165224) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568621101206) (lf 9150620998433449492552) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3162391) (lf 7674566185375712411656) (lf 3162391) (lf 3162391))) (node (node (lf 6375596055) (lf 1035922479140667416) (lf 999903583229689918) (lf 6375596055)) (node (lf 5570601027) (lf 7527172396562072010796) (lf 5570601027) (lf 5570601027)) (node (lf 15369789635) (lf 137998105485324) (lf 15369789635) (lf 15369789635)) (node (lf 3227973) (lf 999873890375745544) (lf 3227973) (lf 3227973)))) (node (node (node (lf 73735) (lf 3383707) (lf 101165136658454) (lf 73735)) (node (lf 57727649128487) (lf 7895981168451274506268) (lf 57727649128487) (lf 57727649128487)) (node (lf 58829040083011) (lf 8486466144289054965814) (lf 58829040083011) (lf 58829040083011)) (node (lf 16040960209) (lf 1130496975964553252) (lf 16040960209) (lf 16040960209))) (node (node (lf 1302673) (lf 94567328989228) (lf 936836688792567840) (lf 1302673)) (node (lf 35737416622121) (lf 136349911810076) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728595) (lf 9150485886046581620800) (lf 1728595) (lf 1728595)) (node (lf 2105595) (lf 1130525565817438282) (lf 2105595) (lf 2105595))) (node (node (lf 963857191810515078) (lf 136348770959450) (lf 855775195645329446) (lf 963857191810515078)) (node (lf 11584834534455804051482) (lf 117653784674344) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 136903762043081) (lf 13691076684) (lf 136903762043081) (lf 136903762043081)) (node (lf 3244321) (lf 828753600028393480) (lf 3244321) (lf 3244321))) (node (node (lf 35736342732825) (lf 125351036928024) (lf 999913478834339920) (lf 35736342732825)) (node (lf 97926681079912863791333380) (lf 954857685043019820) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 129757741858980) (lf 138001058430984) (lf 129757741858980) (lf 129757741858980)) (node (lf 3260753) (lf 675616913140924428) (lf 3260753) (lf 3260753)))) (node (node (node (lf 79791760605869320014209030) (lf 117656804573208) (lf 972859989864153110) (lf 79791760605869320014209030)) (node (lf 90068884478223274941366282) (lf 8486322014807327686684) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 954868679756480570) (lf 42336231399437) (lf 42336231399437)) (node (lf 13651122103079349665842) (lf 1130517866820010022) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 3288473613) (lf 100064887128118) (lf 747687705076613156) (lf 3288473613)) (node (lf 1466531) (lf 100059450884136) (lf 1466531) (lf 1466531)) (node (lf 12544308436063486623812) (lf 1035933474257322048) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3162371) (lf 7453115184498247565320) (lf 3162371) (lf 3162371))) (node (node (lf 85232590831888008332066826) (lf 1117019160754192486) (lf 972878685991010346) (lf 85232590831888008332066826)) (node (lf 34638576148527) (lf 1117019159478976552) (lf 34638576148527) (lf 34638576148527)) (node (lf 12765570287955625001034) (lf 14227947604) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3309867) (lf 765686710423339016) (lf 3309867) (lf 3309867))) (node (node (lf 2886000675) (lf 109958276907032) (lf 972881980096708670) (lf 2886000675)) (node (lf 125908377182341) (lf 136350985551916) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720846502) (lf 137998104920076) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3473755) (lf 747674510937079820) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 286725) (lf 3277151) (lf 765688909446594572) (lf 286725)) (node (lf 12013838499) (lf 1035940071326973976) (lf 7969930296323065118788) (lf 12013838499)) (node (lf 8412670172895966150788) (lf 9150620983040286703660) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500755045) (lf 1130525561656688652) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 109960357789828) (lf 126452897726488) (lf 6272631660065350516762) (lf 109960357789828)) (node (lf 95669055742090) (lf 954848888547131420) (lf 95669055742090) (lf 95669055742090)) (node (lf 130305886871749) (lf 1035933474257109050) (lf 130305886871749) (lf 130305886871749)) (node (lf 2056419) (lf 138000118186026) (lf 2056419) (lf 2056419))) (node (node (lf 3288604689) (lf 116557561364538) (lf 765702103586127908) (lf 3288604689)) (node (lf 1466533) (lf 100061598367784) (lf 1466533) (lf 1466533)) (node (lf 14832804051) (lf 136352327729216) (lf 14832804051) (lf 14832804051)) (node (lf 3260675) (lf 6124994647185017716744) (lf 3260675) (lf 3260675))) (node (node (lf 85772310036618) (lf 900805692213133336) (lf 7674701312056231444522) (lf 85772310036618)) (node (lf 106115691372719) (lf 7527091331768779194412) (lf 106115691372719) (lf 106115691372719)) (node (lf 6241869901) (lf 14362034262) (lf 6241869901) (lf 6241869901)) (node (lf 3211569) (lf 74773770403848) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335431) (lf 3441003) (lf 936825695286984716) (lf 1335431)) (node (lf 15369281699) (lf 15301640216) (lf 972888577166475338) (lf 15369281699)) (node (lf 57729796874311) (lf 7896071254737473241142) (lf 57729796874311) (lf 57729796874311)) (node (lf 13355938164705535475786) (lf 1130491477735243802) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 42333143932933) (lf 100064886702120) (lf 936833391868379162) (lf 42333143932933)) (node (lf 90673421238057828838834188) (lf 9150449837458353291292) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7449747535) (lf 963886874261880890) (lf 7449747535) (lf 7449747535)) (node (lf 974935) (lf 138003608223792) (lf 974935) (lf 974935))) (node (node (lf 1728659) (lf 12885426187) (lf 8191327236412815376420) (lf 1728659)) (node (lf 101717107859607) (lf 900825483422728232) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151126) (lf 963880278534307912) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195149) (lf 7010456377123196321800) (lf 3195149) (lf 3195149))) (node (node (lf 14832345229) (lf 125351036780568) (lf 104460584468528) (lf 14832345229)) (node (lf 141300197744825) (lf 1116987273641410604) (lf 141300197744825) (lf 141300197744825)) (node (lf 122609909481630) (lf 126450951569498) (lf 122609909481630) (lf 122609909481630)) (node (lf 3309887) (lf 855758702970912776) (lf 3309887) (lf 3309887)))) (node (node (node (lf 9463472261) (lf 3539321) (lf 828753600967917590) (lf 9463472261)) (node (lf 127005875298467) (lf 10469310492) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912455598217) (lf 8412634131997808754742) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676909) (lf 1130496975696117792) (lf 15906676909) (lf 15906676909))) (node (node (lf 7526974222789667537028) (lf 819749693805658123) (lf 101165807747104) (lf 7526974222789667537028)) (node (lf 4228243495) (lf 9150539909450900865052) (lf 4228243495) (lf 4228243495)) (node (lf 12396576851988690042896) (lf 868410) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 136905775325369) (lf 1130534361105285182) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 47830836387863) (lf 117657073041494) (lf 909828290939273254) (lf 47830836387863)) (node (lf 16711622839) (lf 1117002666804314152) (lf 16711622839) (lf 16711622839)) (node (lf 48934106603545) (lf 8486457149184428113996) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326231) (lf 738665108900970504) (lf 3326231) (lf 3326231))) (node (node (lf 14966595743) (lf 900819985864507416) (lf 972885284000301124) (lf 14966595743)) (node (lf 14161633475) (lf 8486403088396713525292) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 138001460928574) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 909801898499457032) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1237127) (lf 3539327) (lf 855766397270605846) (lf 1237127)) (node (lf 57727649128457) (lf 774704904928591900) (lf 57727649128457) (lf 57727649128457)) (node (lf 99740291179273090748661770) (lf 1035927976699183158) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140753462198480) (lf 1130514568150859812) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 1695883) (lf 918834384642424843) (lf 8191327234213792120864) (lf 1695883)) (node (lf 11215841098488869093392) (lf 864785690750451752) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430150867) (lf 918839884214009920) (lf 14430150867) (lf 14430150867)) (node (lf 1941725) (lf 1130534362313244752) (lf 1941725) (lf 1941725))) (node (node (lf 48930482233367) (lf 15436177510) (lf 999890383050162214) (lf 48930482233367)) (node (lf 4094124077) (lf 125351037190184) (lf 4094124077) (lf 4094124077)) (node (lf 1117012018962530504) (lf 1035940071595622476) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3162407) (lf 7969741112153366380552) (lf 3162407) (lf 3162407))) (node (node (lf 106113677910173) (lf 954868679756480536) (lf 130854232637544) (lf 106113677910173)) (node (lf 117111747289283) (lf 963864884297777196) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616135) (lf 1130517864806744072) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424597) (lf 6125012663782550487052) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548875) (lf 3391845) (lf 855785093665898508) (lf 548875)) (node (lf 15235080355) (lf 1035944469373550616) (lf 1071964470836527172) (lf 15235080355)) (node (lf 56630687899719) (lf 918834384642457654) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500754985) (lf 1130491477466808342) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 106507) (lf 85771235573788) (lf 7010510430214329516058) (lf 106507)) (node (lf 26941055131685) (lf 1026906483658801180) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724033677) (lf 963880277192015930) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859763) (lf 1130514568553513002) (lf 1859763) (lf 1859763))) (node (node (lf 10805715085) (lf 1138746) (lf 90166933192740) (lf 10805715085)) (node (lf 34638307680295) (lf 100062672109608) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368581) (lf 918844281186779208) (lf 14564368581) (lf 14564368581)) (node (lf 3350935) (lf 7010438362724686807048) (lf 3350935) (lf 3350935))) (node (node (lf 51129505521691) (lf 85767946993688) (lf 909820590197129258) (lf 51129505521691)) (node (lf 105565935550622) (lf 819749697295401004) (lf 105565935550622) (lf 105565935550622)) (node (lf 6241755165) (lf 126458199326806) (lf 6241755165) (lf 6241755165)) (node (lf 3408183) (lf 101164197134344) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597579) (lf 3359091) (lf 7010456384819777716246) (lf 1597579)) (node (lf 15369281669) (lf 1035953265466703896) (lf 15369281669) (lf 15369281669)) (node (lf 57729259986953) (lf 8486367065097252634678) (lf 57729259986953) (lf 57729259986953)) (node (lf 13355938164155175485482) (lf 137999044444186) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 81000833945388945089052676) (lf 109960223064104) (lf 828752502127362080) (lf 81000833945388945089052676)) (node (lf 95119165653132) (lf 7822338307344378200092) (lf 95119165653132) (lf 95119165653132)) (node (lf 6375989319) (lf 116555346772026) (lf 6375989319) (lf 6375989319)) (node (lf 16712130791) (lf 16845832262) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 13422878792) (lf 828755801064947750) (lf 12013756563)) (node (lf 105015642841239) (lf 12885426216) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804250415255) (lf 125357748158536) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326221) (lf 6051252706886319079432) (lf 3326221) (lf 3326221))) (node (node (lf 2214846487) (lf 900814488306286616) (lf 6979895344) (lf 2214846487)) (node (lf 140750441922744) (lf 7896071249239915102252) (lf 140750441922744) (lf 140750441922744)) (node (lf 122609909481630) (lf 15435907174) (lf 122609909481630) (lf 122609909481630)) (node (lf 3440961) (lf 7674728314962298044424) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1155205) (lf 3391869) (lf 8191102048734865047574) (lf 1155205)) (node (lf 1035927981061849222) (lf 1116978477548240924) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 972891882211803272) (lf 116560447045686) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 61030076833871) (lf 137999447277600) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 253969) (lf 900814492802809900) (lf 101165808025632) (lf 253969)) (node (lf 12819226795) (lf 1026906483659063324) (lf 12819226795) (lf 12819226795)) (node (lf 14027448525) (lf 1117018059967332410) (lf 14027448525) (lf 14027448525)) (node (lf 1153058410315055288) (lf 138001863475268) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 84022336846697872777953286) (lf 1035945571099918422) (lf 101166210678822) (lf 84022336846697872777953286)) (node (lf 34638710399019) (lf 1035940071326973992) (lf 34638710399019) (lf 34638710399019)) (node (lf 66526426865737) (lf 9150548943038434689100) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162395) (lf 7453223270889304653832) (lf 3162395) (lf 3162395))) (node (node (lf 12819095703) (lf 1035927976698888216) (lf 118759604551750) (lf 12819095703)) (node (lf 55531042021443) (lf 918828888023990316) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076773038304280612) (lf 1130485978969063432) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244363) (lf 8191327221019652587528) (lf 3244363) (lf 3244363)))) (node (node (node (lf 40133852274697) (lf 9060024344) (lf 7674728322658879438870) (lf 40133852274697)) (node (lf 10920940892388331913224) (lf 7379517370382741323804) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 113263389532298) (lf 12214681654) (lf 113263389532298) (lf 113263389532298)) (node (lf 958515) (lf 1130534359360454692) (lf 958515) (lf 958515))) (node (node (lf 1433759) (lf 12214919222) (lf 1071944679627227168) (lf 1433759)) (node (lf 1466419) (lf 963864884028997672) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 8486457142587358347328) (lf 14430134419) (lf 14430134419)) (node (lf 7449862207) (lf 5534653800828964536328) (lf 7449862207) (lf 7449862207))) (node (node (lf 1269787) (lf 1138794) (lf 972868785957175334) (lf 1269787)) (node (lf 4094009373) (lf 15435874344) (lf 4094009373) (lf 4094009373)) (node (lf 52233044189211) (lf 14227816532) (lf 52233044189211) (lf 52233044189211)) (node (lf 3309863) (lf 765686706665242632) (lf 3309863) (lf 3309863))) (node (node (lf 105563922088092) (lf 1026926274868150296) (lf 882809987549134910) (lf 105563922088092)) (node (lf 125907840344261) (lf 1026915279752085548) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798918) (lf 1130534357481406472) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359063) (lf 7969714092754625363980) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539301) (lf 972878683977744396) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 1026938369496236056) (lf 972891874627551302) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 12214288438) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731139051561) (lf 137998776008726) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1155211) (lf 10469212171) (lf 765696602269892634) (lf 1155211)) (node (lf 33538124898341) (lf 7379562406379015110684) (lf 33538124898341) (lf 33538124898341)) (node (lf 8707800064226900869260) (lf 109958276907066) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958565) (lf 1130534359763107882) (lf 958565) (lf 958565))) (node (node (lf 14027071633) (lf 7114014727) (lf 7231979450987862016036) (lf 14027071633)) (node (lf 11437512784544503578662) (lf 112155286781992) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48934106587207) (lf 9150503904843137646664) (lf 48934106587207) (lf 48934106587207)) (node (lf 3383707) (lf 7674521149379438624776) (lf 3383707) (lf 3383707))) (node (node (lf 10478164998020038606860) (lf 100059182333976) (lf 107764488110128) (lf 10478164998020038606860)) (node (lf 1581121) (lf 918828887084318764) (lf 1581121) (lf 1581121)) (node (lf 14832738461) (lf 9150611998930776129622) (lf 14832738461) (lf 14832738461)) (node (lf 3359035) (lf 999900281473581064) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7158066364012550996100) (lf 3539315) (lf 8191075027137100775446) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 819740897712603164) (lf 30239724216359) (lf 30239724216359)) (node (lf 57730333745221) (lf 7896107283534492270646) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315742765) (lf 137999044624410) (lf 7315742765) (lf 7315742765))) (node (node (lf 95118293082253) (lf 9328869416) (lf 747685502295261216) (lf 95118293082253)) (node (lf 129753983254668) (lf 8486421093999130017820) (lf 129753983254668) (lf 129753983254668)) (node (lf 14966989007) (lf 1117010363385823290) (lf 14966989007) (lf 14966989007)) (node (lf 16577781943) (lf 16845832296) (lf 16577781943) (lf 16577781943))) (node (node (lf 1286277) (lf 13691347020) (lf 765703203097755686) (lf 1286277)) (node (lf 135801968320663) (lf 918844280247222312) (lf 135801968320663) (lf 135801968320663)) (node (lf 999917878962176150) (lf 8486529204579442917448) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3260687) (lf 7010483398720960593928) (lf 3260687) (lf 3260687))) (node (node (lf 4228112411) (lf 94564040146968) (lf 104465953243198) (lf 4228112411)) (node (lf 1597507) (lf 8486367059599694495788) (lf 1597507) (lf 1597507)) (node (lf 6778806307) (lf 9150621013826612281444) (lf 6778806307) (lf 6778806307)) (node (lf 3547567) (lf 8781532959386884407304) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1613957) (lf 3506557) (lf 855766396733620246) (lf 1613957)) (node (lf 22542605918217) (lf 7379472334386467536924) (lf 22542605918217) (lf 22542605918217)) (node (lf 972891882211803272) (lf 963870381855916086) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16040911055) (lf 137999447556128) (lf 16040911055) (lf 16040911055))) (node (node (lf 81605370723245044590002182) (lf 11543085067) (lf 7969876233336327274528) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 125354795368476) (lf 16040583343) (lf 16040583343)) (node (lf 14027432081) (lf 109964048269376) (lf 14027432081) (lf 14027432081)) (node (lf 892989) (lf 16845176902) (lf 892989) (lf 892989))) (node (node (lf 118209782145171) (lf 1138778) (lf 7453340380972290916390) (lf 118209782145171)) (node (lf 34638576050203) (lf 1026937269984591912) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691760790363645214744) (lf 112157300310092) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3391773) (lf 8781388844198808289288) (lf 3391773) (lf 3391773))) (node (node (lf 1318945) (lf 117653516009496) (lf 972888582535184458) (lf 1318945)) (node (lf 55531042086981) (lf 918828889097732140) (lf 55531042086981) (lf 55531042086981)) (node (lf 125909316706469) (lf 1130494775062216712) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178833) (lf 6051207673089068548108) (lf 3178833) (lf 3178833)))) (node (node (node (lf 79791760533807327459983364) (lf 105557411430407) (lf 999881586957139990) (lf 79791760533807327459983364)) (node (lf 58827831894059) (lf 819740900128636956) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535388921925) (lf 9150611981338590085174) (lf 44535388921925) (lf 44535388921925)) (node (lf 811091) (lf 1130507971215212582) (lf 811091) (lf 811091))) (node (node (lf 1187857) (lf 1026920779927552054) (lf 7010510435711887654948) (lf 1187857)) (node (lf 3959840803) (lf 1035922479140667432) (lf 3959840803) (lf 3959840803)) (node (lf 51133264076869) (lf 9150548936441364922432) (lf 51133264076869) (lf 51133264076869)) (node (lf 2105593) (lf 630578717843881992) (lf 2105593) (lf 2105593))) (node (node (lf 50031738740763) (lf 125353654567012) (lf 93465468076074) (lf 50031738740763)) (node (lf 4362592315) (lf 125351439925288) (lf 4362592315) (lf 4362592315)) (node (lf 52232909905947) (lf 1117009263874228308) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195179) (lf 7453250292487068925960) (lf 3195179) (lf 3195179))) (node (node (lf 1335331) (lf 918844280247222296) (lf 104460584534078) (lf 1335331)) (node (lf 125907571875973) (lf 125355869110316) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143526567) (lf 1130493675819008012) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359067) (lf 7969732107153134878732) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 7969876222341210996748) (lf 1335429)) (node (lf 10773096719422698307588) (lf 125351037190168) (lf 122052770775110) (lf 10773096719422698307588)) (node (lf 48933166964805) (lf 1116992771199549494) (lf 48933166964805) (lf 48933166964805)) (node (lf 59930564976683) (lf 1130514567211335702) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1155085) (lf 1116978478823964700) (lf 101165405372442) (lf 1155085)) (node (lf 33538393350157) (lf 105563585773596) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695823) (lf 1026932871938015290) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 16844898352) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570256915) (lf 900825487650652224) (lf 855774096133701668) (lf 5570256915)) (node (lf 101717107957911) (lf 125351036928040) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232641470535) (lf 954873079279550536) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260681) (lf 8781325793804024987656) (lf 3260681) (lf 3260681))) (node (node (lf 10537361549) (lf 112155286634520) (lf 882809985133166640) (lf 10537361549)) (node (lf 1441187619047702576) (lf 11543199788) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6376087631) (lf 16643981402) (lf 6376087631) (lf 6376087631)) (node (lf 3506491) (lf 7453340364479616499720) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630585349) (lf 3424633) (lf 738672805482364950) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 918820090991149084) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933703852041) (lf 9150485880549023481910) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941733) (lf 137999044902938) (lf 1941733) (lf 1941733))) (node (node (lf 112710479093893) (lf 125353654517800) (lf 972865486348222496) (lf 112710479093893)) (node (lf 4228259887) (lf 116558702215196) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 7114276922) (lf 16040845519) (lf 16040845519)) (node (lf 13872496543863466164312) (lf 1130517868430622782) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 116558702723204) (lf 14228185172) (lf 91266444820518) (lf 116558702723204)) (node (lf 9076626847213796245654) (lf 13422362664) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568553951382) (lf 1117002666804592712) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3211543) (lf 8191075019440519381000) (lf 3211543) (lf 3211543))) (node (node (lf 6375858207) (lf 94565113888792) (lf 104465953521726) (lf 6375858207)) (node (lf 5033746499) (lf 7822320301741961707564) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 137999447662624) (lf 15369789603) (lf 15369789603)) (node (lf 3162439) (lf 74773770584072) (lf 3162439) (lf 3162439)))) (node (node (node (lf 188423) (lf 3408255) (lf 972878684648833046) (lf 188423)) (node (lf 57727112241161) (lf 774704903854850076) (lf 57727112241161) (lf 57727112241161)) (node (lf 58829979623499) (lf 963870382929657910) (lf 58829979623499) (lf 58829979623499)) (node (lf 17248936145) (lf 137999715532836) (lf 17248936145) (lf 17248936145))) (node (node (lf 1433745) (lf 1116987274916986924) (lf 972865486348402720) (lf 1433745)) (node (lf 35737416605737) (lf 1026906484061798428) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839167571) (lf 918839883140268096) (lf 5839167571) (lf 5839167571)) (node (lf 2056429) (lf 138002266128458) (lf 2056429) (lf 2056429))) (node (node (lf 963870385950048390) (lf 15301927012) (lf 7969876236634862157862) (lf 963870385950048390)) (node (lf 11584834534455803985946) (lf 14362001448) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 136903762026697) (lf 136353133035596) (lf 136903762026697) (lf 136903762026697)) (node (lf 3277089) (lf 7010510420318724866056) (lf 3277089) (lf 3277089))) (node (node (lf 87045020344130017658339344) (lf 7114014744) (lf 114361558171728) (lf 87045020344130017658339344)) (node (lf 97926681115941660810297348) (lf 116559775957036) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 125909249589412) (lf 1130507969201946632) (lf 125909249589412) (lf 125909249589412)) (node (lf 3342673) (lf 7231799293808627335180) (lf 3342673) (lf 3342673)))) (node (node (node (lf 110510650499205) (lf 1105944) (lf 999881587628425238) (lf 110510650499205)) (node (lf 90068884532267570048622602) (lf 9150404801462079504412) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388872717) (lf 963875879145439290) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056439) (lf 1130525563401519142) (lf 2056439) (lf 2056439))) (node (node (lf 5435957261) (lf 1116992772475125814) (lf 765702099828031524) (lf 5435957261)) (node (lf 1466515) (lf 864791188308672552) (lf 1466515) (lf 1466515)) (node (lf 12544308438262509879364) (lf 105560230543424) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3187075) (lf 7969624018563054534664) (lf 3187075) (lf 3187075))) (node (node (lf 85232590957989897477251082) (lf 136348770959466) (lf 101166479114282) (lf 85232590957989897477251082)) (node (lf 4228341815) (lf 136347495776296) (lf 4228341815) (lf 4228341815)) (node (lf 12765570287955625000986) (lf 136353669906516) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3391789) (lf 101164196954120) (lf 3391789) (lf 3391789))) (node (node (lf 3422904355) (lf 1117002666804314136) (lf 936856480001867844) (lf 3422904355)) (node (lf 8412670172896167502018) (lf 8486529189186280128556) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130857387704486) (lf 1130507969470382092) (lf 130857387704486) (lf 130857387704486)) (node (lf 3490139) (lf 828755799320117260) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p37625 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ed423a803b015d4f3e0fe85ed04854d9606b936525f94f3641c876aa797095412d8dd4a7930a741498e5ca78f1d749e2c8390e394f0e03381cf06464c4a984c0f70206375c0329308a783043404053bf80be035c9b38154a613040c07e8dd7261237e29dec85d0f2d4eee08b81f2a773040c07e8de7261a37329dbc0f107294ed604e846f1c02121476953b3820e040c6e953b1835e06d47134df7851e37da941c04925054ebe345867f038a4c5c19f8394a75b212c39352f7a5ee0b9a9d5c30d25f94ea671585ed1c6d492633e86db249220ba9d3d3a30de94e9634a92c527471b6c924885aa61f173c33e930f10194e86088805101894e7e4258776a6cb4d943b5539d80c24e0a9cdce7b1bca4e0c081928ca73306b40c680d7015e4e5e39888490e494e5602980c8a727025c02380c48107019c0248082a61b12d4986470f895a12c4768470b8f92035c387873a8dff1d9c3b786ff0e161c643e39352a7231cd406b470581ae1cc439a86ff0e0a1c643e19353a6a601e29c7c0d708261cd49c4c8390f8509060e792fb07220e541cb830d05d61e1437f87310ece035c1209388a71b1dbc40487c6a71701840318e78a71305dc7155387897616ba9c2c1f705154e0e0fe823ca7033a7c2f683bf08314c3604b930ca6ff0efc2928418a6fb4cdc724537b89623a7a9bcc11902364c54716537780ea00140a753758216129c9ae5373815a0b94393884b0f0d4dc60248080a6df027425a80f4a6db1b840d48dfb1cba38b47238e8f1d260a740c6857914bd4dae9b380d6a6c74d8c06b536990721d029b3c74126cb20e439a53638e6e49f40a7535fa6be37729b0c6870cfe17ea9afc2671d6d4d7606b873905d24d6e385878aa6b3495c3335357a6aa38f40de8e0ca6ab06d40dc8e20a6a7002420953518122024c7164de78216040c6f352f3812e0684979534f90921cf29a6c05f007a04040b292f580ea035c97a8718a69714940aa534985a601a4190824aa68f20ac3a952db8dba037408792daa68b4c9c3ad534386420e329a0c30d072e4cd299fc53502b94cf615e806101ae4be439a83970e0a0e343b5830d04754cee0da814ea6730b4c19f5337833a061299ac2e5251608ea999c84b0ea14cc636f932f85660adc04d82cf26554cb615b932b840a0a2a994c4bb0b554c9e42487bea64b128c03181b92647035c39893218dfe1f5c262531f8ea24c764258732a5bb1b7496e531ba5ea1d6a0c2c09903094c66345867f00ce01a419f92eea62f07141d28390a62b072c96a53138242056a988c14f00ea1cf44248718a61f2174417530381364c0a986c48508dd49de04e9276a6171c2c3b75309808e0202412c85110494c1e191815aa60b1dbc06b870b0e714c0e1678286a603066c0c252ff8892021a97dc09925f54bf60fe823aa5f704a40c452f985ca4bde06b878525eb212439852f3809e0312978c4af1db14bbe07480eb07294bb636f86dd0cc54bae06e92e981be0e52973c06905a64b96101824a810f019404352e386961b32970c3470d994b7e03482d30406093296ec0df25b70ed41c852d98d3a1bcc91d86bea4a7013492952d78226020296ac099031148fe34e923e871f03cc2d5438d871e03bc1c652d385ae196c968c0f107214b3e1f687958b26144a38ac7150f294b362ad86cea59708341078692a53b165c94e52c984660c5a389c55f0d951b0e27d87eb0d861c4c42252c78f560e8205cc0b90939064e0b981928e2f20ec38b885b258b1a7437a52a3a5461e5a961c6b30dee0d1c36752c18d661be41a486cea57f1ecc1d052bd8dee1b2a95dc207006d4ae638b87aaa56f1eac38b885b25654ad6102805104614ace35486f4a5630e8418c92af8f561e3642e878ca55b1a5436152ab82920c62954c597254f19043744833906619f23f3c8410fcd1d2e389874aa54b015411847ff8ffe202c3cf47f790ba1fda951c85d10751c46388879106311fbe42e87eea5431a4c01880330b894a7e10982d105094a760f480b903514a6e0a48526a5331a1c92652978bb61b9c28952958d520dec18b5293803a00cc200501fa03e0a748d452918dca07bc0f6928f838a0eba7e4d28f1f92109c7dd528fa50a3f342158fb8a51b0b9c945c76710921e12944c0dd01c216aa943c0e101e207b2942c43d084a3efa941c0650226020a940c009000a000425184250a3a10440a8927f8f8a49f64158742a4f7039c0768036a4f31b6c408884110a5081e10382090d2549de25d8472a4eb1ac42d25273897e03d2938c12709e149be340868d0a7149b625b926b838e169a934c6af0da1499e089926580ca0202931d25724b107d6090813e83df07d406e81eea4c303bc0f8525f898a49763df925b90921f5a29ec53d0d0614da92ccde50af237aa2d4c1c703d911ae04e83c108d516962d480f10b49495e0e39255896e16aa929c065022a111c041446b890612d423552518db60e7c42788510f59493e1178227006d49362cb86e8a497161c22f86350afa1b6c3fb924990ba2132923c6950d82173c922c83d101f214440752438db61e044168854a483161c22f8580a47f1b0491ec6f3247720ec91cc85d10b548de34a86a10a9a1b0a91ac68d0d0618042fd82d5049548ce34a86a30d8513ae27484eb006d48c61788373245f0d941ad4269847209a235fc6950d7d) (ReplayFast.packedGroup 6 0x48c6fa8187011e062c988876f10121cb2988c0ef01c64bf411d93851c8d1d1602e874510121dbc11d8011000e4c423a2c05d0e421d149bb5451a5ba37d2978c4b325e15116300865a8e7b1db40e581c10356038c02e92f31c9a04040b280750e321c7442488390e7a1d74a22544f86ee3052a26c75f0e8606ac071805d02ca51160a78119030e062c0f049018356038c02e8165029e077c08c94448edb072c48083110eda097c762531b81ae4c6c0f249018382072c97d805d0dba383c70d8101058e0ecc327825b0736512c1bf8900a8974bec0e08e0f0396386c1cd81cd1c42511c0d5944981ae1cc4424878505d5511e2578e1c8edb07040e5805d06224bcc726810102ca01d438c871b1092212c39887270eda0af474d54458316061a9e8c4ab01ad1db60e581c11c9a04040e68ec3035603c4071805d25ba048c6ff8187011e062c06b84ab094a12bc9e88ebc8c9f3a6c1888e1684870b0c0fe80930e6e1db406b82430bca193c32d92f11dd9510e6188c88a63b005c06b931d0e01510639c827b0efb20243be543f9cbe3a1c995c09b265550f603381d10a5a0572a1dc4731d411ef641c87bca8731cec20b87c98f521f229cbd39701ad50de39980d6a63f0d5c06b931f02f5496e25280d70992496c3985337820203e472293371bf14ec60d58185276150d674383571d3550ce04d9402a8630b54331542fa78e077a9a4c203269150b602e80f9015a01dca15d3c50e5150a608d814ea84f0d5c13d5425812609ea9fdd3fb01ad4fce34a93f2a847195c9b0530181324c02a10c36b05be0e8aa0fc365283b0ddc1cf5405a7f20264a02930183824c02a08c6df056d1cb639c872d01ae129425584af27a23942a02d2c7280a0d14a08541b837a06ec962835d10be1e664288798a833017408081af03be053ca0bd3690eb95056415877aa827048c96a5411a7f24bec963868b0cfe4f6419e5405a7f24bec963868b0cfe501419e833f03960b4c1c85405a7f22dc451592fb280a39240b28e16a80b0984a02940f8612390aa02c165061238429fcd2c716e21b7471793f91c4e4f546e8825b1c6238ac19083271c660ecc706816528094fe69fc8dd1281b019496bc04925ad502e3ef87a90e5d4fe69fc8e3ea8131df4404872ca7f32dc413293f91c61501e41f87aea80b277c1bb89f2a807082c166828a8e13202438454018dde38929ffc6c127fb1b6c41e8851109d1dce4168772a7f720ac39b53f9861238a29fbc0dd01d24dc2963ccc7258e0dfc63746c38d2a13842a985850d854fce34e86c0a58f4b1c1848b7127e64f647148e2f27eb098c71f53f396e238cc73180990246061c96a813701d203740408ddf27d3099476247f990a21fe2963d3e91d591e5e946879710ba4b1a41fc841107d219639c80d68fe71fcc40588648fcb21443f253e9a7b238c2618c39718624fa29f8cba506ee2ee29f7cc3119114fb672093eb8dde38f2618c37f06ee30c295cc39f25721e5a9f4c37b18394f9e97e837b05d54f8e04c93e2a7cb072c1ca53e385120a1c01880ef25a94cde0e09336a7bf181c9235357a4b20ed297dc1c925f54b7604c92dca5e7026401d8dff25bb048c0cf8186a51b0bc41bf835ca4b3043c9794eb3891e0322757ce2d0c4638e2120c24125d9398606e811325b909069468eb3048239d412a825b1cc23774450c04b26d9168692c8dd084834c0c757867f0d160b5c1ca928d1d660cfc97d935127921b741c883b5072e4c645728af1114622842d0865b01ea179407b81e9048228d42d5859f02e638f22d0c49f097a12e425f85a125f2042c7718edb0af238ea2d0c1770b4238f2759c2d71d5e0e441ca928d26324c0c19993df0cb6093424f84b9097e00c498a935126ae0e541998391072e386402f8e891d660aec085935ca7bf1b741da93e127be4d7c32b93e297eb2fd42ce8beaa7c7044c07a801b26d94f8636e86df24ae19aa9efcaf10cfe1a2429f93df15dd3abe94693030cfe1b7434481ab0396073c0e981c526a20ed41c6853f061a4f847578eb527c62bc42ce8aeea7c712bc16e82e31c3238c4292811b277d4f865d88baf27bf167475a53d7897203d29e4c2bb057a39c29bcc4bf0b554d2e02f8e931d1a4de40de934aa6130efc00b52ef80be376474a8e8d02ca10bc03e528da51a2bcc977832127aa375c13083091cb54bbe94692ed15e64f2416b931727ba4ec4981935125de0e341ca839703a64f5c7098e71261239fc02f82bb26ba39e62578e78a7af092c00f820326da4f5c6f682611cd94f760e7832307294f2697682d703964f229edc10d27254f660919314a7af098c13383091ba94a3694693d580924db6032933d8dba1b7c04081150cd54a369ea92ed05ae4c5c98193b326da007498a9351260e4cf4946805527954db69b693d7260f019c0e79306a7af4c0c9b6931526a24bb416b931727664f5499e928d27370c249e5533d9bb2391c70a825b02ca2652946c2d7057a01840fe933d093e196c2f2928d27054db697682d7262e4ecc9ea82bd04660184981802b00664f5c06e80f103a6196c23985e50262072c062935106124f2c9b68af115f24bdc230939aa7af4bb416b93c8a7ab4bb416b81ab27934f541ca53b1a76238340d68e0e9bef4f246fb8dfaa7ab0d141c853d381360b3c143828b051a07dc99e53d188de)) (q (ReplayFast.packedGroup 6 0x5134746866b1da23b5c237930d08d64ed426981a905663b240c682930876295a3a0c6dd0dbe198c2cd81d701a21d14a19935103560174471874103aa3a2406b876d0e6221243c293111d5a39b61938e6c9d13500415f8e8a8edb035c97b873110921e149888e8b051e398a3a0c1d70b361d1447180d128664d440d5805d0e824d0c1cb876d057651223b6c74526860e5c0e79433035601ac70a816503ca4bba3a0c7450b36073c0eb88e328661b741da838d061a1d0415d8e888e8303443a2943326a206ac02e80d70e621cd442488390e321f0c3a0876d02ca50a4718544fa8663a5415d80d70e6221243c2931105d63b141cb93431d6d238e3a280d100d6238c9af8e6d064e0c840ea544d895e38daa25c4af1d753b1e76382c9059639da763ce85058e3b1a189c5791d410c3e189830f2491511e982823ca87f040c70b542d86f608eaa07c28d050d4fa607880ef27c7196c9b5c6870cfe180299bc2bd01e203bc32d85e5047a4a2e94582eaa5e7071c0e98e4ca5cb2144418867c9ccb0ddc57e4e4b9c7a071c713494b86ee305a480c37b18251efe1bd944e8eb730a41bf8c808e8b03c407786870cfe511497641e58e3a20e43ae81e48e870d5c1c2473da78a1e22395c5150b4910560b2810104b60af43a243818cb63aaa121c2bd1c5d03460d580f101de038c0e581cd0382090c39e80d11cee39fc72292e51ce24f8c145828d006200d40c38473031639ec04a8381073639ca1c0c1651cca4cdc0ef875f10561cac96e80ad1bf1034639e81c1039a072c97d80f101c61b7436f9433082a0e0406884ab094a12bc7468ed71c9e3aec7698ed108de4ed4986848307660acc74f84d31d920e6c149843b17510e0633f868901263a34292853f1295034620a94330e7a07040e681cb25f606ac02e87431d16391c080838101a2035a1c0d4330cfe1a2429f8e8d0a4a0e0465940d18e7a0704a198e470202072c74580d10e621cd442488390eb61d04480839b1d0d1d0e39e81c1039606ac071805d27d21d0c0b28e4b1c9a5144162803b0246035c0c387310316212439280ad0532503a3a1d3e901a21cf40e581ab00ba1d0c00292f3029e0b149b54743a7d21054068873d039606ac07880ef01d2038c02e87bf030e00c4019811908e6053c3a1882b0e6e1f1406b82c5049a3af42f2937f1d754fa60e0872d80d61cb23dfc1c100d61cb40e59401031607040d5805d01ae1cc49f488490f7e1d6c14981e11c91500616282bb1d354fa60e081ab0e6221243ad81e128a14dde18483b08f7f03e420a80d10e7a072c0d5805d015a1ca4393883910961d04399815301ae14941628eba882b50cc068873d038207340e581ab00ba3b0c72a8e930202024c162841501ae1cc439a884910721d6c3a0890107363a9a20ad433039a3a4c049873d038239540b280f101c64e1476e84731daa00cc1e084a3030e3b34771818b007e108c9868e07285a0a4c75340d18e7a090c0e081cd039606ac07880ef01d2038c02e830d01a239fc7618e55286604040b28e9301260b147368e6b007a07ec9bb934d00ea1c6442487bf0dfa4e1476e84731daa00d41db83c104a6005c76685e50296108c20a538589523b529bbc0d1039a0c341218e7f1cda39ac1328eea81a3090c0e081cb035603c407780e300ba034499b8e771c8a39e49728e7127c60a2c1468035040a11cc72d8e7b012a39cc1cd82bf04c24be2972c2431cca39e439e81c11c8a05940e58e77266e06ac02e8093058a035c39888490e323a0c03a82671ce5399601d92dd1bf1397602e803f087601da068c73d038203c407194331cba034425584a5095e3a347688ed71c9e3b4c2378473276a0594241803300763b2474f818708760a4c0c5942c9cbb1cf40e081cb00ba39943df88490e32397401e92e51c9a04040b293e900e94b9672e803d1cca1efc424871928661cf40e0805d26ee391c080816525ca01d29bbce650f8620e439a81c1035601740358093058a1cb406b4e5d9cca1f0c41c8735061a07040e581ab00ba39b472e8e631c86024c162810101ad4d4ea198e8d1d3e393c75d82c502064c461cd82ea9cbb50cc7368e5c9ccb3994a19830d0e7a07040e581ab01e203bc07480e300ba092c0188035030e11cc0c58e511d7a3a3c080816501260b1406b873110921d6c1bd81de9ccb50cc186873d02de50140e081cb0356025473286231d16391c1658e6d1cba4d34972c2651d2939b607780e925c93996186873d01de03a402e8e6d26224d4c2f2937f25ca39929a9c0f101de03a4129865b040639ba988c09528661cf40e081cb035603c407793530cb60254a19805d0bca4dfc75d8e4f26223a329a9cec71cb23a5c988c2c5269939b607780e900ba092c12882030bca4dfc73282651dad238e13082671cd91cf697d81cd1c42511c0e58e1b0486384ca198e15058a070470781010356017404980d70e6a20e43e1873110921c6439e94010edb03c4077805d0cb6179470e8e23085e4d4a39ed2fb1c2e099c7114243a5f6072c1218e1b058e070470781010eda1a2c33f82330686017436e83b31c2e096c1cd88e32895090e0e0806b04861cb608093b31c91090e3b6816f280a07040e681ab01e203bc02e872d04b6095c724943f048620aca26472d8eda07040e681ab01e2038c02e873d058e1d140b28e5525ba) (q (ReplayFast.packedGroup 6 0x3449ee85790dc21b7c758809d097a11bc23980f507824b6c24e427580ce4e642bc817902e605dc04880d100ba12bca1c943f098612e4a2787451d7a03e401d809d08de11cc23a83b7015e1ca4393883910961c0c399801704ea035aa27c4b90d0e19fc16b83950cb60ccc300543f8dbe1b743354eb19d7a0b5c758543980ce0344a1c84b9276a3a3c745809d08de0b5ca1dc4d701e950e603380d10dc21b7ca1c809d097a11bca0284731d160f0416b93dd093a4b6c07a54399d1e3af41678eb1a7ba3ac29ccc57906ae4e6474694051da150a607a941982220adaa02c09b05a20a2c01a84bd08e54e661ab857902e605dc04880d100ba12bc9a993850986045c25c93b51d1e1cb404e846f01f200ec07a8475015e0ae49cb5385895e15e404880d10dc21b7c70c809d097a11bc2398475006a0f0424e9385021e4c9407a82d11d21386602e8e8f1db6026ca0182d1020a38629a9c4af0af2024402e9353098612e49da8e8f1c8e1cb404e846f020200ec23a9399057e3a1a9dac4b90d0e19fc04d940305a251129a9c4af0af2024437086df26a6027425e846f08e611d401a83c1093a027c9c293250e5a0b441455325812204142149324a70b0ae415f828b1d0d4d4e02e8e511d1e3b6c080809b28060b4470cc28b085239ec10282c71cce0c4e06b8257007a0ba639a93c500f1034606882e9020638bc174810306263a7a702c5791d4d37fe9a98ee08e8b3b0c75f8dff0af23862396ce931bf63a442bc930d1d1d0c4e344872d038e19fc0e1853f038a0ba40818745286650fc18994351d4e32c62928cb086271d14a1982e902060414743872d038e071407c83131d7e0d5c70243139bfa3a9c98683129c0b1cb40e182e901e250fc34481c70cfe14fc08280f901c601ac7718e051dca15e4292842f1db6323c237848908a11cb639682e88f0f1e1c745473b8e76035a9a9c6ef1db94bce71085791c3d4bbe3778ed49d67143c2b147878f0e3a5a757c50f0ad53ab602e816502a1392ea028e239d5e390270ec62308d1386e1aa8351249138462398e8e87034f143ed42e981a206ac07880ef00ba0ba471783811d3607140e781d325da392470b8ea70cb6059408d85e51d523a7c21784af0a4a054493f841687031d14a1982e91d0e034471780f101c61b8436e86df06ae0e043358ea91d3e10bc25784a91d4e3a840e3846f261a392426981a91bfa0634541438185d20e0474f48e386de4922231c2c506ae004c00a818108c60a021c0c0d10e8a50cc9a882e91d0e0b140d5805d01ae1cd441c87c301e2038c754842f0702104c1db83bf28750e0607880ef0bca179c1c047898dde3a9a174c0d10e8a50cc9a881ab01e203bc071805d0dba1b7c17492ed0cb6179433584c30f120afc70881c3038e238c06b873510721f0c70d87051dd6388c9bf85251dbe10641db84728e0b099c21787049c3703443a2943326a20afc0d5805d01ae1ccc425875101e238dc76a8e8d1c3a3b5c1ab811b04ce060497b857905264ed476848e38dba1b7c33584c30e8a50cc06880f101c6238c71b8ed51d1a3b5c25583571da211bc9da930d08d6134c14982b31d9210ec5ca48e38dba1b7c33587452866034407880e3095e12a47258e931dd63b741ab842f08de4c342698e070566238a708c789057e1b7407880ef25da1b7c3a2866b0cb6179417480d128664d440d580e31c4e391c72b8e4f06ae099c217870509523944237930d09a60acc6fa88e385262e52382c05d0e091e26976874501e203bc32d85e505d20344a1993510356017497987891c8e393472b8e4f1caa0aec0e7842f095e383c06b852528711e2617492f325da1d1407880ef0cb61794068943326a206ac02e81c3038a386c7448ec51d763b0c2178525095e1c2c20b47878dde3a4a3a0c16528311c3e3878ed909523b82174c74103ae03443a2943326a206ac02e86dd0dbe19ac174828d0f0e0aec14782931c221e240e98eeb11c6381c756930d0e323b7442493851cdb1cc406b4e118e8a38440e88e6b1cda3ad23c4c6dd03ae0ecc174878701a21e2413382df1c7e3b141ab89d08f130ba43c38293051a1b7436f87450cd60344a199351035601743c48ead1dae513c70484a9261a3b7a3c4c2e90f0e0a4c15d86dd0dbe1d1433581d701a250cc9a881ab00ba1c6438e884910721cc43c480d726a64c442548dff1c334c3475e4e1182ca38441848e189d5b0374071805d00fa397403a842f1d9200e47598e008f0f1d143a0943300d63a4c74a81d303a2099c7448e8b1c2a4c4439e92ee85d31b7436f87450cd61d04068943326a206ac02e942905664c341748e931d2a3a3474781d304ce12a474492f685d31b7436f87450cd650cca1482b3261a1d040eb80d126a206ac02e82bb0f0e074c75682e9073638dc71c84a926b91e1e3a280d128664d440d5805d11c63b5476e84a925ed0ba615d86dd0dbe1d14335943328520acc986874103ae03449a881ab00ba0ecc756839b06ae4d741748c8119121e243c384611072212c76f8ed10e3a1ddc133842f04f6001c03c54298e8a1d040eb943301a21b7412083b31d123ab41cd8ae704ce38fc3b68e949d5b01747618ec51d760744133842f1c360b9c0b2878b00fa2024390476d87360d5c5c9474183ae1d14a1980d101e2038c37086dd0dbe1d0425284ab095e) (ReplayFast.packedGroup 6 0x1c0c0823b06e60baa9a5ce931d1e38541df934b0a4a1d1c3e48410a6a74f241618e72a64b0d5c58d532189723b4a98cc0d71dd61cca96dc5ab1d8538761df8e1ca51706dc0dc8ec291c71a5491f411d88ca187c31286ed0b1e047c08e88e2a4bb1f04775c84b0f9911be04e846e9dcf017406b873110921c6403c8007288d3b7e06b873110921f5c21484a309913ac606b936702a102de05b80d11d6216aa76ac0d70e621cd442488390e321f0c03b800908213b3e343867f05725112766cebf24ae3932765c09d08e53b2698c80f49d6302dc25f8291896e0a4260ec62318390c4e76d8ee70c460c4a735ce4924ae3a8a0ffc7510eee1f340ff43138d0e19fc1898e7c9b8310d42624dbd873632222bbc0d1093e16aa13fc1b7012215da100c31111c107fe1ab82c5036e02442bd857308c6188c2338281123609fc23a863d002207ec10081ff051a1bac0bd818b06de02ac9248dbd1b8201440664e1181a24ca23c5c0d10b5505c61df809b00ba035c39a88390f8603442f68171083214542d780f3096e0a2c75181f70f15372625b85ae99a312a42518e8f276a3b6a3bcc2bf058e39ca396c6dd0dbe0b4413a866a8aef046c18893be862718142f68cd085231b7436f866682f300ec05840b7816e4bb20bbc6ef1dc102de04880d100ba05dc0bc80b7013a12f4237940508e63b5423a8e93076e0f04766803f08460a44771930d1c0e03e418782b905aa3a9c73f829303fa096c13d8079278a1de2187c09d097a4e62148c09100ba0414251829105720b5416b8ea71cfe3b0c12d81b705d10a4625181050cb61794263925d062502de0bc809100ba3b7405b82b905aa0b5c1688ea71cfe3b0c749810303fa096c0db8ed50952511c2f58eea816f02dc25c81791dba05dc04880d11d4e09d477582671d260a449aa81ad00ce395408b88ab01e90a4615d865b0bca3b540bac10309521c1205bc1791dba15cc2bd8dcb02ee024402e8ee3020a128405b82b905aa0b5c1688ea71cfe3b0c749825b03fa06dc06b87330e6a212c41c87770ed64bdc14092fd052a0a44312830e816f05e476e8ee309420414068805d02ea02dc749857701a606dc9aa8ec3072a0e441868333072e3a9c73f86fd84b61bf22bbc65b0bca05e476e872d1daa05c6250805d077e05c2189c05d02e310a420940b782f23b8c08281770122034402e86df0136500c143828b1cfe0a34013820501ea39ac12b8ea7056e0af497b80b702e228e20bac1791dba3b8c07380e11daa0efc21483131d8605d4749857725b64d5237ed28b25f915de21481791dba04140bb809100ba1bf425085768e5b3b742508105012201743e188390e6a035c37ec2bb1d4d05d60688395061a3b8c082809100ba500c1458e7f03ee08147358257007a01e438c88490dfa005c0ba8eb0862705e476a842901c2039c250810502ee024402e81b706263a4c162857781ae1cc4399884910961f5c3bb84c708ea117c23b847b04fe3b34703828d27290c4e02e9403051639fc10282c7062639aa0bcc1790e5a03cc0728579037205dc048857708de120c2698c931b923b2421d8ed69b9310bc2118ece8e73040c07c8dfc8aef0b5415c8ea11cf63b7c7688103095e17ac38241798e5a0b5c15c80f301ca15e40bc8ebb1d7a3afc2378475264905e639682d5057203cc072856f0aee15e40dc8177012201740bc873908de11cc23a83c11b9239f47518ed31d96096c08184af007e108c174c2e901ad37260dc809100ba0414252932501ae3b24398843526411e2e12d94468e7301746e48edb1d4239ec08284a503fa096c06b94470e621ccc39a8849109620e43c287770ed60b9c140823b0c6e0a442dc830e8e5b15e40dc809101a20174396943f097209d49ee8ebd1d1e3a8476f839102060aec133839705d61e2c404873901ae12bc768472d8af205dc068943f098612e432d85e504ea1cb49ee88a981a212e413a8ea126a63b7c1338e11115203d2708cea10dbe4d92396c1b901223a343968e871d2a12bc07c82bf0e0909d604d828b004e38420bcc579037202440bc8275013a12f40148472a6cb025c70182b30526232a9a9cea11d1e0dc436e86df022e044472883b31d6b380c159876d85261db270cc09d287611ba708c6df01360a1c14580f5040a50623a2c4110e4f14540ae42758af206e40488179280a3a349c2935282f33b6c2528e191da105de0bb817302f209d43a28e1101d60b5c3938ec29c2338840688e111d860e541c8830d072e1d0472a93171d6938461ab87271d26009c011828a8e8b05cc0bb809100ba3844a1f84c326ca0ae416b82d10e8a3a2ca258e9b01f200ec149939701594d96a1f84b901a24d949eec09d273311bc23984d7005203d29b2d43f0972196c2f28e110af209d40bc817302ee024406892f31d7a3a8476f83950722040c18683970e8239449d794331d1e3b4415d84af0e094c2614782409c2315e41ab9399004e008c01480eb01da0a2c708427582f205dc03382750e4e3b0c16b92dba7ba3ad2758cee3012212847588e9305864d92758cee3094202449e98ea68e4f024406886df06ae3a4c04d940305a20a1ca02828b1cfe3b740fb8205058e39ac01e87271dc612e4a14472780ba041425080d70e66212c38093091da909d603380d1273209d475d944f00ce4e6413a8ebb05ae)))) (q (q (ReplayFast.packedGroup 6 0x4d4472081030962035c39a88390f861c9c7658033076e0f0471a84230e891bfe03484bd05aa3864a1f430f81aa001c187806d09761ce2187c0d5013a001c068830f01aa027406886ff031200cc66884728dff1de40b8800700ba39047178e2b275212c4081825b0e4e3b2c1e08e3508463b9c37f800d04791c9e25d87be82e3001c068805d097a5014765803307824b5471a8e2f1c6e38ac716803f0846040c12d80790e3221243b387272705035670480d502e250cc0ba8e1692132424712470f9d423a1c3118eaa82e3035476381750e1e001c36e86df1c82385c71c8e2b02e206c403693591c4d05c604a80071c5e040c0b893ea93b32b9c1bb8ae481ab035470445758aea15b492440d581a2504c06a4739800e03442d5806c85d70344080810326fa1ce20bac09913b1035606a80071c5e38e415f809505d650fc16a865b0bca38fc0ba81b100da495c71342eb800e38bc06885ab000e38ac12d93e305a238b40fe84a9012a0afc081805d00da035c3988735109220e43c2876b285a0baa06ac0d101ce09d406a4e3ba8023a2474340d5800e12fc03684b901aa127c02e8e2f1c7238ec71b82bf012a3b7a704c0d12826382270bc0071c95385670a87411c8d38260038e3699a3039c4ecc0d104e924263118e148f7f001c9f647278bd638fa37ed4131c650c3e71b82758246062205bd3270e3101b60dd81bf1c424bec71e400781a2001c07b81010206041403687391c923a8c04b92ed05ae12e498b8ec880db001c0828103020201b47358e1680db0c3c25c80070206034405b810504ea01b474d4577a6661f02187c00701ab04140818ea280db0d5c58d8007016e01b44ec4007a5da15dc003849f121202dc068806b0dba0b5c1c88395072e0c34393943f061e03540348321076a045c92b80f50f7e4d7c45b40d581aa127c3c587bf0dfa39e473f47bf9d4212ac753472785ae127c06882750e5a1c9c1878e8f09561e2c7494577800e02dc36e8cd10f7e4bc47008e090aee0d5c65f86511dda495c1d98e5911530e6c6404577800e1efc97885771d851efe668800701a250fc3df806905aa0c3c4548ebb09523af2454c49f01a20c3c05b8357115232fc485845b01ea135c64d47bf9d063aec741943f0f7e334405b86dd06ae3a3492b83b319020e6c7274e8d9d1a02dc66883570f7e39fc12d8b1a9d1b001c3df8e7904b633441ab80b716353a0ea1f87bf19a2001c24f80d1095e4b6c00384af095202dc1ab857704e21b7c76e930d0566381c708c29317391efe7088e9e8eb71efc3ad4e11800e12a42578ea11c223a9a668ccd125d9382600392f1121215dc7714e01a6f63aaa668c00701a21cb474684af19a23844749472d893e1cb213acea31d0e0b4413a4007800e4bb2393ce91059e3802003c0070e4e02dc068806b0dba0b5c1c88395287e12e4704806906420ed49af88b7022e03d2704c00705ae03443938e0905763a64a1f84b907220e5c048805d0f163a0c73f82670372512274cc7271c120aec06880071cb70b5c1ca830d07220e5c37ec05d0df93826068800705ae0e5418687271212017470084b9061e3a6474a8e09066616ac746842f269538263938909000e0b5c70084b927c538060688395061a0e441cb805d1d22026ca019303051639f414681f704b60af499a4007800e4bb2382c5150b5d001e4848ea501220174393800728663a2406b873310961ddc3a882d51cb6380475f84b90cb6179475d87051d89380616a8069016e0244068835712160604008827b052650fc25c830f0cb603d445485e5022238240ba8e009cb70b54a198e910972196c2f28e8d0e0a3a52003d2ed12123a940038e9d28023aa475d809100ba035c399884b0eee1d4439380b706ae242c0c0817f0022062c13d828d05260a3c72d805d01ae1cd441c876b0e6221243c2825b27cd3aa64848ea50122017474e940101ae1cd441c876b0e6221243c28727016e39f475f825b25fa0c343df82ea9d3b242475280072642034474e872d1d153a7674e89091d4a001c99087270122034402e82bf01ae1cc4424878526aa39c412d82eb26220e5c9dd8e469d4b06dc0d68ecd2515001e0038ea528021c9c05b809100ba035c399884b0ea21ddc7548e7706ae242c0c0817f0022062c13d828d05260a3c72dcdf92742396a754c73510721dac39888490f0a017412d92fd27060c342f582eb0f7e3b12752c727121202dc73e93251d7d001e3938e9d09724ed47678e8b036e001c2178e949d3b1c9c4848e7d1d223afc163809b05a20a2c14381b703ee0a349b247278e4e4bb274cc2cf04e91c9e39389091d46034416b84b90cb60e54343867f0c020c8474c47278e4e24247518e17096e1e2a393ce9b036e3a74a198e9f1d0e1c9c2178ea89d3b3a6c0db809100ba1de406b873310961d4474f8e9b036e242475180b701224ed474394350e4e06040bf842d084604640c58ea51d3a015c287813ea70b0d5c1888c14a64b096c9925367850e3a2a9b2c09100ba035c39a88390ed602dc12d92f904760c343df535581a21cb270bce9b0f131e247554909898650fa393c09100ba500406b873510721f0c399884b0ea209c405b80d1286a24240c081190026046c20887271c2d001e048805d01ae1cd441c876b0e66212c3a8873110921e1438c80b71ce23a2c12d8079000a) (q (ReplayFast.packedGroup 6 0x1b741d986e103520a0472c86ef1ca90a061cd859f0dde372c703818d153a2a041408aa48b3f3bb47058579031a2a7216cc7791ce639247008eab0dde3a9c53e8061036e02446fe80fb01ae1cd441c87c304f603cc2d78515270109ee04d86df265a0a1a08ec6dd0766020c36f82d90eda1bac3d18065023a025c08680f503ff12dc333411d81061b741d9876d0dc21b7c15981a90f7e167c375925501061b741d9876d0dc206a43df83570dbe0acc3e686eb0b5607f403083570ef206dc048849f03fe212c3998727023907fe1ab80910eee07fc13d82931c151efe3bc8e7100c21efa3d1c0071bde37646e9862306ae36f23b6c7790e1e39cc74394351c023aac48b8cbf19120dec0ff884b0ed24f3c74f40838eda020c16887a28edb1b7c041809b05a20a1c1458205056e1db40878027003e1de40db80910e5a03d425c938b11524f04168809b05160814143828d000e375c6f393cb25ed22a600393c11bb51db604182d101360a2c10281f7050e0a343bc81b701221db473d8ea11cce394403082550736041c97c93370e591db604182d10eda1e8e07893e28edb1b7c04d82d1050e0a2c10282b7004e007c1468779036e0244003872d0eda12fc07a810d0f46376a3b6c6dd07661de40db80910eda4f043d1c0071bae374c9d993cb00c20e6c97c476d9d4e15e467c83771971020e9f480828b3f39143b68df885c31b7c15980071bb222a46ed40838ef206dc04880070106379473d8e8f00c207f41ab81890e8a3a3c75086df0566380c14980fd173a09ec3bb884b0e66035c2cf8edd24ae3b6c2518ed083133a3c1ab8ea10dba0ecc728839b190503467478ea10dbe3ad2041c083183a495c6688df50dfe1d141ab92570ef206dc04880071bae06242d08deb00c207f425580d110961ccc3b487a301ae0b843ad8c81061a0b8c97e42e180ce0d5c0db8091072e1d0c186815b023206043a9882b0ef609ec1708b1a8dff0d5c3bc81b701221b7c1598df70dfe0a4c07e8b9d11922e942bc84611cfe035c0fe94409bef001c2d08e111b9937d61ab9257000e1b7c6ed8ea70af21bb41588e5f173a0a6492c8dfc99a3001ca068dd8983b020c25c85ab0dd529f600387411bb522a60038dd30eda37323dfc1b701223a1c6fd8e47031a03f41cd81e3154a2a743af846127f51e2e39b80d68dd71b741d986eb0e821b8436f82b303521e2c1ab87bf0f9a15e472a876d1c0d1f366408b9d07360a4c6fa47bf9c9237f4753818d0af22a2a3c5ce871bf6391c749818d073615e454e46eb800e37646ed8dd30b420d5c45440838dd6020c73883570f161d147398e711cfa1b8436f82b3093237e423d8293172d1e2e0418e7106ae39cc36e83b31c8a0e6c640857926f239fa041c6eb01064de439c475188be2e5a39cc7390e8b011c9334741808e01949e047398dc21b7c15984990e720d5c37f87411d463b8c149857917391bfe36f82b31bfa381c2bc86ff17391d0623d8b9719360a4c70247398dbe0acc7438dfb1d263a442bc847b179e1bfe6fb86ed8096499a041c6eb0ef21b741d986ed26f2043403081b701221bfc1ab81fd0e721ccc42587510eee09ec14693930106062c0bf817b02364bca39cc7271d46394c771810727a11c9e25080d7021604247244083808e043404b80650dc219fc36f86890192020c249812108924cfa37fce871c8e3a4c1cd857919f11bb636e83b30dc21b7c24c81a926f21bfc1ab86ed0af232e237fce871bf6391c748847b07363382375c0071bb20d5c9bc86ea8dfb399457f46ed9c0e3954771818d08f62a12375c0070b4232e22bacc1b18ce05cc53e447386ae30721a8c35506a21bac9244463896e03d21a9c0071bde0d3e3778dea8627007c040430fa72e02c2175ca6b06f62a02140c35506a215ec2b986eb0c42186c92442438dda0d3c1a9857483131a2c33f8343000e375c6e78ddf0b424e120bac06726e105c671193f8823b0c4c76940d581a6382a068c7cd0eee1d442bc80071bae377c6dd81fd06ae118c14080d1030204740bf408b809a022a069c0472781034613d801103fa060473d85791cfd033e0339312800f03549ec80d5061e03540688007013a034c97d8189006611cc07984bb07220e549d78397061a033a069c171000f05d400340cf813203440c48119030a062c97d8243019e1d040de8e54819f383c0d98e20800f090c06780d301aa001c068805d1c5638bc12d82eb01364c0c167828b051a0e441ca81f726810bae0038243019e034c06a80d11c2e396c716424382ea034406a82eb02ea090c0b8c0071c5638bc15e817125d9090e06a93d901aa090c187c0d105d70b4c1ca8321000e38c2121c24305d6040c0038e2e84870354068830f05720e441ca8397061a090c04c92fb030a06249d7818b0062046414593531c29090e00382431c550c3e0ba80071c5e38e4715830f093e12ac3c58e3c861f096c0038e39012a0354068805d01ae4f4c39a8e171c5a20e416b876b27560e5206ac00701a2035437e427589523aea06ac00701a203541878069286638ec37f8275265201b213ac09d000e034413a8ed91c6e0624019847309764bba13ac09d01a21ce413a800701a201747178e0d26a2390408184b101ae1cd441c87c30e4e3b2c1db83c11c6a108c20885150a4a16bc71e4739800e034402e92fb1c5e) (ReplayFast.packedGroup 6 0x1c6e94479800e373a239c0071b9911860038dd0873b001c6ef4399800e37b21c7c2d727ad0d660b581e086a70c248bd4351a85e01d21a7c82d0f010c4e0e180ce85c3043c0f642d98c920ac2148c55d0d621b2a140c12100ce4fdc0ad427f8c92124a13ac71d10721d740f04243a82a1d4a0c4c8090f4d035e3d487d481ab21243a740398072035406b808082ef023c07e829d008202b20b8c0170e121dba06ac039260200e400381770072001c0b880d528661b741d9803901ae001c6ed8dd30736001c6ec8ddb1b761b7c96e81231b9a0acc96a829327e22ec40e68b930c3e18941218dea81ab00e400380d502ef035c6ef417181ae379206ac03925f61a2c33f83430dba0ecc06a80d782464fdc96a40d5a5f6001c6eb8ddb1b9e374c188839b27362bfa068c45f1a99020e01984068103001c6ee406d80ca4dc201cc06d010638e471b8063095203447178e331c62001c6e88113286638b4162935100d21bb40408e29003a00e4023804d051e035c6f88e351c1a03f423e81bb061d03467198e271c5e0e6c36e83b3000e37444508e2f286638b436f8e2905620a3c9fa8ae68107035403680d1000e377c089808281ab034406a8113010601b206bc06903860c9c0ad40d581aa0d5c068806d2866001c36f8ddb02ee035c0c48b1b19020b7c5ce8ddd0562080c0b84189800e498ca1f40d780da1b741d78171003e035a0bbc0070dba1b7c6f7935904fd035ea1980d7021e025c0038ddb00d21b7c16a817104063754158828f018a2e740f392730b4105c60038de305aa01a433f868904960c9c9f08dcf0b4237ac29f8cb081af001c6ed8de50dc21b7c1598dcd1bee0a4c92b8ba5173a12643a840d581a201b4a198069000e4b5c6ec40d180da50cc9a880d11d7a4bb474d8e4d020e06b40038ddf286638ec16a82751d76018c1df80d70e6a20e43e1943f0972196c2f28ec5082610849298eb881a31b741d9806d2866001c06a8de51ca20344023806926790476101823081ab01b436e83b301aa01a4a1f8049022a020206ad433000e37646ed8dd305c20d5c1cd8c89190250fc6f1845f18f637b4269848f18f210846f040d3884e4e3a041c06926e101b604180d500da05dc0b8800705023742036c0d5010638e404a8e331c561de40368e2f000e374436f86ed050238a471682b104aa0a3c4ec406d9c6601b471780611c7a51340038dd100ca0e5c3768e2904aa0a440698df081ab020c71c8e330ef238bc7138e331c5603542548e3681ab025408381b100c2035c39888490f0a4c4412e8e3e81071b7436f80831d7a03540c493590239062608e8177838e4de208ece771d8615e474d80071bbe1bb4731825505023a6c73186df1d160ac41478af081ab020c75e92ed1d3639340838e77057a01840038ddf01aa12fca1f8115031204740bb8e6303f216ac07180ef0cb6179411e876710921e14173828d051e4d9a0c7c2d10cb505de0328176831312fc33f8689089616ac2d281d10a7505de0258084823b001c6ef806504aa02140258e6281ab39340d680911d8612ac06a93b51d36041c03082bd01ae1cd441c876b1d163b1412e93830bd63aea06ace4d035a024474d810700c20af476184ab01ae1cdc41588070e62212440085790c961b741d980071bbe01946e38ebf1b3a255c67c8cb90b460e7435386f310b6217c42e8851109a20c406a8e8b05a20a2c13d801f2781035630f862506b21b6c33e818f08f2137c2c840838106047406a86dd0dbe4d6206ac0831bfe035408e8083000e06240bb86ef1bd60a06089806501361bb414080808313001c345867f1bde3bb408985790eb60d0c0e181f281ab04740418779036e0244003839701aa379473d8ea11dba0194376806125e2399c12a829101a6380a06ac11d010605dc06a818901361b7c13d80eb01be09fc37682b706260a22148c29d01fa4be213fc007069d035613f83970ef206dc04880071bde3bb403286ed25e2035473780fd053a0b6213fc09b000e376c08986ed04fe0a0600f804728220a2213fc00724ca376a0bbc083023a05dc0c4c74506a505de08e817701061bfc3c34177800e376c7438df50e7104760418779036e0244345867f0dba0ecc08e80e301de062473d8ea11dc23944030839b020e05dc76e81d10686387c9f7831118160d5c3288e8f281e4d720c4c11d01de038c36e83b301061a2c33f81890b3607441a1827f050e09ec15582911c8a36fc7248e591c1e390c18882551cca0a02148c28d0d1619fc1a1875b0ef206dc04882910736041c9f7846106a2384c02f935c86a301849ae42d99d0a39bc030825525f10a46345867f06861d6c2bd8e731b8a3aac3278281073230c49258377181e030c326936b0ae90a063ad85730af60d449f7427f8d1619fc1a186dd07661de4140827f1c8a391c72c8e0f062211ca13fc75b0ae615ec0db80910736041c9f784611212017c06b873710561e9414886230c42186c6e18e71062209fc60586a71c350a460db8e851d2e0c443a142818e1e50d4a21418981060a043c4411d81061de40db8091023a39ec7508ee11ca20e6c083818902ee3b741c785ab093e167a08ec083023a0b64148828086a3188430d835118150a4614885aa8b3f018404d80f3096e0a1c14682ab26ea4be412a8e68871f0e3c13d428181060a043a083528503))) (q (ReplayFast.packedGroup 6 0x104218ac3150cea0c7273fc03b08f602ba73ec57908c905ee0da811b02f539ee1c084c69cf30b4c1254e7780be3ac2739c059006d39c60fd8299284939be2e08e6d8d6e1a4a735c4b10bce104a734c1cb059e0e2a733c1a30dd139961bf923324761bd2731d2390de1397e543836d18f9396e2d985ce8ea31d444064e598b664c3a72ac6f90dd1394e37b86cc9ca31a743614e4f8cfe1ba2726c5131c971a342ed4e2786ca389a724c6430dd1391e3c088269c8b38c428044098c7e19aa1ffc3ff00421022721c6f70dd138fe08880c89c7b014c2448e3b8782100271ac6cb0d021772719c68f0bc138c63b387349bf318cc6fc4e2f8fca203c2e6867709f138a631f86e89c4f0ddc1af4e258d7214fa711c6b90679388639387630c59387e34685dd0bb601641e184009c3b20f47074e1b87f2178270cc7590e69385e2de85da9c2b0fcc94b4e138b7e00da708c7e709f5383e34e92ac9c1b1ce43ec4e0b8df61ba2704c5bf0b7a00da703c7530e611f1e2c287c69c0b501c1d04e03907e48ca3aad3bd0ea938062c186e89bff4ff435f4dfd8abe4af26fdc205050937e604a80931be137de41f88269beb20fc9564df18b6a18b21b1c2f106fe0d8a3e3c4e10b01003603087c727124c2c9c8800d047937be04b810f01e937b62cb929d01ea025c0d44deb80a6031a6f4cdeb036a37a26f5cdeb205e06f48504deb837606dc0df90309bd306e40db906a9bcf4eb43e04de584ce0efc2178413016e01e2231c1c7022e118a6f1c05f0a4a1e9c93f8154870b00fc0818267087601e20c4c2bf073621940c483849bc300fc21184131bbf02dc03b4ddd808e031a6edc1c90252060a6ecc6490935375e02c8231006a04ec203412f825e060a6eac1c902b5374e07f804308fe02c26e8c44b0111373e0e985ac9b9b17143494dcb81de07ca6e3c5950dd1215604982c5263d124624881a5018d08fe42a823e9b8b0bec1854dc3831a077a6e0c4a50ef136fe01d843508fe01dc6ded42b015d36ee21f80770e461d3c2644cd183a2056a658c18d03c130c600d9264983b013c0624a7d81e6136a4ecc5930dd1245e32182b490af074c42b4909827e049418548c98ab2139c96748a9877210421c7c1cf00ce0e3a450c80708090d4601d818d06a121762c586da90b708f400a841290b30cd4197869290af0b5c9394855a71a105a429c47f015d1dee3bd874303c1214608a92648e0f054493e8706909f037c06e8390909b04440d38491018d212e1a28394909300d42014841840e08c241cc51b03c2505c0a84837861a4efa41ad3c500f120ce1848f4e9063012c932482f8772104a416c1cf019d20ae3ba86da905307140f5482389a619aa40fc1c503e5207693c85d290330fbc3228813a532176a33ec7150cf92046088848f0191202e08b81ec90131b6c3ba83a0900f0f141e18692900306e43bc47f18dee1b4a3efc2bd04aa03f4020829d0fbd0d061a0815c8fd7045c26d43418d720cea170c1a105c10ce619c868506811f869c684128fbf023c9b9430f811e0c3a3eac061288d1f3603093368f9706d4a0d47c3835e4d323dfc093284d1eee0828dc08f6f129426447b5857e4c423d4c0951c391e9e255937e8f4b165494847a3835e3ab220ac1af082905e604781788b43001c2d047a1887e4a1203cc05d00f101d602e807480f7017403d407780ba01da03ec05d00f9174634b85d08ba71a5c2e9417b812205ea11dc061047502c604780b084fb024c13e417d812205f20c0c0910301104e0318412815b023c0564467812a119a208c063082110660318418882f018c20b417f812205fa11fc061047d08f6030823c82ab017c0aa415180be05420a9c05f02a5053e02f814e88cb025423240af811e02ba059c08f016513f634c84fc8a031a6428044ff8d3213fa27dc69909f511a604a84688d831a5436046c58d2a1b1227cc69909f1175634b85d48b9b1a5c2e645cf8d2e173a3c8c84110651e26420881c8f0f21043f8478390821e423b8c8410ee11d2642087488f032104408473390a21cca3bfc8510efd1d5e42887568e0720e4381476590721d923bcc8491cd91dde42487ca8eeb1edc3da476f8f6e1e823b6c7b70f051dae3db87748e9b1edc3a6476790161faa3acc80b0eb11d8e41688288ebf20b440f475b905a204a386c85d0e191d4e42e88228ea3217440c44e58f5213923a7c7a90fbd1d1641588068e8720ac3af470190961c0239cc84b0f751cde42587628db7216436d473590ae1b6a399c84f0db51cc642686da8e4f215436d471d90a61b6a33ec8370cf91c4e41a867c8e1b20bc33e44e58fc2139200bc70d002d1c1e38380168e071c0c00b47018e02005a1a8c10100ba0d42387c11b00be4cea384c6af0e251bfe35892cc8dd7026c94f40cd812e0332064c0970191092e034824a88db02742364471813a11c2129c06904a5093e034824e849b01a4126425180d20942145c09b05150a1604d8284850f026c143428981360a220adc06702b50586033816082c7019c0b1408980ca0222063c097018d031604b80c48197025c065415f80ce057a0aec06702b902160328084830702640c141878132061a328c6af2579193e0038dea8c4b001c6f44621800e379230fc0071bc5186e0038de08b3f001c6ed4591800e37622bdc0071bad15d60038dd48ae7) (q (ReplayFast.packedGroup 6 0x477628686e893b323e4032864f114a03b406d91dd09b641fc37b89d8a1c30594866507f81da036c32084da91f322942b186b11ca6229443f80650c9e03b406d802500321b2447c90771f96136c954813ea0ef41dc0b2934d21da438421788aea0ef019c83f9077085e24ba47cc0e901b64dc2452c87f0aba23e41a5834701d203b42d690bb01d60e4c4779367114a22e29b3c06700ca3c6c1888fa4914b42ec03388a5210f097c83f48f990fe03a4076855d0b5a42ec9b3936b11f222e411c88ee91f303a407685ad00ce23e4843894e914b03a406d8165069607cc9a68347114942ee07480db00d2019c0328f69209e05948a690bb26e30d2c0f9536b8d5e394a9b3c0eb01d201a403383390d6625041c8536586f64acc9afc39f26bb1dd4433535984aa3e1a9aac239110d4d4e24586e89e673cc412e8f32a16f097c13390b6a69b01a403290bb1e7e097c87648a590de22cc0a488a4a697096c12b91089c67191c1158e3306154d06034806705f60cfa99fc069267b16ec300533b80ca3e3c12d9198a66f1c7c3e284290822002403b5335857a0032996c2bd0fa94ac60da81b725610856346869104294c961dc841f08214c86164823c906b131441a87daa5e3011c97852ff809a4bfa98fd0c104b642f298bc0f101c207ca989c0e101be196a988c3c108d94c3e16080fd27214c2e965824a830315e40c04155836a046c0aa52fd87921a4a334c0570806101c28784548ccb19943718668a5e7067c0c252f1821a0212977ce050d894b6e3f387ae8ffb1d8c3fe52d780d2093401680f4a59b20f440785cca557139c94fc6b90d254a460248086a50b157c967527387aa499e2da85cca4c716ec2ed4e3b8bba176c02c8e3aa4bb1ae429a524b8c92030c159524987ca0fdc01b4083803a020a91fc63b06d6087416f82a89d0f0dec743518580a603328bdcf5d228644de2119144a20719342f850f1a25e451c3119150a15b08e48a750a192b60a6a84bc6af12810a6e14d890ea11345fc80c8293233941be3f187ef0a4d3b762c68edc91e71774347830a85370a6c4798974a05b08742ea4fe18c62493476d4ed38c6a3b4a479c0a50df223cc36686b112993f7e2ae8ea888ef40b47f084771fbd40b623d847d20dd0d460d6835091e7145447980a501ce039407185a7072a40b41bf91bca10f0524830502d8b3a255a7f5c02d0495250637c86cc853723cc75380a511b2250444c89570d2a039404b809b005a02642c4817305e20d9c84c8feb205a0a6c36d876f06ba0c44125908ca0ab03940718394a06348e4379494182762502389c7131fe71d9c27c49419282220c47986a30d86255a776c59709313b6e31e8eec9da31ccc763c83d0d890296052895b11b13af636d876f2519237631a88dc9c07025c04d8ded8c8e3af2618c8cb12b7025c04d8ec692771b9c15940a5814a243a445c6b50a7511762a280a8875745cc14e9000814b0d2c4ba8ea7012e026c04c83ab014a40bc22e888b1db6164c45b88b102e602ac7f4445d86121174072802d0496026c87890ff04ba441a22ec0e5005a092c04d888d08ba3d64132913688bb026c22e488d81b230c2434c69506fe48fa054cdf50e390296753834b12ea02941d580a888bb095c12a8f6e88b70a6414790088153038c06c81ec814b3a9c1a58975075637b41848ed120620394016824b013a025c046809b0df61ba4320863f12b624ec82a90ff1c06440c7f990f1215a40f415e888d10d2222c448845b08ba029405481af023608d498e5055843a22f249dc0e5005a092c49d88f6a06309cc4ad4ed19da240be139896e9da3025c04d80991fd20c2476890869fcb3fd4149910a9dcf16d42e74ecf872a0eca701c09701363fcc0c690ac9bdb0394071809d072a00e249dc30901b201b432083b306e2025c04c8ded04e62274461893b12b602ac7678fe704ae3bc26f6c2f106ce0d6c3cf87590c7e226c4ac8367013602642c48173032e3b44767495b92b622721d5c0d900364994072802d0496039c0718023013a026470189370b2e37b418483a5075600e4374864511e622f44b0821d1dcd3d3e38e883f1c1d380e7a7863d06ce1a5409d8941110623cc2a98e030e393d3e2c5813b12813bb631b893a9dcf026c7678ee706ae43dc7a5825b22153b9e880903d062243c2771c45f0af93b8627084fa9dbf1ab49554edd89be151c27d4edb8056006c09f4ed984e6117c8c29055062244ca769c5b504e6117c3164ed1853a425a767c097013602647f2908705264222766c6e703513b2601d80749d8f190c1594ec38ec61e7275fc7270eb6173275ec22b05693aee18c8eb10d813ae69d186f29d3b0d9c74e495b82e6256a75ac6a31d691c4638888609d6b0c649568eb18e2a211a756c03b00ee50ac0bc4eab86ca1a8c178837325613aa635886ce9d4f00ac071815a9c23384438e4e319c6213e26ffc6951bfd3a96166820b04993a8e21d82650b962d02750c05301913a7e5ab8b4907a62ce2747c6370c9a1ccc42f8e8e9d3b18dc1398731277a0d6a74dc21104261a4a74cc203049911a625483bf083249742344e9784ce453a749c16902a53a460e581829d1f1a943794e8d838a03d2745c0331cde13ac09f4e89a48a1b02743c36b07413a16033853c9d0716d42e94ddf80b2228233ac69524660dac9fe431d9bbe) (ReplayFast.packedGroup 6 0xaf418491230fbe437c43587c280b7180c78c8fc30b363a14954806900ce016c21791b122de417483e405b8b363a14954841b01da036c26d806900ce016c8d6907522ca480408181bd04b60af4241848f2422408c04a84ab25ee0a748924fc39e32180c2cd8e8500d2019c7e191cf20be452c8cd905d8a4a22ce12d88b29f87180c2cd8e8500d2019c216905d228a4cec28d88b29e33180c2cd8e85083641ec20d80ed01b6136c034806700ca016c7c28fbb1e323d9c25781bd1fa210842f5825d1f62120c2478fc31dfe1e9c07e9334886f10ac21b8faaa553106c83d51dba5524e5c216842923b54e5e8e7843f23994e367e48fbea6e701943ea8fc926e610947e65201a71a48042219202a71b10e49c6538f884610bc216920c8fab10b43ea537380ca3f247e847d5885210bc91441fd83fa1f52984c2c3273944961849124a58b1c5c9f952a980ca3e3c7ca84251f2547467df841f1f6941de12a932ca09f01942cf50378a1e21cc9be4ee1a6121642439c50f10e5221e2c28ee090e700a400c84050c8a1002301d39310e640dc4b184fd12e21834443841b00d201948e88f6b1f6a17b420e856b1faa3f342868602a06f21cc443939309fa25c420d806900ca17fc8e8856b0ad214349c78fb5083a180c7e6488790e6221c81b84fd12e2019482789630c1a4dcc7e8504f81da03a496289490b5a41da731c6bf1cc620ea81bc4fd12e224fc2a78065206e21cc443c42f255121ce27e897100ca413c439893f0a9e221c7dd9201271b10ec90e4873a72621ca44ac377121921ce9c6850d209e21cc0328fab10fe4e5c4af83d3126a190444a539790fe1434032863f112b47147058f3b124a077409d8894a71f183430989632176257a9c6c065271a4dcc7dd538da09e106c07680e901b64dcc90d9201086a485c26d85930a26139c2d347df81d2036c0f681f3031606841cb87df2045474620d8eaea09f13f44b8841b209e24fc2a78eaf23a1413e27e8971209e143c1fc895f0c2648749b9c4fd2719413e20d80ed01b600a400c84db0802143c8b193730a92252482786b90d6a4d329b9c41b01da036c26d802900321004287916300ca3eec8e78309271e448a8b1c06922ca4dcc8b15123a24a10fc8915395a72a10fc220921ca72b485c2219218a72721fc03988b8a71f095c45c538d90fe15544b8538b8f8a4e2493e9391001605429c2c4211f5d180e439907f0c053ede7ea84211f6d4e0e2da86330b9d4e062dd85dca6ff1a34340853aa6b34d647b5537d804a0064926813ea67f16cc2e652c58d6a413a954c42d13b248aa8e8c9d92435471670591c48c07197c37445ff8c061a042ff51c581d2036c0f951678846471285dc6b5267d41be34e86f09f7b1924061849c910f106c4434f4d86ee4b12443c4fd0ad521ce07680e900ca16ac327486fa3c23e3a27ec88710e621bc43f84fd0aba156c49780e901b607cc85d8fbd1e9a22e27dec0651f1e109c7cc4f4d804a006409f806500521b241848f4d07323efc20e8fb5255210027a6c06900ca109c7a682591ec513f68e88fbd10e6150443784c300ca459c497855f08a224fc1e689490d5a137c83784fca3a321fc8b381491291459e9a088ee9f7b03a443780ed0b5a3ef285dc067088210a483c816521c522960398611081e3efa443c34b21761be436686af114a221c8e8806922ce45329bdc63f0bb54dd61ee87390e3540b631d902ca6cf0f3c98e521f828a050c98e51e1885210d48e050bb8df20d2c36686af114a474485d896322cf17ac8f24fcb8d660d244a04fbd80ca3f2c90f84411f793f2e21484271fa521ee35888f890e73f2c43784c300ca21ec4ec916710e601a48f0916ca2cf21cc032903793b23f3a7e5c87310de27640328fcf0852486a43ec4df09f121ee22a88ae90e701a49a0887b0df20d2c3678ea91f962764357887d10e641dc9b3851d22cd21ee9ba886f087e130c032937b206e05a422a887aa6831acc1a39340a06f03a406d81f300ce276481b537b82d621fa9bac86f0986019c03293751e26109422a892ea6eb21fc07480db03e621bc261806502ce3cfc452845511d137861dc8de0a6e701a40328425087e3d8a9b8c25504ae3e12173c73d05cd23a643f907b209e23a2437c9d910dd4d568218f5102ca42c283dc87f1292152c497504f80ce253e273853a91d324fc2a8892e914b03b407486b10b5921be474834b114a413c033907b129e41dc07480db03e6439c0b2806922da21bc8f0c25f2455413e452894f23c24d5482750878e720f6a827d07700ce01a482780e901b607cc81b816b210d4d9e0348067209e421e843886ea6ab01a403391e1209e229447483490ca24d364778963047222e2439c86f26aa21ca8f0c94f0a3a229483b816910de01a48b3825f243d41de03380651f9e3c6c28e8fbc929f019c452853d129123a645289d900ce14f403491e123a241848a6851d257a1abc359894f11d208e44594fcb81da03a406d80671f964d340b4816b20c241dc819534d9f9603b407480db00ce478482f8165219641de0f986f91d5216b27e5c0ed01d2036c0328fcb03e61be475485ad1f2d3f2e7e5806700ca3c367ca81671e1922964ec88a49f97019479a49d981da03a42d548f98696394a452c0e901b627649b8887f114a23e44ec86c900ca193c83b8fcb20fe))))) (q (q (q (ReplayFast.packedGroup 6 0x3fcc40a547989be362aa39c58d28e502e62cb80b8a8ef16146ce54758c720f5c3f654738b0a2b32a38c7810f5d51be02c84048de3193435286f0a8db13843f64e2f87ae38baa35c21d248d51a62698e38a8cf16142c58d50a8cb18dc5da5443a8862052a31c58b0e4d4f7e2d9869f27bd17be2dc864d0bdd384e2f185dd07f6384aa30c64b0cc9517e35b833ea8bb158c365545b8d624af2718c7af0e9205b23f6c6991c611d363f6874d02d951663098fbc8cc3134c33052fd878e4bf2a2bc5451b192f4e3198bd2a8ab16e43268626a8a71e045584d639ac618ec31c8bd69ac7300431e8d6297a718dc31a8bd2a8a3264c55f858f1a85513e02880c6958f2b1c2c78d4aa89b0dec1d0544b8c6a18cc6ac54498c6a18cc6b254478222031aa22d2450d89510e3b385008ccf12d425e8666a88312d4236543b813e0adaa1cc6b50bf550d6226804d08a950be93c85cea7274e4c29e542d8c3218345ba542983ba289aa13c133006d48863269220a8371e0471554198d4e16749d3541786e64e72499c00d1265247e006891ea82b0dec9ce54138ffe0d82a07c0f102b5135626a80f4a8071a342fd540189da00da6f8c6331be14ff6354837b0de54fee35a8534a7f31ac429a47c78ffe1f1a9fac76710294fc61e483c10bb54fb610982050bb94e3e9c78860a7d7153c69953e98d1a1a0429a53e787de498a9f1c83d0d814e6634e9399104d4f862dd93d09c3338640cc52218b3a48829eec2550be14f4e358855d0a694f4635785faa443103c91053cf89de1a4a3eac56b0a691e863ea87a0a79316746c752d9954e4b6455153c189de055c71252d98c9a4b629dad26508a14ebe2ce91bca75718cc68053a9899e12f48e247178e2e4ab22f7c40f0bdd4e8e2dc864d0c5d4e861f8849ca73b3814919539b89a60fbc228538f907e4fca9a8c733107a4fca99bc9e9081e27c2994c5b526431a74923531f907a1afa710c6971c414c3e3268cc49c4318cc2da8e20906b041441a4e658d5239926f2c4a91bc920e60d9883890ab06dc42a52cd820a4b328b2c60722c942de08293369fcb42dc98f445b88b63f92939c08f261d42b630790ac86b304041ac4de3837a378a558c63315614806261932083270da40c948e98a8223a281bc041206d41ee217907aa09f4e3c9004181837206027dec63324e5214e07f88529d0719044114dbf81fe36fa3dfc2c50f7d1ede08487b68f6b041c3da47a989521ea23d3c0630f4d39060e693289c73165c7de4e378df60ed2716c1c302b938ae3198e829bab0dec959494582523752248c10f092105e607c8178906f024404a8e391c6e024c71694331c56501472086870cfe4e6a013c187006606140788ecb039600e2012c02701d60a2c01280e925aa4d44033806508f2118408d861f005203b476586210952413c034857b057a251432785af0a2a06d401c93af276620dc1ca48dd8c7a2372426c04f10994e6e2f6860512c94e6641f86c0a72f080c12553958d4e1bc29c9d25d06254e362ac8512a70b182c10e863b1cb53b5676a8003001e0c729bec203049d4dce3478600a67704440655335897e397e0e985aa9537397c1b283691535264e2c2899295630f5c74149938b1a162c558498b9316261c2a78992a65b28242c4898aa64310a43ef4fc98d6e16ec2fd47d58faa3f223d0c7d51f9a1e847e847d58faa4e5297bc3d707aa2cda966c43f09914aa60fc82c7047537760868ddca42f01240fa521194b2298c1eb8a5a832716240c951dd8d26201c8edc5c3006d398e34e8e62a38b1bec33351c1808a10cc2e583dca35b048418f815a9c1b10c423f80ff09460ee4706925f26493836218847f008603fc2a383db1c1a1312187c5470a9a35fa0a3c3b9094611fc0218dd3061e1ca40a39389082146ae31c85cca2cb1a7c2d992cd0d81458e2a28948a24b18e492347658bda4c82110c7290eca08820cec19d018d448e2c284e109f141fe378923b255941d61cc86e89f6f108c9044f838fca13e27b0c4f10d253c660de852502a11f7e78c843508764862301d3ad0159016e35c8342803311f4057400d883603b406d860300b600649c9912309b641fc00680651f7e01a47b18f610cbe3f042f487de9ec3019430f90748fbf01a42ff8962801b106c83f806900ce019425789451f6e3d847888fb50fbe06f42928f391f0617ac12e82bd020e003420c800f002a4cb27dbc41b128a03b406d84db20fe01a403284211ed63edc32f90749f6f01a403285ff1f6e17b44b1512380324e4c032912522463eaa892d07b1f6a10747e651239f7210cc7df50df8d6a180283dc427270925162cd80ed01d2019c0328029004a1a2433f84791d964b5429f85250b42251283ad1dd26f941ce1888414a06f0a740584f19a3fe110490148738c7e498a3efc7df2389006602d841b00520064439850f080121ce78c805b0c06166c20d80290032143c43984050612177428786871f8640dc3648566a0bb07e411d502384e648c27e1c0670d1a1a0429f4f19883600a400c8f1908020194040805b206e1bdc2b54f198a1e016a459c6910d0a14fa435c86b1f1e10e48e0486b885a107c7c647df81d2036c3e1c1a303d9016e301805b0f864dcc032938c8f87476c2cd8e8500ce1f548b187c3087e41cc8d5851b11651f0e8b18067242e46b483a84a504b6) (ReplayFast.packedGroup 6 0x489c7e8922922de46c404a84a100ba040c16393228dfb560437e534ba7da3d249a590f4825b0cfc0968692980f301c30c959aab3b109c2208f8ea79f1ae49e7559b8c1a2bdaaccc63f2af620443328053012e2334ac9931301920fa4acbc131249d301e603861115f556563d08bc2ab2717742de85bf2b2304c401b558f85fa0bfc01b558986025622408c05310215636297852b0d25558eaa694c0a7db4fb4ab1558b8972136aac4c303006d561e25b84daaaf708acabd55858cb61992ac1d1a71f4e096c8ae558186f60dfc58948af801a22baabfc2d504994b4e9698038a98b531468c523d8d3a48f28c9d19323fa0d5c854507f8d3a41faabec67309f155ee09d957a9867322c1bf8c32aaf7014c061863f080216f42ee54c1a98235faabcd30f198d55de27c912309be361a9f6c26104aa3d729cec37306ca4e728ebd3ed051533a64f48ce89bcb405c8cd91d72296473c7ca80fd0bd600ec6f255759f32467412d914eaae71ae427783030d2555c61bf8c829297252c379405ba66a16ac2d281d100b5252e9fe894a9ddb030c776490186ee2402ab7cd072adb33ac2a78cd6aad746ec8cd839b219555a69fe8c58a45f0ddc91755679ad616746b75565943a167450a5563a2724d2c7bf4ed580c63b52ab0cc7d06fe3092aafc37b06ee307aaaec1591c49556e3c18860aab304940938692aa7b1a74a9e4cf799ee44e412f8f7eaaaf165c6ec55559172183c4b1529584724a52aa9c12b0a7550665b982391b614e3e2c3941899ef09741338f5c99e74e3c8374ce999ee33ca4f4cce90a8a33a42a989e8aaa3101c229554f8d3a1a5c74484f726a133a6674854d13cd33de67b854713e95536aa6854f0aa626baaa6cbbf0aaa26caaa5d3eb1a3e155450849b5aa9615142a989b4aa972f6c2a689b2aa930f54a7d4beb8d6a17f23c3cbe517d6151c4e046ad8d5a138c22f85870b3a4a6c3c3857caa8f14ec6688534aa8b1154a1a9264919b0034466445984e2116431646278b6a189a94dc59d2535550e35b85fca537138c94d5541879a4592a9dc3d72a755436a869122a03f407c89054eba9d61cc2a9fc34d061554f635386a918c14d769ae86f2aa770f5468b4d0f87ae0f54687553989c2138c6b65537944e15346c6524186d60b7ca4247fd8ffa4902a9acc4f0b0a318aa07c4bb281d54ce2c38d5caa631ad434991db8b82476aa52d4a5006d54be2a68a0aaa5b154c4d2552b8d4651aaa94c0590806549e01a8230aa4b1a9c0a48dd50fe71fcc29351dd8d6a4772a8bc633043a545aa35c5b50c6651aa38bc69d0e2d5116a2285cea6cb0dac9b252458c664912a35c61528d5548e1c982d705a617faa90c6410939547e3bf87acaa3b0f5ca218ab08eef502c26247258eee1c92a8dc61516093b9e10e8ee70d895466303861516dd545e30a92449ac71a5c6b155158c7618cc5f152458d7e3b9e9228ee6aa27154c2a28a14aa231f9427d550f87ae0f54688550da7ea38aaa85c37b073d54261a38e528e8b1e2c3a285a2aa0f0d1c93447cf9696161c5b2470385be2d52256c703095a1f3c232482b86d620ac74355058d62157495e52e18dee1acc97055038b2e53faa80c55d0da153fe3208e42a9fb16d431454fba4f2499aa7cc2390be1135625e92fd1d95133626684d4a9ef1ff431347498e921ebaa29c55b0ca1358ea29871c97a72f4c6b154f5976208745964ff387ae3fcaa79c2d52615150e2a18d230a8e27eaa78d2db0a0148f691e92aca9df03c426d54ed89da493a1e5c4ed079540c681887e2897712ec237539989da1a4a25ac4b508dd15b62b69398a9d71fdc2bf45438a86154450a54e98d9a1b4c3588562a9cf49242ed54e587ee177a9b2c2df26c9538e1018600a9c312ec23654df8b7650e2a6ec2d50495536e2dd85de88bb1a8422e54d98d6e1802a6bc63f2701535631f85e2a99b519ca6654d387a251b2a68d4d10c7a18d45f154d19a9218dc5e654cf803e00d420054cd9a86161c6b74e6d8b7639b2a65c59b0de15326a6486350c6e2f42a64cd5d0c7a2feaa61d4c30c1a183c59c54c1a98228b2a63c54f298b154c4fd54c39a3a18645ac4c538d461a7c62954c18aa234d2a5fc5851b3d52f616f839ea977161467c54b9a97a52eca5c54bd9ad635fc2a48d18a97715142a78d22a97334d42a18d9281531a5405454b7a96e15342aa8d22a96f27ec2a48a148b4f03842d354b58d461a8461354b383e606a2a07c46f281e14faa58c0e30b55302660486350c6e2f62604cc090c7a35a2a57c1e9076552b631f8e42a6bf4d7c37953958b3a4e522b6c60d27e64d4441d92390ada1bc29f3c64527cd4f6e9ed8450a7f30f0423847fb89ce4fe23c3c7870ff552ae3258662a9532b7c31d8a66a7f3156c9fc54a78cb2198aa52c6b70b861a4aa51c59d1b2552866cf858915b9527e3098b26a93b16746c6549b8a2652661e68e88a92f491435f4b038c2a2c0aa4ac3c128ab015c20153998c1a4e64a2a4f4f8d2a3d3aa49c6b50d255246319863714c551963199464a57f1d6495f548f95ba163c6af548d897a199295bd2b70741522e670858f153d52262c78a46a90f35642c78ad6a90b0dec928548385be4942a40c6370e65471632191c4a8ff35bc2c48abea8fb500c29a4e898c663a24933547b8c761cca7f9cff324cd3ef61ea8fbd1fe7)) (q (ReplayFast.packedGroup 6 0x486e915921b085e3f3a9ccd589279d477632b9438a337043406451758b7a0fac2ed50178b0a51b22fcc5f90d25270e1bb89c280a7074c1c8402580a600943d5c22b0f5508962df82250bb938fea1985fd1b97196414548e981be372a467d4a31b3d233623780388f5718fc15b44d78d724e62014d1291fa2095c8b7402582762334a60863f1c7e4e0402980250052233443985bb044e01642a094b92ade507434e901707d2233c144959f09320ddc26b92531c76075cac087ab24721bcc3258beb2972089cab1954b03e609cc07180ef049616444744e3b835204c471d50178d6a18fc2dd8e1f0a6a50e429d86572b15401617d8e6e9c7f04ec46694c1119a00a401280532ade530c9f9883d108e1e643ba8e3f03ae5604acf4e3f835205bcab194c72a9632ac1398e269bcb09cc15142418b3e09042394ce78c7a162ca4148cd827623325e3c63d0c6e328a499c63d0c6e339a466c8cd126600a4029863f178e38fc6f2849a9c77026401b4bc7919a24cc029863f17fa38fc1fd8e3b2b4a15ac1848bc69c77564c04d8e3a9c7f00944668e3f1a0d38ee2b58ff6980f071442781f2978f45f48cd8293202d2336029856b119a5694184929123c645f48cd90171f2a0a4c1338af2919f18fc6f28e3b0b7a4012466c63f270217742de85bf026e15ac6038131252223345e380371fa221c44518073119d441622d917320020a74880500b81b2038ca59500588da04c493d4d2b813a5682603d0050bb92f1e6038bc71a55133e267948ca00b16fc1448ff79fee45d4805829922193fde7fb828f053a40127fbcff705264412770c37b06ee2e02750c59f00723b842ba4de59bca16f41f485da9bcb0274098924f1c25036e0268086805300942cb85950b061b843728029297255bc06d94c1298655e206dc63f0b761ad470f894b0d26037ca134029805218fc2cb8ea12b6208bc2ca86e10dca014c70f894b0cd6198cad680d901b6037c08a88730b76509c9498401100e47742fc856106123792014d5b1045e165c2ca86e10dca18fcad988730b764a4c2008e1f129600bc01480df284e47742b095b58612478aad9c63f0dca165cad655b18b2e1b9431f93812b5955e6abc83772b3d55e634a88e3299255e41b29350ab5f0374a7755ad92964c4c33155ab83920572ad4d195201e0a7488954c3a986153cad3cd310c1e2cfaad1c37b18894dde31f85dc804b04ec0124241a6060904149859090a7010c42940258df6014c31f80252b461ba411586fb26ee15ac37686250b3e11ccab182930b2256961028288a6ef06a49ec9376ab47068c01295998df64b5618483b4a4bb16ac92e40258df6014c31f82b72b321ba434385e1004a07a42b580890c4a11cc2ba9563053a167a012c0250352026496a812327b2015c01c95a1878200daacfcc930a9e32aaaccc5970c7e17742f185bd1c7b015c200484b96aa08e46bd400b82a2002c3bc40538276014c9788e3d034208ac02886fb0c7e212c45786e890971bec2cb80c901be037471b884b076538f602981a71c79565637d82b1076653b6167828a9c7b18fc37d92f10dd21a1c04085e11c7a00e49e194ec9dc34c0c77054ed8cfe1a2475786250a7652e296ac03500624b5498a80f129a73b2c01c54bd878e11b2029c13b00a551e619f833b039e057271fcbfd06d638fa70bce17253d38fea668d5f1a6a35fc6cf863d29a5385e9e794ec992f0daca5e491f9f2a466c12d914a915f0c2404045a781ba169a3eac2d30499124e16b865a80a7385ca3c80530c7e566471f85970bb61a3c24984cf115e1504a5c95950fa910568748fd1236241f420a916e915f025c457891f2b2d22be10b8097013e565c466800d115e0b7c64b44938d021a1c24984d50cc938feacc805128f2014c4398e3f0192566e9898664ab33014ca6a47d58d021a343ea5595a6fe562e0e885aa9da31a54768558186ca0ddc1d04e1780a618fc70b557b85f60d02ab5c36525194a7e17d929eaabf0d9c946434186820ce2a9cc56b24b951e602993ed8c7e08ac2f14fbb88423eea6bbd53928f235da750c6e50ccf199c2374d2b980e2ba25e3c60f178d252e335958b0cc5014e695863f2702014c04b894b051a4fb475054278d0a0bec98586009d433a84a0ec00d125d3a8604b8d2b1d4218fcacb93809d4338f4757894b051a2044695863f2702014c9788097005200cc1f483c30f423a84087884f00725074a5c83092ad6335aa0ec6b50a76477429a82fb19a14fb61fc83eb1d42036c11394269297252cabd881125e256524a5cd2b0b7618fc02980970a8215ac1fc83eb0a0655ec4088ea101b61994335864b0dba563c3498e6d0d362ff4956883b2472252c5d953eb8d6e562434952d38c7e08ac9c04c33aabe30ca64bcc971c1e34d264bd59b107a211c3bf8775055218dc66d941d192d34aeacc828d012e014c40893ed0bae089c09d8e3d0ad6085c1e692f1013e199432593132afe4b4c064847507d21e8469594b92ade23a469a959b0d3a4fac37993fd29030ddc60653eb8d2a217c430877f107e4fcca6193eb2b025202474c2fb279e1ae4474924e9a5734acacdc36706d631e29f6c63f2b2603ac07695849a5734d4978809f0d2a1a7483f92ad107a20ec3bf87e524721bcc0df93ed2986448cac087330c6e34aaac0c6d50552335c16f8b3ea7db) (q (ReplayFast.packedGroup 6 0x38c015815b07163c4c7ce8357040122fe4b395ef117e182c45e48bf9f82039401688bf049a3d8c11c834711ed57be4bc860b11893f0672980e701ca00b4359865b04a63f042f48f62abdb039c07286510cb5384e3228e12abd71a1418555e98c8a176aaf3c6431c85579631a858f0e65525ea4b9266abc7184ca2c55e19972162454655df953e162467c55dd8b1e2a32a99d5331b39576e56d85891b394d761bb935d2b0120861eb92668feb1c5441044e5a64e1fd205bc0b71249005e2728016847b0af411e55d9816e01eaaebd3270f7157562478deaaba716cc75f431d820a0c72a7dc63329f5323e1bf8c8e9c0b1a8c70255d18aa628a2ae7c78d0e61573626c866aa7af19649eb54f98d5653e2ae5d3250cc557269f8846c8de31bc491855c786ca4942aa9d5532a8d083616992e70496083418555c5843a4e0aae1c33b067e073c09692ab02b937961b38de49093007c42455c1809e03329ccc03504954d6617e830aa337164c1fc8512a27f4e6401b4eb186fe1a8c30784fd1d624fca27ec23909f943f62cb8d509a1b2edc6868273190d1fce3f993591ea91fce3f9825b04ae443a3f9d0fd04c244fa39ec05d00be018c789407580ea098439e46f58d4e1fcc37a4047808e466aadfd4d3078200e2a2cd4590a9e525a771c0570a251da61bf82f106b51cde2718ee2843f1da439b821eab7b19142f1538d89ce4e32addc09b05a24f5aadcd1b70bd6450284dc0930122426a9bacc8706fe30ba95cc03f077611f49ba921581f201e28cec1b102121cea8b5c2d1051544569188373257144268849115233a09548a75109a212098c12c9138a213442412e90f4a2c31a642c68732a0b341648b085e722d541662f585e924290886020829d044240da7f5cfeb01e901d601e80749f0b099c03e4f0d807a01da785cf0d02d6059482f4f059e0a05ac0b290589e0b3e1478548ef9e0a05ac4774f8582ce3e12782cf5102ce3c12adbc251049a0ca496555b3807602b2ad8c11b02a156ae0d7816501d91cf639e82e480eb098403a4e9183163a42ad0c3bf0952104aac5c03b00ed27e628e89f8aaf30bc41ae4dd1822a3742ab7c6470bb5558e0e89254859b04240f0420b84160b341255557a72e012c06f9264aaab1abc358952384a203bc0b05501825256aaa70c0550239532e21284c4a89b0f04a70542580be018418d53e38dc60ac29a6c64305614d06090815ea64b0b5412852e3839e0582173c10305ce01e293cc6b12a01458e2c68500a1c31704300474d8e9a1402840c36d289941464dc855317bd1e1e4da87869007168c0be933310054136661837f18d5412e2c9849c90c71d7c43150438c964712167c2cf07293f0e277853a9e0f0da43994e858d2a0da42c793509cb70d146e24d698df60eca4ecd2770a691ffe02c8d2a8aff1ffc2bf49718a8a558c707496b8bda17a48e947118d521c4495949639b7218e46b4446388c614d24afc3bf0952018c04a81b50e7650dc06b939f275a1194a1281730165252608584c685d30174174493fa596093a49ac09b012e0abc451492f89461474992492589520efc208490d83660d621d4c3a90dd123be0b2904291731ef41ee487fa0c243847cb4765896207e43b244fd85e20c5a0efc64b20fd03b608081df278e01da075c3f326f503a693c91aa80cf1a3c340833e801b22e40768971268203b44b8800d125e54144a486f701d2019c03288ef121a249407586cd10fe052427e934d2a460dec836825f1e1d13f6034806700ca3c1c8288265061240ea075c90d124a23bc0768971001a24bca82894909fa03ac074806900ce1abc1c9934d06f645542929048921b23bc0768971001a24bca8289490dee13f4034806710fe052449a87091bfa4d344868519209524d60768971001a24bca82894911de21fc0a486f7127e151c971890d81da25c403480670d5e4d3482386c7209923561788373062d2256319880f104a396ca3982170de309c415840ed921a258c34f955527c6203c48689632aaa03b4378895f270a235449a859b19e64b143258953112a24924a9c6430df6198a49ac90d12c61a7c006892f1d0a156449f887f0d86254a378c0ed121a55544b1869f0d8220ec91c87e5001a24bc032939b126a1bc49bd83cd07e624fc2c589d91d0a150428046f19f86532c4b540ed921a55544b1869f0d8220ec91c80ed01d6019c4a4896b0cb6193437890810a4a488a85dc5050d252436032800d121a24bc30a955712be24fc85d85bb26f64e6c8b18949079a24d4707858b2ac720f43f2887c921b01a42ff864b11c60dc4ab188ef10d22432ab1c06900ce1adca6c868f0685555e30a895f2a9718fca7ec3f324c54aa674d828a82e307e40b892a8a16f128c85b547f8186555a313c6330c4d51ce31994fca71751cca3f53638dee3a0a933c63324cd386e3228e1aa06f03f481b42258c8e0892716c1211c593a2e01a8e8a828f017c0a3521f80be487a958c05f26c51f860d692b0831306c40c4449780be4e2a24ac4970dce12523b2c5ed0fc21d9218ec435007e01da002c165216e10a493e87a30026001418e547b8d2e51eaa61c293201d52ce34b8732a91b161c38e546d80ae509e949813ea7af045c9eb4e059c0a1b02805c099012e402a24dc097013a126a7ddd04f1f623eec7e8541d82ae14ea9e7c157067d) (ReplayFast.packedGroup 6 0x22b67f28f331e8122ae18486cc914f18f439948a39ba2094a44ec36d06ca2a3244dc7f31349224644890ab04be3cba448c26504b23cc2447c37706f6305a3f9cb2f03ba291a129c7f31122094c44787f31122094c7a34899822a0222449c37b290122463f9826304ca09647ad488f84ba3d0a446cce501562a8a43accd706da0d945414833832248fa3e8c63917791cee1b5836d14ad18b61bb8c1a8afb10a420e8fb488cb16342c78d4686a71a54928429789be151427d40a18c8a1f42011c96f0e76006c2328097005a008c0178e3b0b2e1b84372813b0fa602841a982970afa3f841b386950e4e1d8c49b89571da625822bec35312b6226214bc01b005e101c04e809b120e21d448589051226154c27083d70c72547422f91890fda085c14b870b11950d4e4878e0311b21cec00d8465012e00b4011802f1c76165c4ab893704e60d9c39d801b08ca025c0168023005e38ec2cb8e030afa1f4c05086951c0e119404e809b08be025c39d801b005a008c0178e3b0b2e380c2be80991d9a18b42d883530bb91f7e91992a324611cee23287d30fbe22344ad88990e76224c447889b11222274139836708be388239dc83301421a542be87270ec6226439d88a312b2244c43689769147028430a88b711863b4c45548998142236c30a88a290db09cc436488d8fbe380c4ab889911b22234817890e911b24dc436c09d012e026c04c80ab20063fa422f817312350e4e26983928fbf190404e80970056006c3ef84990b2604fa419c36f06d230c23efc4d3014224c430c88bc8fa7008c04b802f003600b42c187d31c7622623e9c58912ad1f462c983f909351f0e1f9938c8f53242c482845f12351e2e49b858712ad1cee05089390c2a22c2385c0970136245a2becedb11ba2f42232c0e301b211940f944698db61dd4ac04465a142396c016895b003608c4232895b01b2027404b801b24ca1bec31f86e9048200e2232c0e301b21f0a20cc45f0c6a53dc2be4393813a025c1f7849484ef190433041818696425a0b1c6850d1e17ea06bd0c302ca416a051c42f0fbd0286050897525c2035c45580a30612039413b80e30716035c45688a706e6060449a40d788d209dc01180e301ce03640728feb04be058c1c9809d0136026406b908b226644c42bc890b12460dcc47540d784ee008c07180e701b203947f5825f02c63a9c04c83931bd2017404e8097011a035c84990911fce40ac84784ab085e03e429282c50e16249206bcea704ee0394071839304be008c07380d91fd6027406b9157209245542bc8525085e24b4a82894682c7039407183930136026489a915b01ae4252051c02301c6039c06c80e51fd609dc04e8097011a00ac04d809926d61bdc36686b102c616bc32d841904be44bc8a69047228e3fec846914522a2179c051441981c6039c2d780e5072622b445388ab116e22d41b993ae84ef3f2c850425384be099c13290f2840309cc48e40a781ca038c1c840a18142029c4468e0301364b844bf88c5123a237c1398f6f05be24ac1a28f70814f4154053417f917e05fc779828f1ded05fe14982991e8d029e050809d012e023404d809902fe2234100886d11fe25fc4958ea7123a094c1b98f271ee63bec7cf8f811e1e09dc139827901fa12a41df81b50236257c3c5931d08be4d1c053817c8403028407380e50402196c37b863f0cc50806072863f0401094e04d80991eea23dc79442018b761abc30093972701060604b809b220905fe04b809b1bda0a6a069c68526e5028644680d3014205fc970897c82ff034c05082010bd605fc30592e1118905fe07280e3005a25e44898fcb072224a41bb824d1ebd034e05080d30401035e1ab890306f62382069c0e5005a094c071839501a623f44bd891b0bd60dfc7af40d39d4e0394016825301ce026c32d80d301ae05fc2f588fb06fe24520bfcf590c463db206bcf730c463ea2069c0e5005a094c04e8f9f1e2a3d9482c831111f5028607280e30142034c35b839481a7028407280e3072a54244ba40a18bca0804031809d012e0234017801b013602644ba89671d4e3bd42348de908323c0c7778f091e363c542bc82c5095e0efc0698f1701421ea42328f1f08ea11f4af68f11088a100a050c2c50af20d5c3e987d101ae1df49a3873b030205fc05080110f7d034e03180ff01a515de3e4919c8833259c9b58ea71dea179404b809b013215dc7808f2d1ef60d5c16284190f824e7c73883091ea5106604e8fc5077e12a4017801b0832104c28e841b0842486c7d987a78a1e10122bbc5e5013a00bc00d809b013212bc29285771e563ddc1ab82c50f4e106420b83b908363eb420287fb12991e9e04e809b1eee025c77e87c1273e39c441945778bca025c04c87a70f824ccc2bb8f131de20d5c08d81808aef1e9c3e2927d0a4a026c04c8f21023605541bf85769e2717943d39389095e06ec031808d01320b14051939101fa3c8a77ac5e5013a025c046809b01323bec7cf8f271ee611a478780a31f4911a607394b0814706d408d83bf095214942bc8de30f4e11a43e087c526663bac93e818102fa11940a8827704f2028c053921e92cf1abca844577813602647908f091ef61e9c2bb8180917f3bd47a2829d1edd080645f820112e923de1ab8f9c84031abc7298347014a0394016824b1ec60264794809b1eea)))) (q (q (ReplayFast.packedGroup 6 0x1ba27e2c4e70a26015c2018033078a0f0429a853b03a24c1c0ad91ad00724aaa70bc2fb1c2d3f0695783169f670bc49724fa98f1253e27d2c4a3098d3e7e9ec81a89dff05940b38efe9ef70c2419f4005894600127bbc1af03c13dd63478303060249249bd4f738c665522540c3ef2b7929565408a5506ca294a540c36b06ce2a027b8c36f06da2eca7acc36f06d22e9a722c6991c893a7e7ac8e9f1699027e04f8905207a0a748294f6f803e00c409f4f6d81be49827b2c031006a533c70984049d3f3a7c7ac83d116813d8e09b813123b53d6e02b88a09eb34bdc74f45579d961252272c4af0a3210442728556887310e448693c71bd139f62558e7c9d87049ca0047f589fa1fd4a7c46298c523b0c1ad4f5385f64014a524f499c1255ba7a3c04f288d3d160878f43809e031a799d58f29a61a4a613c901184d3cc631e863917dd3cbe018801d04613cb602580869e570da40544f29a162172c86b4f279c12177a791c3c908e13c862c994fe9e3f18e43198d569e3743ec12f8f529e2f1bec78ac6430cd53c4e1eb91aa9e2316eca724f0b8dca1272784c0551cb53c0e0ee83a10eea163c36d4ef183ba4bba738c615043a18ec16f85cf288a205c3ba876b284205ac1374e198b8217ea1abd1bf22fe0d5c84f491586da0d94545430f861e24542a98d6a9be757446bd428f9ce240347fc828f200d37c637183ae922b0c3c6c945b78b6e28b2476c1cd270d16dea898a0a8a4f1a0c348833c88bb03bc12642c9838207b2161cdf31c3101a60348e6a83fb0b0c0fe42979e162452121c4e7233505f632385e082974b242ff41438276052c0a186b50d6e05f46bc8d9928ae167410cd04d0e2d05f6969814b043205f41218bed0b3a39945cf42438d6a08640be8ef102961abc1218ef328cd090e70786950d0225c41e685db0c6211741b38df1197105f60a582190d6a1514778414b8d6a052c659414da2de0c4483e414b84321a6c178837f02961e3c42f83170de608cc32585fe82971ad410c81431b1a1e649698be906ce1da41398d9082871ad434d8143107a1b0430a8b5f0d364ab42a28b54828b0c6428d92b2828708640c586950d6a1a6c3cc87e511da3c0c29382f106fe050c2a284df1c1e3ad438b923d25ca20ec0a6814b0b3a16d42db878d062e0b240a286d9052d05163b4928d04fa090c0be41438432149c35a88ed1e061e6478486b517d208641bf82f10316544c50a8eb50e2e48f40a281430966192c401928d06ca254c67a4f098fca1614270951309f5149e35a82191e061ad465986b52a26383c10c85270b3a32e2293c4df10761fbc34d85270292276a781cd6b1956282c780c37f05e23bf60a4854d1d6923b63cc821911da35f477bccab1deb09cc178837f06ce0d6a778cd6b1ade54bc34d8e0f10761fbc94d8a0a91db23b4778947b0f3208642c28cb90ed209cca3b4ef18a8a0d9c34d8b1d2a2e331a6f8c83b0fde1a6c94d89da91db086435a88ed06ce32ca476c7990d6a364465982730ed112b630a8b5e87b30dec64b42198d6a1adc62c8ef527e620f43f28ef118d604ec6278219079f151477742198d6e3bc46358ef51dee4fcc41e86b518b21a5434d8c4f0a8a137c6378e89079e0f645c58825101e23b44788c6f0b6a4e0ca888c1725ca08642c2827305f237c425694729def1adc7788c6b1dea4fcc41e87e50d6a316434d813b189e15147778c4518de51647448c39079a51a2778c6af004a3bd49f9883d0fca1adc35a8c590d024f9c6228ef10276313a77ac6b70d5e1a0477a8ef718d603ac0124ef78d6e3bda77ac6b70d6a31643408c4f0a8a383c41e87e51de2311477a8efb98d63bde30a8b089deb1abc779d3e700493bc626f85450d2a162c27c83cd07ae31ac2ed86310c8e11745c58367182d3bbe26f83d70b1613e2776c36b28f53b86929866a9db72b742c68d7e9d9b52fc6bf4ead82220312746c6491dd939de3478681067506fe25281bf0ef139ce16b8e8c916322c41bd837f13a139c673891770532443a738c29d0526441a6e0c1091b8139ae101895e9c7700fc21a89569c434e24417494d8852255a461d2cb0499216e0269264892f0af425184270bd625343ed9389279a216a212c4a3035e059c212851d092e003c461449782ce10940d7851d092d20be251841d105d381e21d899c8bf317dc2fc4381870225326f6c1b324b537a6080816b00ed125e24b84109b771c8c3dbc74f0f6d30c620e88a898370d9488a4aa38dce19aa4e1c10505d125ee1df841280171f6c3eb9369001525de0c5818292cf06c415f877892c3024c16293908b5b12e42d6495f900e39ca4acc1d102b9255e0828078929b042c26441fd812607f24a3d4c112735314a638555141524de185893180aa04fa496c4e70a7d24a62a98d789247099c13091289237246c616837f1909246e1bd8377183118b69ba837b0c59245e7708b8306fe2e4a48ad0cb1e6a05a48194913911e55c4615490783de061c0ea4905920a0a641478fdc920b3f5c149903e920741445fe48ffab12388a47ec8fd21fe0afc88048fd85760b1488548fb806a083c9bb840691ef0ee473548eb835e14740a948e18946109426448dd80b2101a46dc0f91d5923660828dba918739dc24b88bf8026104245bc8b704be09647a448b7a1ea09947ae48b599ee55d2458c9c31389) (q (ReplayFast.packedGroup 6 0x3f347db921882c71a3c342868b0d221804a798162a14b0d9c1b48a56a10b184c30c8b1e8afb48042be8fbe94d72e041b78a6a9c9b0fcc2af86cb0dc61b947264f6b847218447b550278c1609a270ac6810d06157c70a50259d622e2a802c5bf04061772774c47b02f1391e9338e470c4d3b960328dc49bcb2b342ce8ac88edb08743b68de49daf10142008645270101960328f2c9cd711fc021841d077220bcaeb83dc9bcf379c4174e578d7214ec9bf86890d22135a4bdc6970d323612475c4a108f61314a0580b08ebb1af418745b786ca4ffa26bc4d7227d0c3e18785b6878f0f1c292851b23e50f1e8fa851d23f50196aab92e100c9053e1e3900480cb555c025926501be3a6408a80d9029e080c032875d26da113417d85f909d63b0c2b2475d8096499408a8664829f012c0329253029e008caab926501be3a6435b82fb26da39acaac86038bee1992253c54516bd10961bd836d1011105e30187c0866f129c264414f8892494c72b8337028223ac20b814f2452486428e8123214e049c02592650e82037c8138e99031a222c098898c882f059cada414f91d6048c08c8e57066e06bcaab830d0892106c0a793690eba105c8528cb10e82409220bc119035e0c340a787470f92042409381230606080c251897b0bca105c209851d001e3ba421285f9245a0b048d8497b9d4a426c8ad48eb866e555c1868e570892494c20d820300ca1ffc4bd8ee91dca3b5c01c931502ce128c3ea85e511d525eeaab804b210a4992475c97b0f8a49f4475870f215125ee20b897b0a3a489a212c1af09461094958811b21514216101806501b2037c84294c0866f555c860833720da4d24831433780ca0ccc0ba812106620cdc76280d91cd54306aab806506e243040ba812106620cdc06c80e12b7e39aa860c30920c5421635b8e989fe304849fb815c9caf5034871925321ca128c22490e91cae012c10180652aae49943a090c1061a036406f80f71fe23a6404786b72982046418181210246049c81c90850bf214740da90ef05824efaa60c30712bd52fe14582b2a963142493853ff8d2a4ffaa52c4bd08d948ee6188de79bce374a907d26f17d5200604888009a8f146c8bb412f839604ba68acd151a8e0f546b05205a46648ec9fe518ba41e462c3119204a93f01342035481a3ce25ac8a74ac7958e16342c58abaa4231634908547d86de2e6293fd27f22ed510e2119442a8cf024c15d9390a8b31454a23d4b71a69510e454803f2bb150b60ee935c845b191c11682252491501e2c583d728863c4a833c5190a36419a5eccbd91aca18f46014bd98c7618e45ec54018c7618e45e853e1a3361a3470d4fc19f820e821afc27106bd4f6634b94fa8f2f0dcc3cb52bf955616246944193a57e064a9e3c377275f0e84a0393f2a6733a94157422d845a176a66cd3390c2a186466c5339a93e2cc2116ce09045a178a95bc58d02e613842bfc57f2af123fe072958911fd29b61bd92b685d70bac1bb8a6c91ff1ae499c88fe94db0dfc5364ec981f23b229d5c7e5110d4ea6675858d153d4e7e347830329cd4e1e2a98d42a6eb49942295373944e18cc51553519af218cc6be4cef99de19346784b23963e18cc5915347a7563412999c1dd15190b1616382c5225d4bde6828adb03ba28aa977c44526fd4b6e1bb8716a5971a143458691255138fe34786850d161a4474d8e3ea5930dfc95952bb8b264a9a658c1ad196138be31c8e2ea0a3045c82850078d4a401a21cc03f087116b60e985ac892f097424b442582121092475c16711d5238608488e08afb109c2be52b58d6655526f2c6371bc91cde2c387369f0b040c7c252af838e07ca4a4c4a712913a5e12d8e969863128c6184e198d6a386294dc2ab256909069988240a4c303e4ac5521580764852870c6b521c1198632086609e8b06847a2525b82225752745c02f1d15490e319954e8adb1a542b6523f8c865652389c6990e25051e20e8146825b0c0c09652318c860ada02dc4bf00b53fce3198ff29ac718e46b14189820e062290fc6a72535198637b8660a35b184ca1651ab8c824ea28cec6fb0cd50676087819ca313015495d4cb181f632c28bbc1b52b61456e127824d061a0ae49585157852656ca89ac2d11bf520e60b3883891ef108447b513389a2195c332486f90de4732367c6f90d9d44c616982508dff156c7e286fea22b1ac42ad86ca9b8f190c6e3510f86e63b7a883d2850d0637f2882c783062d440e39893bd2af113f635584fca1ff1bec31f95cca1f708148b550f38b2a4e32858c6af27c24cf49c082d5272d42ae9c294712841425633c83169dbf0bc476f4e118d323842849c58902e653aa848c6b528f9423e0ee95809c5f162c717508b8d6a139c29a50598d2a4d4282ac7752a15414e2d994f8a0a312e47395049a5b6560281fc36f0e3940f61fc8872a05f184411c9168a0571bec1d740d781ae3e2a10fc25503f20a74020821ea01b18cc31d8bb8a00f16e4881500386de02ac2c7924305513f6e34b86991a3524161f7937a8a87150c68c8a0b0a9635aa3d3c0570f4d027e04f89051fb53fae2dd94929fd314ec0909546863708e40a4831a9fcf0cf419f82d311853f961c691ba9fc342e482381651eb93f761a38dc48d9f0d2c367475582e60da40ee837303261d54abc46cf86161a1436745078a0e) (ReplayFast.packedGroup 6 0x77c35b807f0bee02e43448c90a6c30dac5cf40b986624f04aae853f253e0e4407a83270dbe56fc01c84d9126e02e4237407f8d6e0cc412382492782008c9b08e19287200dc346953b2aba0c9c07a84d900fe11440348dc486631a44198853ea80750fc2fc4cd980464fec29e868902b2135c66c80f49d17077c9e080230bfe536432c868d23b6557407a84d900fe015c2284cd989b250d23c8c0211d15077e0ef94b719b21e442ff82470d6e008c692c5fb16af170475a479183be1e445ab8cd98c96349483f479183be1e442cd8b5719b24b6cac5479183be2d5c2ff87910d6e008c984cf630bf53ad609e8eb4a10b28e430a8a8e9a4b348c68dc6190c262db25abcb57210a185469285451a35421659d85451671077e0ef864b2612336491e8377210a324a875c613163d077ea7281de97d70db452a41dfa6122fac2cd81df261217fc12386b72806386435e80230ad6222c19394e729252fae98486bd00460bec5f590eb048e17dca9c868909ae1af42b5853d064e04dca49c1ef2b1e432a875c6bd21a654e25f5d30917d6524c3c8c6bd0ad607bcac790cb21d6439c1908790a927091c70c802329cd2fae35e8beb0d1a15aca49558f9136185430c8d2eab172c7430a8cc2ab13161465c5579826e24da05ac643016a08a415a4abdabca523455e553b8d1a14fa984c541261254ec27393cd09ce524aa9dd30929cb3864011813d026a476ca728036a9271adc29a53cd911605649bc530996ae4ba66978615167d2d5e30c86130a9e2d5a963c6e70dca198a869c68d29b1429632b85fea007048c0c34ec38c7a400a75ac135006d3aae16f941e99230bec01181371ec61f2c556c24729b12a0e325923c94af048419f412d825a51e24e9c58d15ad262e1b691608f973b0ca494797824604fa1f3c4eb07cd1e4637790d28b93050c69a45a3838a14e697481ec828714e461c85a30286324c6978d2906d21bec34a81731d7a18e43198d11258e4aea0a1c1431555168e61c81430b46262c4e98d2f1a3234a41b4869509c205cc75e928d0f3620fc3c885c927e5168e61c853902861e5c2d187ca90eb54ec68c45a39c1e20f43cc83690b464a323e5ce0f107a1f943e58c8c900b0dbca3d47cb910e32423cbce0f107a2a0c1bf923d0c96254c3cc90a514ae1da41398aac8a73050c449887518721e5c6498cd71a5e2aac29c81dd13f51e5e43a8e0f192620f43cc95791556168e0b98d288a730bc435183a1275e29b49ae8eab0f2e3f043d686070c2a12cc28d87cb02e61e642d18769100a4f3498441438276251c61c8c931a5e15ac1bf923d05e23ad40a08e650b36383c41e8d230d461a5469985b50c9a3ecc69884dd028614e2abac36728f5348e694859d1a4555c6061859703513af60b985891d79505e1bf82f10d3a48149199417107a20ec4238e6503661e643c6877509661da418b941f020e07f24c5caa90aa6262a4e9cc8d0aa6274a907c6a90e664e9c3c7885f0b360c5c18c86f304660504325920e9127224c610889306fe31e2834d0691f460594869541384e6504aab7ce9b05113afe34b8ebe8ffb05cc27187fca827117c27181732826160269bc60f1a6d1ff63fe8ed2a9d7192c1399472a837027c0b4817ea17f139ca9850af9556163c6884f879f0e0e6c7a050ab82ca095c8574f059e0a42fa813d41b0f352e56a758c7906d62e5240bc68d0c091dae10e938505be205c3b590269caf0774855400d801a395a26bc00d09ad46260069188845b003411648ff801a23fa9cfc00d273d414600690509e4f00347934f75801a3dd27a4c00d1e913d960068f649d87003476151db801a476aa98c00d2a613d8e0068f629e6700347994f53801a3d4a9b7c00d26dd257e006895e8fff00343ff4e73801a39ca9f5c00d27d538260068e08a7af00349eb5557801a56ea231c00d08c5555600695929a570034695554f801a565a70bc00d1c2d5526006958ea9f30034ac444cd801a1332709c00d1c25492600692489d1700347454def801a37ba42bc00d10ad493e006924e81eb003407a4037801a00da275c00d09d548d600692349e07206ca7c43a386da07741d14df586da3c0a54bc6a10a8a37d239dc73b152e0dbc5d4554386ce02a23e8c63b0fa154ee2c68aaaaa5f0774404551d8c92395298fce2f263d3b1e2a98ec6aa2f1a8c05455138c7618cc5e455098c92030c15a54fb8d464ffaa7bd23126560aca3c8c2f10d461e42a79c6150c0e2d0a723c45f1c8d3b1e7178ec6a9d70d9c1b28ba89a770d9c9ff4d219a4254ec69d53f59e264fd477743e787ce1e52a04c041053207ec05694090f7d48ee292923aa9cf003409b9590a9cb091caa154c782420572a62c3b907b51d961dc87649c23137c70854c18456191c479540b8df610229dfc63929194d2637283b4a56f1bec95d52b189be3eca8b6d1271f9e095c8b6522da4fa42da914c369256d0e9e1d386e8a4031904705423785e208dc1be8316a3f71a7c9ff51f5834638da8f9c55f22b70d2c3f8513f8c164cfa860c5990dd1429e0bf8ff702d2027a835c891216a3d0412b90bc9f6f0d0c348853a802f15c400b43c7878e41aa7b3c0c30c920ada074c6390b6603a26dbc2611ecd34f61e3906896fb0d9c1b48a6896f32de45be8db70c2e34f25bec6110c1634ea5bccb4716f218245be457d8afa))) (q (ReplayFast.packedGroup 6 0x55140ea8338920f396c11383451e1243fc0118f750c7e1ae44a5890724ca49240ea84509f073e0c0ef858b0c1e356aa57d4c91e9d527e3f287330a025342a49d57f0cc5515e6f9860f2a5a3e0a73bc5bf049a39da6f5d59b1bd53e0e6bd860f16a9387e35e805b0802155c0118f750c7e498caa586b729ae44cc1e683e520fe493ca668e1f0aca0c3c3128e6d09ba3f243258f829c3f387c7e493c1266a56fa9cdc6dd081117f635b8659049217f283fc06526793e0e707907f107a3e0cab34557920a16f41f784d3099e1d049cd44cf892a133c2ab543fab3603124a5c3450242252aa0ec6b92839509e56c81dd145110062008de32b4d502e18494d4a807513c15953d7826a493a9eac6fb06e252ac91e53b58d1e4ed29e6c9711485466e79680db0bc5241e483833a9c970fe4725919aa76b1a044a55393a49e16f470b4aa99552186452052cf8b7e3ad2949d253281541464a98f1720a240aa4a5c33f12960cf27a9c7d5120f55fc4834de38c3218345b7494ba00a1f52200c6bd00b618fc01186b710e6535c2dd8059080215a4a5b894b22ea180412380650c4a13024a5c6bd00b6009443994d712960164a13494b88021af49da805a88031af402d8de310e6535c02c85bb0d6e18fc01185fb259e10048ba84e727d61b74adf884f1295387e2dd80231c2d378e43994d700b216ec35b85e50c7e0c340119393276a387c8ba8601048e019426080370b4a4fe4a1195bf0c42046432783330c3e378c23c4e1fa76a21cca6b80590d6e18fc0118e1f25261584a5c933d00ca18947a953b590e6535c02c85bb0d6e008c1fc83e90ac252e4300824700ca00dc3129558a7271bec43994d700b216ec35b863f004617ec967840122ea139c9f595bf0712141c335811502220902200c6b70802387c2b58e19279a14d2967c87329ae0fe42b58947259e3cb431252cf804621cca6b805907d253e42dd86b71cda55cc03490d2a4e3057419e445786d60db45314047a30a011c22b4ab78b162ada8d6cbb506ce3212643cbb706ce321a875cd090c1e2cc2860c035004208c2837c6070c2a18e45a74d458b1e351202dc05b1a4b54646928b6c9d1752746cc4e1d8b1635e26f8cd610c1e2d326c4ce2d067134dea448b4e9a4b183c6d44cd98ab2139c9c945378ab2139c29b4c919be6183c3038929134d2d5e8d694f3235a34dc5a049078df637c433145f7a1d62c5202dc05b0bee0e241a2902a8bef016c48385f70046254c9eb83451c6d17ee32b85fa94ab1bec32586570cb248f407a8371295d24dea63833e920f016c78b85f78046396c7848f2f29c2476ca6c45078df6008ca5380f483bf162c5a541d587120e1c198405b80b6077c0ea85a50a0e139c2ac95631115141e2d285070ab211320eac2fb00b6077c35b802303aa17dc26984d9027a04d409d8f4724ca476c48384530a0a09043494907804604f409a91db07c62ab475a45f783be016c283813d276a213c0ea45078d6e0bec011813d026a476c284943f0d2513c6541866483ab0bec02d81df0d6e141c0ea85f70a0a143c28686930dbe508c01c84f108dd2336320859307da13c20eac50703be016c84585f705f61adc011813d03aa14242758457048e3fc41a141d5a59e1a4c0ea88cc8bef016c01186028a0f008c0ef85f70cba197c26884d305f6016c35b846f0072180c28386928c07170c5ab45f780461adc02d85ff048e3492294cb5f0c2a3632278c4510e821272260c4eb27d512b61b695e48663134426c80f483ab195c0ea8f230bf5074e0e98d8883ab195c26041d38c2a2d7203fc07f16aa18546bc40d3aace41ba03fd4570a8a12b202dc1df2266016c2d2807e80b70bec0ef805b00fe034c0e986b70bf6091c011943f2806135c294943483a7034c301805a81a7077c02d824900fe1adc01184d309b203d40ac81d3067a11bc01c80d30bf6197c32e8c912181034e9bf854103be134ca66830919223d1c9188bd3030e3d3a02dc07f0bfe034c02d407f83be1adc03f84d10cae429430185fa80ff1af403f856503be1adc0ea82fb0662180c49b8455089a50d4932884f2b7e500c403927086631af403f81df0aca0754a6c85c108aa11343a0949f0c8219ac3728ecb0931075617d81df09b2134c35e807f0aca0c3c35b802303aa17dc12384d509e22954483833094ab1a4c9ea862489e3077c35e807f0aca134c26c85f703aa135417d86b7064211bc01c869309e2241e0108906926f1adc2fd490787864dd22fbd4d903ab0bec0ef84d909a61af403f85650046170c2e081d509aa0cc6a73893683ab008c0ef84d906620924190832703aa03d226ac01d01064dd20eac5c10b86008c26a81d529ce07ba26acf6320050cc60ef84d30bfe197c32e85c10b861a1c01186e929ce16620c3cf7114a902e611480b5809e48c203fc1df2266077c9e086b700463a2c1248247066201fc2fb80b90d12135cabc81df1d161adc198807f0bee008c123824901721a2426b84d5120e54e466c852b09da13742a08dcb27820c8464881ef030e075407a80b50d2a008ca498e1caa730fc424a94e58e821142a49c7e5299a2f4c39994e709f62a6a483ce8b03be1adc198807f0bee008c123824901721a2426b93c12af23a2c124802303be136407a82470d6e0cc403f85f719b202e429593c10642241c74582490046) (q (ReplayFast.packedGroup 6 0x18942cc8e2898eb2f0429c8f4e88e711cc5d64bc1a8c248125c7cde3298645e2521d23320aa211a51bc9f3135a3bd44e845398a722e343198b8e8a7318dc31d8c7488e731f477a8cf0828b11cc02d86bd069a051214ac735202e3d3c9d2864b0a8201fc2cd909083a74034a328d0a828b074c51b84730a721a8c02d8695030e0bac842838d01521ccc8ca82f10a821e3c42f8317241e051412e8a4283a70a5423981871bc6016c1c681430e6a360c8bc8bc103a62f4c2698c51150719942a08a8283a70bc434e86950e664e947a78ebd0f1e217c2cd8541028a422c0e9507b84e62b9a5e0cbc115f90a5623981871bc60a5280bc6950d3a1cd475c4de3ab4a38fc18542958e6a016c1c68d8319ca46548bc82f11bc60a5429b4de38d3a1a540548541241e01fa6c1cd671a4e465416f8b1c97832f041398c5c8e6b016c39a86fc9a4f2c4c30a8c84926324c418547358c2a246a239c4730e6a11cc29c8a37210a1a8c05485410d2a0bc41bf93a5241e379251bd49129511cd6842903f06ce1854531453980b628dc30a8a7a88e7360c239453795e618545fb44738a72050c6938cd517a6339435180a90a82011c1848135027a0c145e986950e6a1d6435180a90e621bec6f185370766075ca068473033114de0a18371260e4c0c9d2809f0b36146c29b85289bc71a546f14473a77a1a5423980ab0ed209cc75e8d568a731bec1d783b5038a016c29c4473804632740558473217e3bee659854d13b5378e6b38ebd17d9349e6938d8386de0da46b349319e5e24c26b3cae50c2a2e82693c6fb0286349c7418bd29a4f33943518d269a73551c34694e32469349e02d80a90a8201fc35a8fe91ede48d268fc54100fe1ad49bf86009a371504aa24ce580b63bea57ec05b15fa185460c4cd58df63a0a581c05b1606311a620c3310cc92f86a8a8be10c6e360a539ccd51882163c5394cd58b1a162c5384a41948216349774ca18d6a4cf24e9c9d31af129be5378b54976b2ed4647c61515cd317602d8b8d0c2a2b8a628c4d307da1132621d43502c611344038406808f4cec0234c3780b6546c6284bc180b631d430a8b0e82872f040a195a6986b163c56c4c058d421a8c62e4bd58c7a18d46024a979ace2a5c6244bc18286378a5bdc5871b352a5e5ea8ce5152e328257bcb7b161a2bdc5908a9716651ceea0182b08a9f043c159414382861cec2a792e8977f544c5e286371a712d6e1f582fd1d6910ae2158f9c8a9f153c9698d1a8147028c83d8fab08663ee2585d59d1f2610bc8e64b05a39e10bc7ca4aa98222513a4b8c58f0b12310a2a7c54f02861cee31f917529ae008c9eb4613976a342c77a8c848bef0dbc5da454f8a9e184c30c8b0b24664a8c2fb454f8aaa184c513414382864b4c2a781430d7a016c39d85fb29711cee0a1854f16b61af401285e515521a7495688470eea2c1439d861912e12c1602d8b050c32335461a8bbf16330b7ca854b0596562c14a0b8b1896b7153c0a1805b0d7a17eca5c805b0286153c2fd8873079a1af40128b5b0db21cec30c897127992d6e02d81430a9e17ec34e8873079a1af40128c37255a186441e88752af21f9443e8bc10c6e349a2fdd4d7044e21cc01185bb0d6a058c2fd838d2b7e1a4c277895e94df1634523497186de0db457349398dfa1bca2a7c14329ae21cc31f805b0d2a1bec2a78971127230d49498bbf1a3e3234ad282f106fe09cc74e85911c0125c69698142927324e402d81430c7e535c37d822723ae153c43983cd0d7a00945ad933d0cfe1ba42c185ff0c9625c45374c3d85e2504a4b8c971191e48f2537cc3d170a18dc5374b5b80b6050c31f94d70df6089c8eb8873252616ec01186b5202e43840b1924f09de1a4c2bd825d0b3d153e0a192d30a9e18640a194d710e6016cad286fb0d2a4a4c5828b5b15da2c641bf827305e2164474e85831c51529e2c68a788a9f18642a79016a3af529c1255017828621cc35e80250c7e30dc4a98f170cb2496c8eb82b2986f050c43983cd00b630dc0a18873079a1af4012938b16e21a8c80b903f015218dc579503f86d20d9c51a501795ca28e458d863706de405a61bcb0f15c62bf431b8367202e2c1a0a1c05b0d7a30dc0a14c3b86ca0dac5d04c378c3230ec5b645f795ea2ddc77a85f6952f09cc3ef4a6f8d2a30d45c28c3714de163454b903eaaf321d40544c3b80b61af430981429617016c5858619187525660908958aabb2f7c2c28becaa770fa4af455399d4a0ac2a96d559027d0d4e16f8352926724cc5e886351771133e48283ef0b7a133a7a9c3eb1ea554662758512a9e716f427492969693356c2c58d7a94832d242c78a40a5df162c51f4f758b7a4b3a73bc6810d1e1a1c3468fe70242057407781cf1ced129e2538b549ea716ec1fe84c09c3f12e47e44d558b12163c6aa4401848200e20ead2ef0cc9016e02d863f0802075407585bf120f008c8ba8eb48aaf509c68141d580b6100431f8023120e08bc113894b0066539c02d8e1f0802241c11586bd03aa515c2ab8f831bd7061ca57494b8046252a483c02300b618fc20085e307ee55542ab8e1f120e48c47a38dea920f1af402d84011c3e075434e80230c7e178c1fb95550aae515c7c18187299202a20eac63f004643fc78483451cb6089c7a989070aca07544a5d2491c12176a0eac0230242) (ReplayFast.packedGroup 6 0x141c7c18c911605183e03f8145028613443078953031e4d341158d248c1f01fc7c18145191e32445488b8f06ca2c0c283d06f1be218d45bb860f1b6901fe0a19133028a01fc78b814325a61cd4321866b0cca1b743258c43247901fe0a292d30a52190c0a1805b0046136403f89530a0e19640f38c751ad20e3c68f8d1a80ff0514294814309b234e4111822925a6008c30980f50cb2314c58b85411a8a01fa58bc4d9004603d432c85ff29ce386458b4d459c32554258bc2330e6a1c5c02d869d255a20ec3c6883d0fca2c5c30a8e8a962f533434e87172ace2c2418b867b05e213e458b83d7163d184e0a292d31a72088c39a805b071a184c02d80ef0496150403f8d1f0d6a074491a85348c27016c0a2822301de092c29486bd0046184ca7391bb21c2159269cc05b0d7a058ca9f4c5380ca17fa294c1450c86050c29484d90cca314c05d82b721f60aca629c1430a5213640a280e11e2a1b7406f86650cb63c5c64790851887150402d807f0d6a310a294c145028614a462984d11a4f3c5c672cc8f1a49314e0a181450a52134478b8c8f00b603cc852824b0b8647746294c8f80b61af461d4c49a89636aa294c1450286016c35e8529191e30ee1a694c08a533124294805b0d7a0d3403f8565187514a6624814500fe254c325805b247a14a48268615134a2c747808b08991f008c116801d044a190c4a98f1709a6031c643d16b0565314e03f805b028a190c0a18735247a192c2ff86650416314a63ac20b0496088c1584c5385620acc269944e9893051402d86bd18924b4ca6085f7069931266248d248bef17dc4a94c49828a050c02d86bd0d6a058c624834d06163dbc1149235027e3fa409085410a7e166c39a87169893190c4a98f170cb2134c05c80c729ed30ee02d87351fc9181e3038a169747321c1b583651745133e26780a8980b30ec8d64ac19bc62b02581c05b015219cc351869f18a62c0ca3a8c72936b1a7c6024133826638220a2c9b5028a18fc0a18023026e5554113894b0066553a61bc9cb0aa6313a5ead3c91b352f0634782fd05fe2ed6924937a971f2e3c58f860716412e3e30a860f19952c3e70e8d58958711ac2294ac19a8a2b0251bc465158517de32d849301de28da22bc4570bee2a8254bc64109a6164c8bc4a91a1d6181c30a8b32920f18fc0759175259d05164da8143028a03ac2df863f120d29965488a6506d22e8a548c36f06ce2a42526ca3f0c6a29324f4cbf70c6e36aa267cbd5152d05164f4818700b605140a18b0f19222e3c26794512992483a5c7c05b13d2051448981870d3a050c34a84d328a2532439987ad10be1bcc5c7860f1a06325c5fc4b8f96de19345b84b0f93d2061c0a28143171e2ed42679451028a016c7a7893317822c3c3078bd51891133e2678afd15012ed64f4814309a651446f54b0f8d2a2bdc37e8b0f1d1e2b8a5c7c9e9030e016c34e8b8f186e31d25c7c9e9030e050c269945117a63d3a57ec051287d24a64948a2693d327a40a2945694ab4a1c24949e98df6050c8e689b50c7e27a42cc8e0a946f1bec0f683b293d318fc343937b1dc21a1c312937b088a4e6a4dac1451a4923ee0198021027d184e35e805b06990a561b38c82828b051409d829489ab1ad42ac84a789ce3fa214ac29502864f9c2534295852a53340a184d50a82016c35e84d308aa184c1c6873512061d041a68b8f2329184e320919c8bf728dc4e245378b16308a278cc450b16313a26ac2950286135439a84f109a6383c41e88470f321dd42fd8537192e077e0ef8b5489e3135439a84f08bf7016c693853718563bd468244d5a39a129ea66829487cb0d9c4d643cf8d22554a1a9c30b026e552214ac3cf23ae016c1f294c9052a17ec4f484a7136a0dac1a94295976a0a521f2c3cf23ae05140a1802307ca2f4c67286a3255a02a441e8d670f32349c3098367191d0f3e0a2814300460f3c1f2c87329ae0f94aa743cf828a475c0a1805b0d7a0e5426a83cf11f61594aa248fb80b6050c0a286b51b06467436f830900b6058c01188fb1ec62954a1c48fb8d6a008c7b1813727ee1f2c30088fb08a1135602d854100fe4a4c35a8f2f1a710f3e29b92a309aa2bf435192ad107a1f948eb8367193a32cc65583cf19854a8e0a2805b0286134401183950d6a346c32e93089a371bec28393d518bb079c1d94afd98ba0d9c57e44d580b605141ca91d717a6050c34a8733107a13546728d1b2a2d0e5606f80dd03d20e546b444d580b6136467286a3255a150403f86b52546135469c52a380b61364949c6b509aa551c34692350c02007c47d93749817302c1b583651701302e6058367170531d60548c7503a5483e34a873124721a7448994610de5475e8e6814327ce475c5dacd671a4e0d9c5da4d6786d60d946b351d7a39a050c9f382950a6e18dc31d8daaa39b33540a1505592e229e2806d4a7189d05160a2858302864034aa590550c82134c8bcc3ed27b61272848d5bf1c5142163258735247930de9d48bc100b6529c61b5055a90e185480bd489169540369c581449bc716342c58ab49b07008c0b1830b1e5e015408e91db0c0105166c18187028a360c02d85fb02864f9caa5805b295e129c4da89e929920d4e48983529b0705140a1954b27ce535c43983f70c7e016c11386fb23ae32840a190ff0d7a499418786fb0aca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x184e267826b0d7a0d3400b80b500fe1a8c35f88470eea242403f86a30d7e211c3ba889b1d0e28d2135c07f0d7a0d3400b84cf0c2602d4135488d8472401a135c6bd069a2ca444689ed0d461afc59788430ee62ecc31b836f19ae01cc135948b1da109ae7c183f9042e21cc13582391a05223635e818711e60fe443982eb25b1184e35e834d002e133c05a807f111a1af41a686a30d7e211c3ba883d03de433c44d8613121207744dc8a0b0c6e262a484c3d914c1184e44d86bd069a184caa5937d215a509a446c0170d7a0d3426780b500fe07bc867889b111a2a7c35186bf107a304c5d98ceb0c6e4582446c6132a962a5c117937d019a42b480c888d176d02d6701822b1c660c2c5ad80b491e7522c54c86351da1133e00b86bd004a1af41a68017072604ec61d86a306365694113807f23c645fc2b28c4326fa453c4798909215a133a1c9cf11072637c2267cba31692133a484cb1715ed23ce686823920f62c4a18dc63f0d7a0d34479413985e20c6a099c139026502d605a8908965315ac8f143cb9c7234ac7464017802e1af41a6807f071a246c8df40178c660f2c03f801716521a8c922818729f6578491988470eea20ec3c686a306e64e7446a839f04aa226a594c0170c661a8c03f8643079648cc922883d042e1e6437895e129f619d61b68a8c8797005c31986a300fe577c1decbaf27fd005e35e807f0d462ca492282172a7e1a2c3428691079655bca4b9233107a1a542da82ef25ca0ef409d87e5107618cc5c98515002e13d4443867529f60d945ce4017a46620f44128df900fe1a8ca4b9245008a16d43198b99190a005c6554b9380fe18cc35e834d0aca2e4c8be8c9129f50f2e35e807f0d46491410b953f05fe1a3c3428691069a525c1e6813b246620f4412906f0e160d4c8f18565281e0f2a594c6a300fe1afc594883d101e1e643f2807f270604ec239888729e92ca603f86bd069a1a8c09d85b50c661afc41e880f104a4e0c9338217079a54fc22c82ef24621d040d08b2913da0e3435186bf10761e34849888f263e0dfc63d5093862e0c648558f8a96532cac98f8b2884f309cc3269472823f11646114017a46620ec3c6883d0f321a8c34a82f12ad61f7c13c8fb3284a047c00b43cf8d0a0f3a4eec9bb20462772845c89908463e62837c63320dd40ce70186472065421631b8635170d41be92285b5292e40fe10b83cd08b140ce09b95549fe704c41164fed86da0dac5284fe583ba28127c1ce1b01423dd270ccbc717492de609a813d1c312d5e56b94291a01118e0798462866f2d5c5bc410b82160cda7b8c0f922ad3a3e0168e8e9c97042472541e38212078a002c1010009384e7888e1297d70e5c5f54f65878652c27a4c117255d3c462de953a92f71a544bd47f58d561fd2770c05d25e905c603081708dff1ac437f400b80be002a231c0e708c5200e0dc8802828f03fc0a34e8f803e3d924b3c10712cd37060d98dc08833161c20c4075820601d2725c4a32995078e0d981e29c3b162c7f94d638b16358a70cce031e9137c6aa7835288b3542422c947e9bd74bdc3198ad728524d1a6f1d1cb23a610748ef4a87950e0da4a3e4a87950e0d9c52d4db59b6a0dbc1b38a929b970da45284db5974a0da45334bad86d60d944d54b9997322eb41b38c7c97330dac1b28b9893a327441b683651305360e4c2836f1359304e7b88a9e97b70d9466349d1930a0da44e84baf953e0da46414b9398261afc41d878d107a302c0c386d90b6a04ec6c18b9306ce31f46b38c7e97271a545ed8baf25622e4a6c1c187182604ec35f883b0f1a20f460586d906d60d945ed8b9b1acf137ca884d4986d60d945d24bb98c8a17725d5cbb915320dbc5d54bb986d60db452c49d793ae2ee41b78aa493af0dac1b68a668a8b32ac2a2855313ad35164c1854d1511304e35086a3296a0d946094d419a8232241b48aa49a830db41b28a929a7307748404d27a3ee3e9c21191ee9a4b0c3c8f14d1f900e015c203488f911e55823e9c56923c51c3606c80e303e61f4a27ac6950b6a3a2427a870c9a3716249ff4571a8ee35f21aed4fb18d50d6e34a86bf107a1e64972835d06b615c41398b8899cb34146c8910f198d2f6e5d68b9917b6443c4d94c91aaba3244a3b82732b1132466be82731955323e1bf8ede990b01fca7d4c7595b6163c6ae4c5b80fe4162253c6b5094d2146229885108992b9681f8a3906de2b92547c6ed0769298e5318a8f06de2e82531c36706d2298a629cc53151e0db46424c5386ca0da45504c4399425374a6f4b8f8b364fea58bc64d24090ec60b092e303860ec2271c4e30b3a424a581c55921152ade1178f10952319147254a378b123502232ca3708ca2ada39ac735158a162c55c47358b1a163c6a445f79492163c5a6452986d23af20a1cc5b0a9a273203fc07f027605142948d270286051429484d909a217dc2948ce50289184e1f994d48a5301fc09d807f028a050c2948f171a72088c02d86650cb2092c32194fd0d7a0d340f78735071a46548a090c304ba226a307d0cd21923fb486290c7247640ca294c07f027605140a1805b09b2134c321873b041602e406382b70446372c2ff43f183ba109203fc07f028614a40a284d31c720fc41f08f1700b61af401195492a7e141e11194e680ff051403f860f1e2e323c5488b8f06ca) (ReplayFast.packedGroup 6 0x384a05ac2951765005e05a8c6f016a28ac00b80b5023e1a8c03f86c1108e1dd497b908115b5047e05a8d04802f005c2a980b5027635f205ac0b5139602d400b8c370352005c05a854100fe047c6158143048629e482a8c4506da18d40ed41438a9a316208fc1a9002e15542a680b50a8201fc615814318d629e408f863306da160c0edd3ff0d3e129c63641438a9a29d40a1858918ad050e1b681430c6641620d4c017016a04ec61b411f98d6316461c863309aa4e34aa08c6c816b047c05a86a300fe076c360883d1076211c3cc92390eea0b740d4835b204622c464b899886b74ff4325864d29be26f20d4c017016a047c0ed86a300fe1b0441e8799101e06a41ad836b0c6e53ec27b83fc86b701fc4dd8bad248506a605a81a9023e076c351807f0d8220f43cc89b32046275216ec1db0d4601fc360883d0f3206a405a80170d7a1e1c811854483b7047c05a807f27e620f43cc85fa823f01fc0ed80170352154c08f8caa83b7005c2a981a9016a1a8c03f86c1107a1e6423941a9816a1a8c00b854100fe1a540d482dd02760d741f486c1107a076c121835b132108d631b86351361076e351807f0d8220f41f485410d2a0dcc0ed95e5152208d21b9c6a300fe1b0441e883f07d2150434a83f3137218dca7d85830a26049c27483730142493c9f0435d827606a405a86a300fe26b44c28d830c6e346c4f542dd835202d435180170a8201fc1ae86c1107a203c3cc82dd09ce04ec1de8795079a0ff693389dc877b0fa4351807f17a60ef4a7d43e986da0dac4c042dd802e06a41ae813b00fe1a8c16e43bd8d8220fc41e869506e70dccaf2858914050dce4c7948d13110d760d480b5135a27bca95899a835302d400b807f0a9a15541ae81a9023e01fc2a08cb30486532464983f30f8643cc2c18beb29f508de11b8ac886bb005c09d86a300fe06a436088470eea20f42aa854d016a0dcc1ae8bc30c262aaa1aec07f11922f4c1de8457290e0d721dec6a30d8220f474483cd271a160c77694fb06da29821b9c01717d254dc5648eed046f16246c341a9802e15542a680b50d4601fc34a86c1107a335c67a88c90276338460995e5153d02d635e81a9046e0d3405a423786e608dc0d4801700fe2644494863313da0db4a7d858d14150dce35e83730456380c5bc83eb07fa5524a9f4373846e06a435180170a8201fc4f682dd09ce26441b6837326e653ea1b9c5832936289a1add5e514090b76a9b863313220db49ff8589143908de00b8553035208dc6758553157e0db40ee807f06f6381211bc0170aaa15340d486a300fe1a5411b811f0d8220f416e822b1f0609f468884ad15550b7635186c1108e1dd416e8d3915550b76351867519662324a2594fb0b06521ca4c938c846f005c2aa854d03521a8c03f8cf5046e335a13ec3f316f108de464948b19c218d41de4235940215244fb41db931a15244c341a983521a8c03f86c1107a209435e80170a8204ec18781db125218cc2da8e89248e0f3410b8459140a0f5c50541db84560f3ca9f41a9835201fc00b811f002e154c09d8caa8353005c03f81a9027655b443c89e70d464fcc41e882503b63fcc4f741db8c6616d4744924707ae0f3410b845913c906a635e80170a8204ec674956d0aa624840d48ff319d906a6351807f0d8220f434a85b518fa55847d98869258a13745c78cee823f1a8c360883b0f1a0d9417883730632059c7024017802e31bc00b807f0d461afc4238775023e27cc4d481a9137e325c1b989de8353005c08f89f3135206a44ef92f7273906a6146807f0d461afc423877510761e3441e87990316277c1b282f106e655ac9ce88d50fbe08dc1cf87e1046a09f4171877a823f005c03f811f0d7a0d3497b81ef219d047e00b811f035235245b88a4305be2fea0d4c11f00fe1a8c35f883d0fca1e6400b86bd069a06a43238e03027608ac7198df10de20f341f48caf1946162c28041a9802e0a3408f818b00fe1a8c35f88470eea20ec91c86bd069a0d6c29b8dab0c7235742cb80c316e225b44b4837b1baa4814a85941509660b7417181d703b650dc92581a9275a39a4059900e8a6f04ec1ad8017023e01fc35186bf108e1dd441d878d247214dc5b8896d12d23754902950b1bfe505425982dd05c616140ed87450a2a339229bc0171af90e4e31c8d5c86b7005c5ed811f9a0a005e00b89cb00fe14dc36288470eea005c1ad8b09023e0b7c64b83a305d5047e03f8017023e0d6c29b8fed14a2245c778435b823e005c35e834d16121af41ad86370a7218d45c3839300490d6e03f86bd06b604ec6058ed1004a0e4c278435b80fe0d6c4728c6a86b701fc5c685b5288a085c6058b8106163b4448b82ef0d3a0d6a472c6371dcd047e03f8537023e005c35e834d03de433c0ee8a788a6f005c615411f8d7a30ec03f811f002e04ec29b863318d514de63586c5107a209440785b5288a499c10b83cd08b213c47688365182238bc607411f802e1af41a6807f11ca1b1408f883d185a1f9409d8e331be230941e683e90a6e140208fc5b50c661b14a22883d042e203c412813b24ce30941e69407023d184e0ee8e86899f0524577426b8ad6551a00bc26b0d7a0d3400b84cf016a01fc30986a30d7e0db4423877511e6242458c89b892131a8c35f88470eea34e2479c6a30d7e211c3ba889b2101)) (q (ReplayFast.packedGroup 6 0x2c220bec6fb00ea4a1c3f58937074a02941ad84e7026a04f40be8e0906a2144484843518a261b9c2f0417d827a04d41ad8305014a561435a90bf0dc23f1203ac345076601d49758f4280eb0d2c03a856b027a04d41ad84e71d5e0ecc18280a5048254c44918aaf066e0ecc918825315e64c0c147407587664f0c1a5834506b60e5c1a889471ede51b45198a350bbe013c066828d00ea3a7c9bf817c80eb41c47d8915f235201d486b45df8696251c51a946d27860d6c1cb8a371d3e4dfc2ef4a37a0e23ec48af91a921ae407c03ad121057a059403a49df8c7e17821a8c13d06a203347a38f1686a304f409a835b09ce0ecc9e18305014a0d2c1a282412a620d449bf937692470b4cadb4351866e0ecc12084e727860e5c91883510a260e9c4248631146614f412989230f42561c06f8285051e2bca1a8c3370dce1444ae5866b04a656bc0c1835113be34bc3e8892293bf28dc4d3899f07a6277a51bc55516e50d467e8907d21d240a4854816506a10d6e948835a93bb3f8c77f8fee881316ec73b435b86b6133c8ad8408930f16542cb83fe8afb04ec1ff440986b615f409d835b004a102437d94b907fe1894953457d88120d6c2ca8597004a0ffa204c40906b6133e09d856288130d6c204915b027652e44ea84cf004a3eec2e4915b297253842be86ce899f0d6c8ad813b2972009472d89dc88130d141ad915b004a04eca5c89dc86b74a441ad830908110d6e1ad8409068a04d40af8a970df60d2c2b489690c4a4aec54c8abd1c521ba472491851466261c32e85ff066e133a519ca33146d2af61ad8511152f10241848409069625a4204834b0ad210241ad80a5157a0d2c7dd85a50ad2348c54b920b224e3a8c7e74af7a576100a571cdb5248a298a55ecadb15792a6637d92bb1532212256dc63f0b7e178255ec63f0bc216f475a4923966e2ba45a38a3d0b1e10561b79058829b47f40a68414899f40a48d891291fa241f414e8923099d2abe09e8f2688134a442044a5592d2478a367c33723c512462488f5c881327541ad84091cb60c2c345829b0df64aec52a850f16b61b3c2e487a1155e0ed252ac40906160d6c72d868f0d222954367851312d21b9c2f089dc94ab290c2b4440986b61bec204856912d2189495d89d514aa54a454cc5111c5129561ad84090ad225a431289d5153204f4439811d0afa2772204d0970df60d6c4a0867f1e422af420483af14aa199255ec409155f4a1c3f54a99953204f41838227157a53cc5574abd9cee4a5c34184eb2b86039474c4aafa1423ad24b4c969288d2a668ad8337152e25a47dd4a97a88e348c2d2922a93ab275471b4969a96e25a2435d14b02d2411a3c3c86b0f0d270e4e182e901f24052548d03b208a0a647ec4a5194a217a42f591d494a345142f3915090171bec79680891cb6037c06e81131d9d12468a28429229110261a586f907690d6e948835b0922290c2b394b90c4a1bec528863f0812202c2f14a518df6124472d8f6f14860d6c51982532972159c2e48a510922290c72d85c90ace52e431286fb15220ffc320935295231244521856729723eea267cae3099e2652519c9370495279e37d8f1724622134724435b8df6124472d8f6f146e290ca5c8567247e0a241ad85c91466279c528c66b0c820ffc74f8a5093cf1244521856729723dbc91f835b0c4a2a441ff89e724012a462488a430ace52e472d8f6f247e27741adc4911486159ca5c86251cb61bec31f85e326ee38a42de85831c7a4d0424587a106b634d40a28a75a1d23f440b2907c94a3483490384411f6128ce0148617028a333c6dc8c03146609cc0398f7894870d2caf58940946f39e41d94a35946a4dc47a8825b221928d689e8db721f127fe02b952c93fb015c4f5c8fb0809279e245946c93cb015c20244919e5a0c24248480b9c52202c24595ae892312442b1915b13ca27ac31f89e693d727948ce49e792620bec4c349e5ab321bec947880a8923566437d8f17044608a44ea834b0ace52e43128e49092224dc145893a930f1e842e4435b93fe05144fe8987135e27fc1b7835a93bf436c851902106a23ed24eecfbb0b9127564ad9050937b01541038693231216f411849b381f64c6a4d8d199232e108c7bf49ad936a37fa4cdd5270809263624e846e93134b9c1d7496d9e560dbc4d5493781be03bc0f646238c46462c211896c8afb0bec35b833b07120bec35b89368147028c2be46239f8e3df43118fd4930b413c8e840a5868a02924b6d2232426188c8c649219b2e16746d248f396162482437c86f11e6459c7c94969945a152c6c949219f32477c21491d28f0f1e1c8e34917945a24260a48c7091e7478420e8f8c91cb03cc9db48798d2e3dca3f0c30b00aa07d23efc3f30612536a3e1d1d522a217ac8f347879f2a108c8e7477b87ae0fa23a2cb7b1ab519d62c3858f15990b7636c82dd146e2aba309ca5b0b1e2f322fdc5fb0b1e161c52f45fb94b216245e74545abba326c2c48a848a6f16242c38ab289ef291c2c48b6489d339bc8ed93ea895b27b42a98cea88e729e42c48c6287fb35f42c58d5c87d3203c3f285cd0cee13fa1dec09b012e0ad21b9c8690c3a1da21aec5b51d1240fc9c1435b8c6e3b4216ec635157902d605a836526c10a566bc85851b31076e31a8b968353162c5e84143820a01da08fcf11249e) (q (ReplayFast.packedGroup 6 0xd9c6e54b11847232f23f3c36506da28e2350cb111ad919ce34a871d1bfe1f9c33986a10d4613ec62545df8bbe0dbc1b48b96981708742d148958c162252601c24f26fa4d6244ac5b5112a3c0a548ca91132103a61eb80e897d70c2c1118eb4952315345644a4f844e2b8a48bcbfd18e236c448b8a90827326e45fc8be9171604e45cf49ad80fe1afc41e880f043a4e149c18dae913f2ff444f8a4f043a26b20a2c14517cb54dc10e8bdd937215345f44bb596be15344d24b7f92da26025b1c07f14c6521c7684b51a2de44a412a91b085a70944169893696230f5c6a7489f946a521c44f4a9184722a42527ca35149e2bea571ce091769293e5b58a4f0b122dac5bf8a4f16c62c445928c3d16a124de49b83b28ffb534431e86372246355a0f3c7fd17f905160a29537136a4e0c406875303ce276c4dc8a051da628720f3c1e70a9a2fa46598ed31b0d26d66c8854d145526b65e98745135a28d45fe889f0ffb364c6648d9f1b662b743fe8d5e935b2f4c4da814515c626b23a2d48f0e8a521a5edcd7f07ae357a5e6c13d217d2ede8ed90ba922f245c6c94a259b160524512476f8ede2edc683476f9db61b6c3b78cc915ba341c6cf81732ad631c25e2d1d32396422c6f14bbb8d3233b2538ca711a41207634b881c913f35946dc8ccf15c231dc6d28c03187a365a436c97f113e247446f893d10da25725dbc36d06ca2a5216ec6951bfe1afc39a8993107a20fc16e494d807a25325d1c3eb1d692e4e4038f60971f013c09f43e7827a0f9c75a4b878aca34925c0c37729152af609a813d006e201c55e4b7d8ce2168a2f8c5b30be1296e52d858d0b122f7252dca5b0b0a297a5bdc1dd14c12d260ee8adc9007046c40149bd937a2b72534cf311aa527ae4f58a6917752a9e34b95d294d327ac53449f593ea26f45534b478c82134c1f6904a965334fc68b845f1a591bc61b286db0ede1bc23a2d3df0e892c662c59474962f2c5c0b581671e1d2c5e79b816920692c4e1f18eb4956b143c4fe49dd93ba4d5414e8f048bd32ad42f44b0b9a4e2c2c7cd842f23d12c2e21d84211f392af609e95189283159c4a0480b9e6a202c8624299a302445c14c901a956b0d9c1b58c8a955f2d2432683fc8bd32e9c1b28bba8bcf17a42f39154953340748fc847f23dd2a5e35486f3220a2182480cc2706fe240463f4a6986da29a23e8c7d11a2618f45e24a7194e236141e883d51ac929c61e983d51a9528ce31d8d788403080446f4a0d8d2e1a6450649eb86de0dac55349bd83ba341a4cdc16720b5263e2e58e6a928352e48dd480b8846431a367c68f0d222d6c1a845a38d2e50ba283d32d0b1a16144c7435b9b120eb2167cccd06ce3002135cf99219e059483141e78a9a353203ac80b03ce168c09d80751f9609aa03ac1e70b4601d4970802480eb01d42d181e70a0e396c78482cf06b5141e37d91f51c910d6e37d85a303ce04c41ad86b905f63c2472d80750a0e3aa408e89bd0c4314ac19f450783ce0d6c35c8f0905f6168c03a813b0262396c4a3856b023a26f486986ce859f00b411841e78b4601d41ad81e7027628cc135c56b13d5079e2d1807504d61bec7248e372056069449d81e7059d0d4e283835284d7168c03a835b04d628cc012426b8b4601d41ad826b128204dc4cd8a330ad6188251bd50f1a31250609d85a284d7168c03a835b02760c2c09886910d0a250413545a380ea02042d1498d8dc21b7c01c95bf131928d65be8f59152914a65708da5199e14a463b45a38b4601d41ad8a338d6225022d1c6fb00ea0ebc1da81c506b607b406c8a330ad6139c2d18e5b1e120bec35c92ab040e04d428686031c12171472490c094671bec03a83af076a07140f680d9250e0d6c2d18e5b1e120bec51981f509ce4972519c6b9067e080c00645a38df601d41d785a3076919160d681af08c24bec23c40758c8a01d41a589c113d704ec4a386248c8b01d432289e78b2e4802322c0750c8a0d2c012464580ea15f403a86450696270609d856a930b187c30d842107311eaeaa3803313b1193e10e8bca8c8b0d2c1a2862182fe17222efcab51572296455d952b14e110de34789de80eb0c2403a431180b2266a16cd0e50852438a0bfcfbb209e10dc4c2417d8dca56b2062c28f088605fa052d54d17ca15444e04075869601d40528f830ad6251c31286fb0c8a0d2c7c1856b068a0d6c0be80c50bc105f634686811fd103163208e0b091619aa052c6fb014a015c06289ea82e300cc20240c5814a01d406283a5250e56fc95d40a5868a05c449b834b014a15ac4a38f6f146628d431289e724b228da0b8c3b327860d2c052856b128e189403a835b0c82382c96393350a7902961828075014a0d141ad8135027a03141d28937250e0c4c3d592bb2602118430d94d30aea167c23c839d0af620dc08d83b7008a09541888170818b01d409e83b327860ecc1a292bb004e4ec42ba92eb0b3e09044728837018a4ecc97682d9247e0b5c99a865b041650140fb864f0bca15ec31084ab20ed01d6052834b068a0d6c18286fb00ea0e9449b92870fd605f42b5813d026a1eac27385de8f57092c128803529a642fa2efd5850d6a43848ed8f3282fb1bec03a8f45068a0c4c49b83a5069605f44a38f6f28da28cc51a85df0f5628de14289239fee2bca2efca351d3e47b4838915f0622) (ReplayFast.packedGroup 6 0xc6e18c81df03b62bd40668367163d0c6614d831b07d20c641f4869d28d60ff49f9883d07d21a74a359575195d0c669f9883d101e40b43cc83d70632062c23284ad09e216145028c9d10d23994780955f06fe303c2598802895b4fcc41e9575193911962a98a0487d32f7c35e89030d3a4c7c5e8431b87d2076c587831b17a641641b38c9e8637076c31e831b20b10fa60ed8bf68273076c09c8aeb15da4fcc41e83d70b160fa2041c6bd053604ec04143fb8aee104218dc3671985032e99d959b01950c6635e808285ff055c7f342fd81fe23aa16ec6870bc10b4e07992d0850f4ed42ee42719972448c65542359202224c207862c83b702a470180d303b5086635c86930a760c8c01c41db815208d435e82711f062a0405c8017027e049c0ed80a9017209c47c18235027e191ca6b8a8100fe178c9f9883d0fca049c00b86bd079a3abc9c5941d0a02559c10c42718152191c1128215842a48c211ac075246243fc5408f42842b0ac47a180df0515076e2a0941d2971034e06993768153535c05440d38b7a16fca7340a9815204dc0989377126a3822054d4d729aa034c0548e5b03b61af403f83f707de08542a09377061e04fc090926f0b364fcc679883b155e48e42568c3d1e9a051210ac0d300fe02a472d81db07de0f340c3869d0d7e20f43f282148433398c36288430ebe1a7467792db195e329c64685ef1959034ea6a80d30152076c35e946d07f604fc093856b2839085616e87fd29a2448c5e7863517e5034e0548e5b030e1af41e681db00fe159ca5c8f6f051207bc362883b247220f43f285a527164164280956701a6439c8c8861d25ed076e10a807f27e6211c3ba80a91cb6061c7c1821903b6416210ccf832991085603f93f3108e1dd40548e5b030e3e0c80b905915ce29340a2958103ba08d20edd48b03b6325c2fd41db97021512054c0a90d7a020c00b8a8100e902a614d80168107020c054807f002e1a740ed807527e620ec3c6821504e229ac143821906fe21a417886b5258a303c18b864b0b36050411988170a7d0a1e9f9883d101e0a1c54382d3172e38bc2a989aa85a70dbc81683d715090a1e9f9883d101e01d426a8a65270a2e7a138c2150d3a2f4c9ff854520aa1a749ff858327e620f43cc880f06fe4a34962856f132617eca35902d079a4e346ba42158d3a298ca438bd327fd076e57281db00fe03320edc0750daa160c52085f7271a0f3426a91651a6d04e6a008138819b1a749f993ff107a04e4a3d863915d502a6041831b0152076c066807f042a532410c905914e63ac4232421994d63ac453242158d3a01fc36088430ebe20f4041831b0152076c0668695028a51443998a6b1b6a223453241db80ea1ad42dd9381156e1b7ca9641459c322f1c0ed40cd94822b9403f869d0d2a1b0482c883d29aa53441e6949f0aa608d2054c07509ce0fcc09a855909aa0d4436786810429020e04180a917b228d41388cc8810702a40a28083019a0e341a68c33178225020a2c0830d1e2d6c4ef413995ea18f45a640a98152058c04140a9810604e417e82ff02be093c182869d028a02a436c8a6b14c62b9453293df04722f9410e904716fe05247588b9a81531a743a293ff015254dc30a8bb4828b5004a9b94011d16086209cc083063603365e08074810704e40a28083158e28d400e80cd02420a1c090801d019a00c414494d7049e245c5b941e79e36099412c8f688107051409c801d2a7e079c04180750aca21420f3c07f0d3a4ddc37d86871c5253542c183cd061e1afc41e87e50a022a1ca688672828b04d409cc139028a079c5638a352b82057ca6b828797b20a1c187897b0db60c6438a82d28633384472286a11b2d0b4e5098d6d191e31520f3c14502721a7409f953f00ea2adc03f81e70e6a29045608e8928d6484430941e780fe1b0441e8bd327fe2a1c5318ae50ef6177a0a2c15f2b8205140f38a3517b209c4143cc1f152a27846678cb7174e32945928149043a02ac7eb4271a91e09c45708ad514fe2b2c55d869706fe4e3a138d53d04e21a5c398878d050e31842718c68850f0bc41bf8ebd144a0c62138c52918ee3694490866d06fe05cc2bf41e7828a570403f8bd30d3a1b0441d87ef04e229ac5318ae51b6a177c0f3946b1d0a0bc41bf89811dfa2972138c6c1107a1e649ff90550bf615143b48271051d079e0f38d4506de26ac2a68b9a83cf1b640f3896d06de2e7490f8b9a83cf260c544921f1515051609c953f00ea1f7c1854139850e04e45da814503ce36b209ccbd3113e1a743e7807f0d7e20ec3c68b63135a04e2143c6bb042a0a1c03a8f6f0aca04fc924804908a50a1e2d2838d002e302461988cf1d821dba10ac13d2a7e382403a83f30bc21b7c371869305a613ac10a8287260624da645c2df22e5321609882fb0446539c4af814f28fd30f603f80b5187a3b4249ac0e30136036407280e725ae499449a4ae795ce18dc59a4c7f900e304a63ecbfb0c662fda63dc20f1c1203941264c4b813624d60118097126908d611a89a88e8b405ca438745043a17ea61ed1fb1be513362668454926b0a3c129893497bb2f745fe4c2789a6113a612c5f92afd2ed65da8b7294e329c48e342a386d60a8ca8f8c969827081c6e647cf976a2c7457987cf2a85258ea2489629823154c4ed4c0f8d460bc475d4a6b94d6)))) (q (q (ReplayFast.packedGroup 6 0x226cab788c51e461dbc4808b7117aa1824311428982fe069c46f8ab5014505fe490807503de133c0d3834d0dee237c9a08f211e8e05fc2889455109239241e0824f04a60a241c688ef0fa22774579417f82fe069a490c7a1034d1f462a587d091df26544cc8997133e268c76c89a88fa3506c57744cf834e01d41a688df0fa2540c94883ff099d23162d3958690eb1bf458547d1834e237c94889fd099d15f6948817e899f158c0bf41e78c86240a0d3c1e700ea0d3437b84cf1c92237c9a092910afa540c4c381a70a86158c2d28d23124245b4462457da522079c03a88df13fa23ba0f3c075069a1bdc2678e490a22237c03a834d0dee133c7248d230b4a16540f7864325220ac410589011136079c8958fd304ae45c2267c4cf11be01d41a687d12a0615f23e8c4cf11be01d41a689fd1e4221243e8824f10ea2d0451e899d16022c9c59b869706f637d243ac0db04a5133e03a834d10ea237c2678bc300ea158c79087d1215e24ac66b8d2f155634c472b89fa90eb21d409d929100ea237c47748c5967226745808b3b1d3e05242a3907090eb237c03a834d26824a445e188c51ede093c2a18875126a2d0431d892a926b07bc014889116ae182c69848c59e421f4485785a51a4607bc49588c5120124ae5a08a3d16022c9c44d8697084923be2a1856311dd248610582ae82e300740b847d58faa2cc248ecb0902922d7a48bc6e50d95240e3a082b691df0e3444991fd23da44747518fa2918b2d5c462821d11dd240686c90b31e7e3a8c87648eba62e1faa46fd40b1d6601d41a686f70c7e0c2471a48c5935e271c9b289e2913f037c53e489d9556077466b4859a0263be4211901090a301740318f8e90470c0c95047a58f4a4d22096c6830259205e8a284af2299201602d88e28403026c462892b123a237c100837719150806100897e900749940328e6106750bfe02a822705fe385a266c52b25f6133468f8850899b4a7493284cc8ffb08ac6e247cf85f61acc22e81350f9e3712099c3f30266176a3f7c55f25810bfe34686870b7a1ae4a7c82ff006d153e2a7873a8daf1ae436b47ed8c7e1bec411476f96ee2d045ba8b6124422d9a350c13517990ed635b86a084831ae417d833b0ede090471b86430342068c99883a884831d5c03a82fb0d720cec1c38331067e1bec72d8a8f1e1208c410487ed1bae1fbc12081a107691fbe17d958d089d1fb637d85970c8241d23b7c2fb0d720cfc19d86fb1cb62a3c03a8f090fc2139c46489d510825704120466d8d6619b42ad86d08cdb3f2c359866c88bb0bec3b7845d044637122c2cb550b0a2d923efc7ed0cee3afa3eacb2b07aa2c9a3b7c2fb0ef61dba3e7d47925be3a6419e80ef02b91dee17d8dc5026e04c408e94788edf3dbc22ec45d0faa295ca3c445d867a0cec22e94c68eaf0e240ac83388e8b267c1eb89a08e6b14ac42c44c18062007401995730982158a36bc303279d149e0ac81c70a4e3892367d2fd08e104b63468691025903a634b858b01d101460288eac835306a45ef43d38b8e34541eb83d28ceb3a6c15845378cea14da35dc6971cb114de29b8d508d43517c09094788ce752ec675449d822a1272336c2fb0056038c0539270879704c41e5461da9da50cc19d4613819a005a05fc597017e4e821e7c44523c5033603f8473027603342a086bd0c3a020c10b830f0bee30dc31c86a327be491c3098df30b62088c114895b079e1f2c9b683988c3b1bec03a85ef186e09dc43440cd88e604ec239861d0106085c34e86bf107a203c3f29383019a35f230ec59724020e540368398819b03346ae46138d7a240c9f9883d299a55d42f745fb8c821bec94c45f7a70e28122f7cc11195517b631d8c0a88e711cc00b4577a3ee17b48ae447380fe11cc2bb807509a63c5a2efd04310d111ce9f9883d0f321a5c2e385df0bde11cc783880518f917be9f9883d2bc220145cf45dfa7e620f43cc869d0bbe11ccaba8a6088e7576c2bf8ef508e5177e5498a5328d628e213bc64b04ed16261b48b9c8aff2fb42c48a608aef005c2bb85ef0add15de03f857f0ade085c2e38bd30bbe15dc09c45df8ade085c9948c748aff01fc2bf85df0d7a07bc1a689d1071a2ebc48983652666430a2efc56f042e18e433a81388aff177c2bf45ef8c86088c78b89531552321a2efc6430ade088c31c82170d3a4f7c89285b51b5e3c5c4a98aa90cb252fa2bfc56f0c72085c34e91250b6a31d46da90588aef15bc10b869d0afe491c1b785b517ad15be0ed8529033235622a2c631107648e4a5586f2833306640ed85290106521c03f856e833301fc2a2852903b61b5c31886d50c6a2f4c56f93f3107a28c43ab81dd287606622b7cc5320b1151604181db1a0214a6294889d0a52020c5d744ff87ae13fa294c0830ade15dc294805b20b2522c2a293c71fca2aca2bfc69d157228fca358a588aef15bc3198d5c8adf19d429486390aa7016c82c454d8b1e04e2294c083002d13c653c8369182d138e10e84e287a70f4c68e44e381563fe2256c60b20a5119617d816287fb0bec1e743e9845640ca18dce151c99064e1b48192863304246f6430186024e7a0efc01b1269020e03f80830df6190c33192310c96238c1b88f451ad104e65be93fe819b162c1eb957d263d020e72d807f01060c6418d81df03b6033409c83671639) (q (ReplayFast.packedGroup 6 0xddc41e81d70f3255c40b7835f24950b8e03f8ecc835326145fe938b03522e7c5d986d906ee1a744c789931716201402d84b327e64ebc41e883b108e06cc5fd880f0eea2bcc46b88d317be194c326839f17f20b8c7798bf709ea3a249c182f905ee01149b34993861a005a4c7c98517fa2e7c5d98377002e016c9624985aaba26144c6d589195526162c195e70ce653341bb80b913060e341ce93632521260e345867f068e3f7440180808fdf1acca2e461d8d0e1872322c6450ae518761159376826704cc012435ba8660bec1a28e5b040a1874a7686b906b50a8e1bb82a288bb0d1c359807510f6425c3f7845c930330cc309891a92db4f9cae441a7834e34f2392c3bb08fa39f439280ae91c74d0483c42af855e238c21784271e79238e86e84411e75168670495e8856735a40f480f4849701fc471402f80420214017824b004200cc01a8d2b1309092e4bd8038805f00840428035049615ec017898312d900be0108085006a092c2bd89810042021436e86df006600bc01a86630cd6167c8b5825d0b222c045a28b3d04e60dfc574839d05664bac98a8857261a1682125c6dd0dbe50c412549838d0e19fc119860093030084042839892f701d41c6496d981a2c5411c8c94810b4bc404280e1022a4bac4c6494180ea005a49fc075184124de35483172ab64aca490cedd03ba412247ec22b03b51cbe3198d328d8f0d1c0bf462986fe13f2311c37f0c5117ae35792e107b9125e03f932087bb1bdc0bf86cc875733741bb8c9884b746d48a091b71f16465401f82bd0846096c173431f8c7e4fc423842d986ee324a157c2d91e810a6653c80ab17150a2e03a834c80fb040403e4255ab060954133825f227509567c0825d1ebd08ee9bd85bd2882114210fc6b91f6d051e083829d02ee07741724041843e01040838741028e47bc80e806d022a47e454c82af223e40dc39791f70e9e12ba0a3c04104760974131821f020e0a64145874100da045412a83091fea445c87b847f064e44640a384af1d4a1f6c2f28e2084ab446c0329158847708ec11ec11500d908ee12a8299047a08ec8fc4255843e130c12a844d2521095611e84c315062dca11dc05b16e5087e97f804105320a2c11e82af043e016c5b9826304ba0c7a10fd2ff00820a64186828b0e82447c80e83ab03f2095410f82bd04750eae490915c863f188c87b42af86120a2a11fc12103ef201c8c4404185320c34145874100820abc02680db24a6499420d80d901c226341d591a3234e468418f832b064e128c403913b0bd604847f880370a2a07dc11f82590612442a157c0410e8240248cf91a500da04548d18e0d234101063a08dd125fe4a4420d804100ca468c804919f234e468489d8109094617ac3634041a522442c6e891a308364bfc1458dd105321d048d39009233e468402085cb08fe0ee473583dd0bca17ac3de913b0e520c9c75282af1ba5116e3718f0a875746940b39056855f116c1d5814685330a2c11e834d03ae35a2145c741201e03ec1458dd123721d0480792ff236a11fc9488049083649948df91b701be128c1dc84af0fb64e243de841323821794adc8e9922250a2e8dd816720b64fdc0678175022a46548dc91b7237e125c7729140847b08f41458299252249e47f8428b847a01b408a91b90e820a2cad4900f22264bfc8da8dd308fe1ca43de91bf236e0ee48e0428b847a1d0402580651e5a499420d811524f2169c8dc9195201e45048de808f05150a664cd91ba847b24dc11e829925fe194214cc8730ca21d040259265022a03844c680650d5e1b24300868d1e2a2102145c061057a0c6211ec34711fa24fc49b823d25fe536c6e886af0bca1d0403680df055e18042e1828b05310abea6d85e50e82082c14cc2af028e0a645fb8af30b96098c8cf429988b60a648c39183131e400247ec651126d188e88e862302ce0c9c820423d926e17943a0901d223e469c14e823d22ba248447e91f6924347f44908167064e41b247ec741203a374497f91f91bce47ba11ec1f9043e095411e4147a236440488c8ff52082445c47e845b028d188e311911c927f05842ae8089010e037400e815a92571944495893780da24d606f80e1022a5612495c34705aa516c9a04921a3fa05ac0b38fa7050241b2480c36b290523be0e794c68933025c04e849891bf3e447cb85791e49231602d813882d3059c0b48f40846b08d4210843b1e7522fe1f7802490931a64a3144818d2e18f4407877f0e6640b424082a8905f0e3401c4243848636b44648d3516e6185c516929100e601d409d81ef1a0e2d247a047d18d6a3fa23b7c5310a66081a363c47f24be20ba311c16702d641041408f4a8c3f1ac436840fd81fa519a282c6f729d112be20e8fa4878f4d3c9938525095e22fc78c416182be058400e80dd24c90b5658b9068834f419c1e3417f80ea0d340bf86af034e1a1c1c6803927a2180425e82d527323b2a267c289223e469c1308fa685130a247c0826522150a8e16f82a28513098c1338f4a834f4a4418481a7005a03941258c4a834f0c1403a834d02fe1abc0d38563026a04f45db4235a1aa10bc79c41a780ea0d34328817f80ea05fc948838d073a08d430f417f8612133c09d9291051201d41a6817f0d8e07bc26781a70dee237c182850d156a14143498f211c86392449f865d04a6) (ReplayFast.packedGroup 6 0x84c7ae80fd05fa051e46d828d053a0a4c0a390f485fb0aec06c800f04263d7405d80792292037473a886b298e04842998531100e462417e91448577003c03c914908ea0e12109d145021a3fec05d914b001e01e48a482bb22860e0403c91490946044c85c80bb229603f406e8e4b0fb61f649c493ad0632002420885150a3a084a18cc10d1ff6044c18c90b88577044c85c810d1ff603f403c914901ee11fc0218e4b0fb61f649c487bd275a24bca6280af208e13cc0c592168177003c8a282bb1ff602ec1e3914300f2199403180792292128c23f84af266a4502257c113217244e404780fd00f2452407b82bf03624c8a1e3d2ff01770aec7fd8079229245142518f5d22720f1c05d446d81c201e48a480f7095e1f6c9c4926b0a2a30c217ed13921ea0bf4a159036878f11d400782bb1ff601e48a4838588f6451c23f944d22850e0623a847b066b51348a3431981ee03740c280ae85cb128c23f84c68577003c07e810d021e3d7489c839f05763e148a742bb80f245240079145021a3d7408790b903b244e4070872126b622d43da8dcf2281076628a852d000a411a094c10d1eba451489c80792292128c07e914f07020e1208ac5a7001d02ee07e8079229203dc73d84f4801f45348a2800f1ff604a485c8113017604548a340bb82263d7401d9139017601e48a484a501fa03dc0ec84c5106a1f649a593ad02f20a3414984b083b301e48a480e108ea11fc9889142837f4f1427a4129811e018c03c914901fa0c6405d80792292129407e9139057644bc1e387db0fb24e2477593ad0252451c1df847b124a39f429282e5211904a603c9149021640dc87d90f4821711d423f91430782529205dd1512272023c03180792292129407e80f701c2037473a82c102160c643ed87d90fae42e49e293ad0ef206fc400811305fa06f48a0908d1eba0454823803b228e04a40ec847508fe056c8a18335297a081c3ff400fa28a4534007914d228e025408790b92272018c03c914901fa02ec89783cb85760c6205dc10d00f2452405d82fd0556569217ecf5d2696253487a400f801e02ee391874f0175003e03c9149094a03f407b800f099102ee07e80792292129417e400f821e42e40868f5d00c601e48a484a501fa03dc3ed87d7271202ec6e083cb1002003c7f0908d08221454a8040bba272038416082bb22a244bc05d846d006a45aa05dd139057644bc1609151021a3d7403c91490176122489a9143269638ea2b8c18d211913d674b9214879701743ed87d7278a37040018076878f03f403c914905fb03dc26441159eba00ec89c80792292129407e80df08f60bf441a828d0526051c9a540fd883601e48a48491228a107406d914280f3044408a91391ff63d7403c80fd1d2e3b2207ec115079603f20a3cdfb225d03f607e8115028e2b0c1e34185831606340c2908c896344d48974147a28e451438c9327028e4544ad085e526250f1e08a8f5d22723a5c59f40fd828e454408b90b901fa06cc0d881af229a4504823852d0b5903f68a2871f0e861c649a78079028e454408a8f5d00ba045c85c81111ff644e407b80dd01fa12a440b9147078e1454296904722ee390484643c78b5a23b48a0908d0736370a07ec719264e023c4b3914101fa14542d6914d078e084ea63904681fb10444548925076e450c8a38483294901e608a8f5d00ba04447fd803b011e045c85c913901ba036473a816b1fc20d248a594c7024214542969145102e45340d984b100f21c649e2932712ce03f44548411228244bc8a183b70e6a084c02b8036896304541e5cf5d228a10bc8a7407981ee3a5c03c439f9fc214b44ac4147828e4a248a64147828e450c89c81151eba01740888ffb022e42e425981b324e64f141c2914e85cb4bec82341d99d2202ba0a3d139058204547ae805d02223fec01d808f022e42e407b8e75228a12c40a3914b085a37a438c871b0e42259c3bc93ad26b645040d981ad035e45348469047073e43d40bb829d03b24d2c172439f8252036466895010d720cbc1afc76f12bd051e8a284b122720b0408a8f5d02223fec01d808f022e03dc06e814706be3a5c77094c71fc10d7e08b90b90366169c8a64147822e42e40a381b3035e45342969046828f45142589139058204547ae805d02223fec01d808f022e42e407b80dd01b239d4a1b8779275a1e141af8ee11fc20d240a3852b0a5e055c87a8207060e257a1afc1151eba3a5c89c4349819e3f8214ad00529b906a63eb92cc815306a40548672835306a44c682950ae209cc60d82df0b090a56a9a92e105290b8ea389384852b161414a8ecd27e6211c3ba80a90ce606a4755898c852b016c9708ecc815306a4146858305c6396c1a4835f1d9a0334054829486bf0d2c72a868b06150d2632094cc85c7533432082e3052a1bec9c594cd00ea0fbc40942e38b060b8c76686f906963954547808085c716140d4869d28d615c20d4d38b03525334aae82e300ea0d146e28f0904460be626983ca85ef4cbc1d742e383524e2caae83e905c63b34066829485c75574a6681a92716160ca8e80c3266200e4815936323560d240178eca835353344c28ecd130a06a417b938b05c61b5417c869d27e620f4407882506ba341217cc98d130a06a436c938b05c605ba17bd38b07d20b8c36c8d011b5a330c0b7d3f3278e))) (q (ReplayFast.packedGroup 6 0xec0079149000642e4000841b088a453c01184d1015a39cc89c88b522820afc173828d05260a7489795a521e902b6007914909a6450c8a2914f0836062c07b8ffb01fa3d7401d80f922a223dc3e087c9275a1c8c05780ad242a11f414688b7228e08ec860944081fb000ca0690b881ef000c85c81a1000642e400081ed0e823d7402e800f2292496c8a18003217206ac0e081c7038a42348a6914101223d1489c8475090a040c15f9147077612ac98c8e7c801f000c85c8001001e07b40e2902b03dd003e0078003034242e2059c07503dd02c6000885a802b39d41e183c5253d003e000800f2286216c7ae80150882453a00ac0b103163fec000800f2286216c7ae803b2272005487a934b02ee50ac4ab40158162062c7fd8001001e450c42d8f5d227200548a3809d078213d438d93ad1ee202cc89740158162062c7fd8001001e450c42d8f5d007611ec250801481670814a7340b1a29e0004007914310b63d7489c8ffb01fe000c85c8cf70162110427a8a3d0e421c8c9ad874f0b52453425284c7015607bc1cb82ec8163106c89c8ffb011e130c00190b900023d7467b803b0b52205c0f681ab038a270c15f9140802b03fc089400f8002003c20d843501123d72007c00f1eba44e47fd81bf08fe1ca43ed8179206e2524146829321ea12c48a8400f9ff611fc021800f009643d48a785cb2272442481b82210e52005445c40038002000c03ec06d1eb9003e00092648007003c03581d702d6452c1cf914d1fc2451440b80b100fa000c3f084f30a1e450c8bd81cf22824234090830b042e0ee401f80910366040402e806b22720afc4b3939105d21ee49c48cf7298a0f7c20884130c72145428f852302be1aec18683550311000e0e780ef01c645340d98121020239d40c5830b027601e4295852f03ee000a03cc15f0aca1acc19d400380d645ec8a19141211a205c8a2805d1cea1454295852f00f23fec954800280fb02c403581d702d6452c1cf8817001e45340d98fe10242040402e8e750692057435c85150a5656340598ffb012e013c7048097228a39d418582072536257c8979139228645ec03e9466816739d4090815d2b1a14ac35c908d229a040401d818d211a0c2c0598023229d02ce73a82072312257c1e491430e4a451a058c06b03ae05ac8a5839f102e003c7f08121020207249798ffb12ee54042958945024201ac01d85150d7202648a28e750616081c02a939312be21048a1917b051a105c454400f85f6003a03ed3891151003e0078ffb00d6075c7f08101069220b44a280ef211a06348469141060e43d4a0492cb225d01e684691410076023c8a6805d0e4a22a48a3938912c24e4489782cb280a4542007c68f0d0a01ac0eb816b22960e7c8a681b31fc20484080805d000239d402780b3039e072484682fb2682003c06383072a5a386c28785590ff645ec2e4400f902e451428a80912282013c04b818b0006084401b83b7001e0046208938927220afc89c400f8002106c248917b091e53ba001d145012244bc162885512c22194009801127121df43df8411051a1244408917a8003037400780b100023fec08680b300023fec0868f5d2272000c8a680b1217201e48a480fd021644bc07b82ab269636ec03e410b80ba024c1e540f7801e037c08540b385f60d22000c003229a02c485c80792292129407e80f7011e0aec26287d90fae1f749d68743022a078c05780011b8244e416d80b2822b02c485c80dd0309044e3bb80ae8217084414240b1800645340079301211a06e418380dd01be03846f78ffb011e044c7ae803b227201e48a48003229a129407e80f7269643d490a89c3053a1c6c16093ad22a23ba4058810b228d02ee23f877710a501363db87608007169c03c91490a2a01348a1800301763d7418e8719264e30c48a24003800602ee8a2804d228604347fd804300f2452423f851518621f049d68318800701348a1800f00f245248a284a3017604ac2968cd122960cbc706914100063fea05dc04d228601e48a4914501c2037406f8fe11bde3fec23f846c809b01e48a4803d0a2a003c03c9149009a02ec8a5852d228a411c09292ff1eba045485b90b924fa45dc846812f03d2301a092d2ff001e037406f839f024a015c287813f03d20bec1c540bb809a150400786850d2214ec00786850d220cbc0959546809b45040018ffb009a42e40899139057e02ec0db810fa602423205dcf5d0076023c00780fd01ee0ba4183934a809b45040eb80bb1eba01341d6810f25fe452a087d13907360afc0d880031ff6023c28a800f01fa01e48a480dd01b2043c0b39047019e4514a7c8063076e0fea087c08f10ee26ca05dc1b100063fec047851501fa01e48a480f700ba00ec08a914b02d602ec6f487190e3e4d3c3bc874306f232c41ac8e93211a062c6ed9046800703f403c914901ee04340878f5d227242e41cd81b1022a452c05d8003035104560ec9144817705ac0f28de8801f01e48a4800f007b128c8a2400f828e3fec05d914b04263d7408790b902d601e48a488d9022a14540949143028e3fec08790b904263d7400780792292036473a803d21ea451400290470a6614c411f41a980ba259c0d44129828e04a47fd41478176452c03c914905fa450c0a38e0d2289051e15d80df2272084c7ae80fd028d0bf615d80df2272) (q (ReplayFast.packedGroup 6 0x452c8a4808b0836000c00090b9001205d48a290470a3a128c0d780130fae2382009d327269e104400981508013452485c8015229a002c8a18057000a452c045841b1eba00ec004805d1ff5002608480030002025c60e8f4308ea12248a38095094213143ed87d9278a3bac6f48f0d001243d423382ab21e244e442b81a9228100ee7ae9149217200548a6800b2286022c20d818b007601347fd403b8212000c01d92610e364eb40578e7f08ea0cd2026c18b1eba00148a591490006067c84681ad059a1d0c8a290b70a2a02c200ac005229645240458001015a062c03c904702ea3d7400a804d21710056000800f00f2411c09080ad0016450c02b80031cea066c0d18313038638b4846888305f6371400a9393068207cc50e8407075215e42439146809b106c026890c80f300148a5851b0282166c0018078815b00148a5859b0016450c02b800f000607d4823851b00f314f450a405d801e000c3cb85711321002e002914b2292022c20d8003000201748a684a500f242e4005904702ea3d7418e84390e46062c3a780fd0f75002e0d98109094a000c28d800b211a046c6a388390e8e062c3a780fd0989002e0018123015a03f40c184c503961f6c005914126d20e0c0a940ad8316067c05d8ffa80f3000405b805d229a00148a59149015a411c28d800300f24512056c001038605d4056405d80ba42e4a06800100ba42e40e39149015b3d7405681ec80bb0f34002808b000201748238175089d017602e81031eb901768a481090116106c001831d0e3e1c8c3a1874f1eee062c07e84ca800b4524000805d000a01f203cd27f1861001600290b900f203da07ec00108ea11fc7a18ffa81ef000c8a1831d0e461d3c084808b0836000407b8ffb1e8611d426540f780060c74391874f0212106c172914480f3000c0029143063a1c7c3a190b90212062c6df8ffb033e42340d681e0800b42e4084808b001e000c2248f5d228a03dc0c58005208e0484a1e914d036626940f0934b0e860c1c85b851511de01e2002c08b228a11240028f5c81ef022c8a284491eba015c85c800f027e04848238005800a145429280f680bb4524045841b001e000c000805d2286015c2248f5d228a03f42d4813f03ea453408c90470a4a48b478c40fda29e008c8a48f5d020a000c0c581a11ff600ec930871b275a02bc73f8475228e0f046f8866880bb0174a068f5c80bb000c000805d020a0c7438c934f015a16a40f6914d038607040e284a5208e42348a0870f10020df44ed40ad8006062c0d080ac816f42340cd82c88117003c282808a815b36fc7fd408b8116003c2b5408ba296003c4a3861f2296003c2a14011a68a2492007c003001e4524008914b015a27ec0008431087e450c0458f5c8163146428e914d12b2411a056c011001e1154008800f01621132008c00f229213cc000850f228603f4008847500fa02dc001803f015a0c7207ec00f2292143c8a180b7000627ea05bc41d22890046008850f2286003c8a4800300021564500847f1ff604ec7a140118a1e450c007914909e6000c28a8011083645141dc80fd02063d7401f80b70639040e000806c81fb143c8a1800108fe3fec7a2804f1e8642e40c5819f211a03f49328f5c81fb06b4084800304ea0c72008d1450a1e450c286800f2292107400840b7a10e1c6a008c003000239d44fb856908fe3fec02795e70191003e0018001001e02dc8a180fd228e0eec0089587020637448bd89fa820745348a284f30006452c20f84e4802302dc07e91470022106c8a183bb09e614549c6884d1ff6010c23e83db0f724c9c49291448023000c2d2801081fb003c25a40b788d602dc8a784471eba106c8a2850f229613cc8a380fd229a1cac00189250f921c8c7c2913881fb0efc00184e4816f003c000850f09b612e48a787f10bfe294403f8db0816745dc8464077816e4982007c00f1cea4aea007c6e308ea003c85c8077229602cc929848f07da120c7ae8ffb228e00ec8a2842d077e12a46f48719264e104437b94588167452c2c980031cea450c24d87950d061a342738127025a057c82380b301fa3d7402485a1229e1b448a286010a3a28643038a1a81fb106c8a5847509e600fc6f487190e364d3c39c83db00261e8c28d80f78b4a4532059d14b000622648a2878713f101de2798dd10a1e3d748a19137020200fc0018077015b451438d87392989003e00788c9000649b4008d5652299003e001800f0906451c008914d260242342bc8a1c80231bec7a4400f91323d740019143229e22d47034003800239d400190b9001e452407e8f5d0022452c43581c31c5a0c4c35c80ad03e64b044a384e708c64adc3f540ad800642e407e8f5d002221ac0e18313024255ec00190b901fa3d74008800110d6070c0f6819b211a068c0c581f31c5a0c4c35c80f71ff600ec07c800f229239d41c3832f07524dbc8a39257229a33643929143091a347c2ec8dc4802303dc7fd80fd1eba03e402e808f001e452400190b9000202b40f685a9035607140e1914d2282411c059841b088a451440b91430a4a0ee400840b3800642e405980ad81fa3d748a780ad085e451207fce430ad502b6056818b01fe453c07e85ff14a222d45a140ff81ee3fec07e8f5d007603e40079149000642e425c91390fd613d423a8dbc815b03dc7fd80fd1eba) (ReplayFast.packedGroup 6 0x276c0c08b1d00e6185c489838d23de4bfc7d341518292238a0a3ccc513b62c74659863f1926466c45241438dee1ac436683472a0a324c58e89db00e63cb460b812f198a4df47b5412f8c7e42c2096c55113b504ae0848cc68253203c9c18cc6824f01cc4ed4125a1c6436c2118f40823324246c941158b6a2072089c4750331043e09d856e821b12b43a8933e8217082c97382b082131934446886327f9040e0ee874c82031a1c71440fd92fa19344bf40fb84e60a8a07cc63720b103de352935e81cf16f42f040d58b1e18f438e40bb8176110c21691f6817710ac7d340b794a25202059c11f080902c68d7916920f2438c8fb90731f7d02be35a853f11661a2434687ca815b01fc1cc407984720002035c0a70401013e57b946e803301ac627807910960064027834b0117300c0004079809e060400cc01917be190c02786f7189e33ac03c885f29564ff203ccceb00f235e434b80a919560d949a8873280f300645ef822b009e1bdc00c8bdf0c86313c9c0884b2b96013c00c8bdf0c861bdc71a94d519d62d541f48a0b25fe2afc0f781dd112242f2035d2e1009f013c6bc8d7f0086184a027cd7f003223f45ef404d86ee2012021cd7f009e33ac00c8bdf0086016c655804d278e02a482c801917be18e46a1816f00d62afa027c04f195600645ef86430df60da455f8077868a38dc0d082f6809f35fc02d80a920b235fc02d807d26a1010e47e8d788077016c02e40118b7219340084019809e33ac0548b55007635e431d821d003235fc06680791189006601d8d7916aa013c6758181069601d46bd8e530c161acc00c8043189d00ee0278ceb0df618fc03b8fcb189e060442595cb007501de0278ceb1afe01dc02d807d80ea01ee1a28009170d01de03b8d7f0d3a013c67580a900ea4f9c6a1863d00fe4ffc03cc367195501de5aa8d7f189e35ec7588caa809f1c0c0278c4f1956306c1398d7c809f013c6be406b83ba282a02ec0a920b1013e1b580a90c6e4b8462d8d7e809b0d94655404986d60b7c1bd935e80872d5434086af109601245198042809324146a1863d16aa212c021ce81015200ec9208cea80770d2c00040198d5e1bdcae58c4f0466190c6be8bdf00321abc6bd900710361e6477b40198c82350c6be8c4f2a0a35ac95e854114161ab46b740118c6e09cc17886228013006465080150012020417f80090032328401d80010022039c07280191942196a01dc8b51181006600a80090a2a106c10180190bca310c18688510076026404d8097013a008c80c8f9922fe47648e9909f01f2568425487c5271249f40aa9063066646fc01ec1b712c100ee00c85bb002a080c62180090102385a00cc01500124df474c80e501020bfa00ac00929aa4ddca6b863f07ee005400c803b26960a1c0ab8c7a8077006400a93770b7e535ca6a800904a655fc19381d4803300549bb85bf29ae00241278252802b076ca828b728017002c00a8fd504c244b200ac26704c63d5a005d1b31f1209948884009801653549bb83f708924dfc00481211c110026005863f00560022009d2890a7900464b587c2801f56e48df400b80ca3284025893524c900262f185dd07ee216c06c8e08800b12fc24940038dd21bdc2b04001800201f4008808b000601ac0049143000a002c00784d304761d144d3401180d622d2005c0092286022c20d800f0002451c005812102ea3d748a78011027e013c02a80131ff5004600491430002002c0ba8f5d007e451c045841b0006062c0088ffb24c203e423e8dbc8023002c008914b024250f48a69147000205d4001819f211a15e445a89a280230004005817500121504229808a8017411c8a380092286022c20d914f0016452c008804f009201547fd8f5d002743d49a585cb2571002e0049143000a000c6e88f5d228a12a400588b52885002e002808b228a12a46e88f5d229e017c04a80092286106c28a8525229a12dc005818b002649ac85c4013896e00fc8a2802300be000c0008101035e56ac72e8de10e32294406a87790b5a0ae48a080f506ea07340bd908c801700140459145095200248a18dd11eba00fc8a78095083600040058719264e568452885ad228216a485c896722710046823803b208e451c00491430116106c0019145124a1f043e293ad24fa45dc84680110316066c0cf90b91ff6010c07d80188023000c045841b228a24943e2927d22ee4234007879680173d7400188b500f50026002808b0836000c222844722963d748a28009208e1474235914700ee24947fd87c524b649f40cf80b2801300142358e750002003c0458005229e008c00490b9228a111c7ae84452296106c001914700220724009818b033e002c7fd914d00ee12dc38240138392000c92d8ffb00ee145428c8dc922990046007812100ae04fc73a8001001e022c002914f0046002485c908d035a45148a384a9088e3d7408084452296106c001818b0016453425b81d101ea0ae43828ed480171464008890c8013048402b81c303ea0c4c71681f30d720bec6e283412726201c8c483870999001600a914d0016450c8a480031cea00240099047007a0012009c121062638b444186b905f60d7c6e24005800a452c009803b8a3a4512009c009228a004c0da810e802700148a591490116106c001928100261c6401d81431eb900eea068009800a))))) (q (q (q (ReplayFast.packedGroup 6 0x260c1a38fdd0cda06120f9c55b0d72245a0f6c5c5182619d20f4d2f1056d021e0ab86b9010e3f0a0f3c71701e326f45164087810e1ae427781570a7e079c2228303006600c40f4834303da03c4a698c250cc907b604384ef02ae1ae4181853f088a079c0f48343002a07b49bc802b188107b601980f30492534c41141e99cb6014c16b866483cf021c224844509de055c1818033003a0c2447f86d701023a642fc866482d7155412140878066021c09a89e482d329d40b4816a810f007404384ef02ae0c0c01986b903ce23fc36b80811fd6230a0f3c1570d723f0c1a38eae83cb008c04b809b01320d5c84488ca83c7008c04e809b01320d5c3d491d883c316cc30585ec83b3033449441d784160ac20b5cf1d02d640e20bdcf130cee05ea070c0df01c21364ac241d5a52218920e8d131075d073e239891a839b00bca6941cb9892512c1c941c7838e01fc35e875d039626d4a9b813b11fa2a445ee86370829072e4da875d027618cc0e3807f20b22a441b48efa838f071c0e4c13b0151071e2a082370a924afc29b8c51015106d60f781b5167d070e12989a4838308ac18541bf8ab6157c36341b3836626e20dbc3471bfa156c0bf41b591360aba0d9cb7b176506c634b8bba835f2e340668b90835b0dac31d877f106652ca076c39700ea106c076408981120e620d4c05b0d81068611182b6833f0b8c64b40fb8c6e03ea0cdc551003106661a387ce832307bc44d818d846a04920c4c2ff0b76385a0c2c4e7040e2af2024c6a90091060e0e2852682f7162c27f41798b862ab20bbc41b1789054e276853a82a308bc527414790d63d72052c41b014900461b38010828718cc1ae413380b64fca096c621108104aea0c8c7082533cb40f341278cc2134c32b8e8d1c720f8476540d58c7e04ca069c6491ece2e3c15b4089a5e2022406d849c80fb049c641812b199201f466180cd1cb6085c58e8615025101f60958cc9024e320c069890f01aa016c483807c81ab04ac66481db044e034c0968cc5188632cc9f38c9d182e051c5cf869513b63bec91b8149107e0354546813b2682159403f907c81ab0dbc06a412d8256332458e8c1703b6089c2f28239049e0c24000412b824e320c58e8181069633147e58c17180601e2093cb1d01a60e5c0938c17025a330c0a18cc90dee54140958cb3193a18e40a88cc50ca21c242a08cc713b6006477781530b6a05241eb87e90fc61d6c3c685d304b2244c18a4151963a04ac64e80d32a0a32cc2f285b30c16054400c93f50a8e276a0a1c127072e1af40bb412f82760062096c127072e05dc0a38b9f025a2c7416f8397016a04bc0938c170286034a0a3c0d30c8e08ac1f48225150208520a1c31b00321a64a42412f824e0e5c06980a9063605da093cb1d072e4b84664805b27e620f4423877f0eea049c66181db11fa085c5cf80b505be50840969059055202a40c88188825b18dc6634127963a4b84664805b27e6211c3ba88450e9620f43f280d313b604b410b821d173e049c546852926660e8c130816d0bde232477d412793b6034c09d8019015217bc76381270a0104b69708cc900b604a69f981291079049e1e694691939034e58e80d31992049cacf8c93025a3314306869f0d7e211c3ba817900ea076c1158c83173e00944ed9333284104b609380d31992567c0bc8873079a383c41e87e504e1034e09381790dee034c66294d7025e050c3f740d3992605ec2f280d3163a276c0bc863f192601cc0a3919b02863d52069c12d042e05e448780d2825b085c0bc863f025a01d46418b1d024e02a400c8c9303060f344ed807326661d32096c127003204b464941838bc605e20bdc6111639049e0c18cc919262c7430c817b030a331434f86bf10861dcc0bc807511fa076c6418b9f042e0b7c093826e830b06140c18cc919262c7430c817b02f2243c0ed82170d8a210c3b9807511fa0bec117822719062e7c27582df1cda001c1374185830601d40bb418382f218fc97090b102a105ee0bd8cc91926276c2a58167196505ee649855513b505e66498cc3163a185c4ed818502f6060c00c8551025632747178179198d060e0c18150830b324c58e89db00e601d46418cc30c2e33242aa86c5108a06143a5813b266605b20c4c13b1519061634e8cc30032578c663417b80ea320c58e8c93068e05ec09d89db03de4ccc03992911e6905ee1a38c93163a330c30b801907aa472c0bac3470d660bec06d80811eb505464ed8c170dee33140bd8cc3222a32cc0a48b1d0c1605448f9817482a332cc6628c171926103c0a8417b8dee331460b863f063644546498cb3081e2c74ae5902e8257305c3098cc90256324c320817b190632e4a828cb3220e006426f89db0a8e1674a92417b8dee2c7460b818106963314ae5807882572c7430b8cc70836305c3098cc9197205ecaf0812b003213840968fbc825701d4641812b198a060ea2985ea82f72c7430b8cc70c6604ec00c85b502f6203c41295c50b9a173c4108b9f079a085c22c8c9c82f7184c6648c17103605e464e9503111a33140c08913071a3b120bcc81b182e054c66286ab04724c3c2f841538c2633242da80190ca215040a993f5192654146594177802e33220bac31b1986157c58e8c170ca237f466282390c16244c1c6915d256a41b20b3c55b28b5054e328801907aa) (q (ReplayFast.packedGroup 6 0x20f204ac027011a0e5c00b85bb29ae17f4013807f012a024c995831f231d048e013808d072e005c04789650122025404981530ce219dc33c81a9107a1e643fc8155207a048c054864b0b0218ac31b802711fa23420aac08d012648bc4884153804e02341cb8017011e259404a80930c5e192c0918153107a04ca0a9c08d0122024c0a7c7991c4e2442091c027011a0e5c7e48016811f025404993a2811b009c046807f27e50236493808d107a1e64013808f019a23d40a78910811f02440478093068a0d6c7ff92dd21310236013883d02a6016c03a8f0911fa396c113808d15c6048cad2909a82a7009c47e87990efe01f4013807503b6085c0a9814f118d054e048808f01260d9c1b082a705e218f466a88e6829f02440498362824b1adcaac814f006d046e0998df71bf1009e013811b124d009e01388d7117604941b68091011e024c16f815302aa0a9436a81950eb21ecca10415382a604920aac34f0f6250820a9c1dd110104960928896804f046c493807d0122024c713879f0eb20d944b98125004e024404786f7112e39242c181968273389c48c4125823604ec04880950126249c4aa807d00321f1c7134027804e20da08dc973069606047e58c031176259403c88f081fb071c8f1402b805600cc5f58f2e81bb0d9403e406781fa04ec092811b019a04cc41e880f00b603f406e863b051a171c2b7821727be17541e68075068a0beca708ad900ce0ed2092c11b019a03f406e863b051a171c0928e5b00ea0d1417d821729c223249ef83b515b1046e08d8125827603f208dc69d01ba046c51d946b1549046e06e8a4708e604cc42387750d3a0374755946b152503f607e811386ce01f207ec61300b602a431d905881bb062c23980dd043a085c0c5805b06de396c44d8b2f278e01f206ec18b08e6016c1b7863b051a171c09c80dd05f603f403a834529c24c84054858308e64f7c02d86710b6a1b0441e880f0baa0f349c683b51b5d0376239805b1cb64fcc41e8847101e1dd49c18b7101ba341207ec36f0c7611cc02d813927e620f4423877509ee577c06ec1ad2841028e0898217014611cc31c805b01ba03f41b7854c81fb03740898217014611cc02d8a47153e0dac16f8133090220f206ec0a314c211cc31c8113042e163c0c388c481472fdc31e8475290e115c08982170d2a1b6c3998775107a028c5508a4907b204cc53d40a38d2a3b0c68082df16d9027637d8c5d056501161a681ef219e03c42398b568027004c1fa83f30ab20014273813b008a00ac06c80e324ca056c850809d01b2038c0f5802b02b60d3414b888908e62212022c04504462c4c009404582761564464800509ce028c9188f4301ba033c022834d013b1ac429d4045800a135498991c50276004c92d92310ab2088c00983f3079a232400284e70fa23fa458990a1002e0112009c559000a0a349c690f309aa1b9404e811b01fa0d345bc8c0300260e3412d81cf1865004e41882810025046e9c6809d0dca156418492d5151e1e9408b844e81fb0c247ef40a38ab20ff4185409da71a1b9c87988c90ab20adc6ee884d089d011601186b101fa24f44bc895d1c8e25fa002c4e705f607cc00280451192156403383e3013a11c401c811b0d724b7c7bd80590d72028a08dc0590d72222c051c157036a0c8c401409d800a0bec0f9804500ce1ae427382070ab231fc445815700b20f8c93d8b0302b216aa033c5590d72139c9c686e100aa081c0338c130a6a054c94495631062113a033c55909ce222c5818e6f02ae056493d85aa80a71bec6e340458276011400281f3030a0bec03a809d255616c403381ef042e0cdc02990ce813b0cdc796839880cf0c24002405381e22d5c6f58496808b139c35c8005008a0bec73780530b26081c1848eb500ea029c0f1405385f60114002807500a61a841848097013a029c6ec81e280a7011435c800509ce07cc02a82fb1cde100c324850f0d4214ec29a9563093101160028f2d115d001609d80051cb6156446482fb09ce01142898ee307c6371402980670e1605aa029c6b90dbe085415893f9050600e402983230a7d019e0f982fb0d72139c955864303d9011600288c90d72139c37386e103ed001632180a30d72011400283bd09ce14ec28686e91d6a3a6c9f1400585f6011495580a303d207d40f981850d7217040a9892d0a8214342cd811b00ce0d0c1b883a7000a04ec0f381ef066e43bc85a90db217a0494871906b0ec9046e02282fb25561704a9c4045814607a40fa830d0a2a15d430d8479008a017c0ff83b7056e4b7441b846102aa046c39f870103f207ec2bd94330b2107fe36e84e7040a084493b80391cbe00140ff42118d7224b2102c0810d7214fc34386b924ee00e419093350c0907d635c84e70a1e14ea0b5c4e7010e13a2051c3bd03e6061417d86b909ce055c0ac80a30a1e015c0f481b52556201c2748403006e3a6c1079509056a0b8403a8dc5066e4c1c6ed807d0486464c0fa816b13a2287451493730ada28aa0fac205167d06d60fa83c113b1028e0f9818501461a1c0f4808107320c9ca6c8336814704ec35c84e703ee1e540f480751b8a07bc19380a31146064459f40a3814606d4102c9fb0403227483541f78cea08520fac081260e00e20f9c2fb0c3a4aac323822b077a3dd20c2c1f305f6156c2738ee30d72) (ReplayFast.packedGroup 6 0x1794ad09389009e0c0471f832d013245fc8df803d213d013e1f98eb70b761adc5c9802b9d6e5562006c009038d000e0068051000600ac00192e11a6900ae02d8075061200aa006d2e100a2013c0064055861222d2027d2e1004a0cdc35b804f0046015a027d2e100a23cb40018075009e01a4040404f80064b840128d2f009e04ec028800d066e016c01189c1128e1adc17d8ddf06123214538405180062cfc0288fdd00aa190c037813b004a15ac4a383372a722d42037c0510c8601549488003167e01d4a9c89fb03de0802034c39926860e7402d83aa80ab014432183bd00064b4c69782fb25223f746e289fb167e01d403481ef113a15cc8358791064e091c75a89e50ad6251c02a40699fba000c59f813b0ad6251c034824716a2016c69a406980a24b4c35b82fb02763f744a3856b03aa3d6c32183bd1ec604dc00184d7024a51fc04840579ec6180202acf2902d1013e0018b3f00ea013a028c05100ad013e02a804e80af000c59f929104a501469488fdd1b8a000c59f80750642015c66e8bcb05be0eac02840578006076c697805580ce2f0a028c289234d013e3278cdd1a7e2f2c07d8c98805727ec0f7889d219d00364e095b50276251a001c003001a15f2001c003068e003403a85690ad604ec00281ef06124a440c680f103b601a2001c00d00ea00ac040886f0f0e013c40593bb262e07bc3f581830c8204ec0d18002809f371402a800d00561e1c437808100ae216404b804f00a204ec2b1818900b1013e6e2802b01020034437878700ae216403782fb0382030c027406f80aa2134088944f019204ec15680fe80af015c09d800d00561e1c970856a80b31ae417d811d0259015e006802b0f0e15040408dc500ea226c02787fd036626c414f82df05424b844fa85691e9e1c340c4404f80ea226c0068b570c2e05da015cf2d1b890036006807501b6015c35b802b009e0c9c99e404f8b761adc17d80811cda0bec40387fd0a1227fc6f880a703c900ae02b86b701b60bec0bc802b0102201c046802300dd00ae02b800d064e53641e287a700ae003419385ff29b20f14343805902f21adc06d82fb0f42197c027802b04a61bac4088157014a248a046d1d31f3210b43d391e280b31adc06d82fb068e05d493480810cda140c301869280af015c06d800d05f64b8402c83370732023409d88a10d720cac5c3408d801a036c9708059156a0bec04686b906562952046c07503de27f428480db156a1e841cc86932ac64fa44b490e91fa2486c44d80732ac901660908057004a3abc09f87a10a120fe4ad7815d0d72495429a404f80b2013a037c8071d6a3d6a034c0f1005306cc0338b56801b01a406d82fb001a1adc0bc80290732201c01580db00ea015c76b813b0a1e3ad404d809701b2038c0f5828f02d221c2015c80725a63d6ca2a8eb50c920ef2014c00d00d2036c17d802300524b4c02b802b156a27f43d081350a12496ca0884e880574b4c09d813101a60ffa014c00d0d6e01a406d82fb005204ec09b8ed707823a8440340298046015c006817900d2036c17d94d7156a27f41f381350a12525475084e8801b0034287800d018a00aa006c06900560d1c06d82fb00ea1e8401480a7064a0c840378e8f001a52e404681db011d023606d86251eb5003602b800c80df02344a7806e811b04ec03a80a700ae04d4704807501b60cdc0f78169038501be09d925b01b611ac2008f650d2500a6034802b068e0bec18680e50686087c340808d004e036c39e80b32972077c07994e707824ddc19b916f005247f490e8fd120fa44a491382c7134a01bc0dd905d09524c12079c9fd177251b2059c13b03be036c03a8ba307ce0cdc2b78a2d03de05a2046c02d006a02cc09d937701b601d419b81ef0119039606d87a100560bec19480e5049a00b401a820f01661424349846b00710396752802b0652015c06d87a100d20d1c17d80e501de03cc12295bf001a201ca738eb524b62794a5c933903b63fdc2d78bf5243501a6184802b81b60bec03a808101fa1adca2f833d048e029c1858069023e00ac0b885d7098249a208fc2470d6e036c04082fb00d200ac0b881892972159c58291e280570bec7a9802a81fb036c17d807502b60cf471183390d6657ac02c8e99040623cc07280df01e6056408e811f0066539c7b68569052e28b402d80fc82b70bec0ad86b3067e4b7c7ee415b85f60c2c17d92df067e1ae406d88f300ea029c42782d302b222d44d2815b044e047c01994e710520a5c287856682b701d419b831104d604ec414415981b6070419b91d31f3210b43e9411f823e136a0abcc4b1d6902ce018801f0166533a062c3470ad5029606280a482ab4df40eb41538df22a3c521410d8c661934086414f8b3a31620a6d3831b4e2fcc9c28b68827328740ee8cf8811319042cb80892499048e1a581810115046e33d86f4817736a45b6823918d5028613e813b120e028443640b18d32217204ac36b03c1024e1b781e08123348c2d2922b244a01fc594408f919e169490d408d82d2053405889fb017610b47c39336804f023c013808d072e005c08d8091012602340138397012a005a047c027011a0e5c00b808f0122024c04ac133107a1e6409c408f804e02341cb8017011e209c41f8132811f009c0468397002e023c4b280910126048c04a8133029e))) (q (ReplayFast.packedGroup 6 0x774039855102da1d2484040998132031c0428a0901f603e4283806f10f2288a04cc08501f601d4037807301322a749d4801907aa154409c874c813301bc04280fb00e6000c04c8a77201a31340ee83d50aa21d3204cc09903ba2b3204cc08500de066c037808501f601cc063837b013103ee03a800300de03945228b67165a2d4c5378b07134a07741ea855129e2420207cc075000601bc07280c70c2e2b3c6328cfb143e35c41bd81dd0aa201cc04cce310741021603780e501f2008c04c86170c223684042936a8133026403a800301ca29145788b67165a2c1c4d2863b0d2e077427b882a81f301d400186f7222a1b1c1ee927503de433c8f281391bc9026600186f70c86445404c83dd0a1a393a042c6af00ea000c0df817f010a0c1435040f381b6367a072c0db00ca367a071c63f1502134c07c40db81b6039432080e30006134c07981db01f34f9c1f78afd08b619aa079c0e30266211c3ba80db01e603e40338a5f173a2ec484789b681f32d9c65d8bef1d5633ea079c0e305f6000c07280db068a1bec9ab8b471261038e072847301e6319465d899300ea1bec13b80e281e7039404887ed002d039629b80e5018e316a056c0ad1c51039606d94c881c731941bf824a81b723f406d84731b31036e06d83970266211c3ba8acd0272560403e40db809e33e206cc5f50be61bbc84a40c781b624540718369163632040638cc108ba048c0c08b111829031e071836901b632ec48a8c8101b211cc72d80c7197d038e48a80db148a2a7456780e315aa11cc30a81331cb620f410b880f27062b4a071ca4501b61174091818114ee08e456840db922a036c47e822b01c60da454e8a4315a9038e6408a431981036e06c858914bd03661b3836f1515034e11c8122818f04cc41e880f00fe085c9c18cbb11fa2e72062c07f06ce03e2061c05d1b3101de37d864300ed017631980c3018a031c566861300fe1a74360883d101e4e0c10b8e5b0c6620940a1813b29ea0d9402e40c780fe1a74360883d101e4e0c10b8e890ade04ec00c83d71aa1031634e807f0d8220f44079383042e18cc3f280c50ade04ec64d817b19510316309869d00fe1b0441e880f2706085c72d85b5104a03140a18b9d29ea39c458d40c59516030e309869d00fe1b0441e880f2706085c72d8e89079a024434a818b0ade02e42c190591e0e0db464040b989a65394a9040a381462eaa059ca691e6218ec5e740a78142000a04dc36508d1023e516806f00064a440398c33071a3e2a042c6890f5620ba037c00300ea335c0538aab1872026c042836d072e023c2f5806f0f5a27ec44e9080814f30e4354837b01360e5c042808f0d5e029c0e48b3f12022f0c96986510a8200bc6998d29011e540c688845f1a5e16d459f813b003204a42708a3707fe1c4c70e950d05de09943678fac805f20bc01794231d95029e34c812e80df023c03294531fb601ba04dc09b011e01945df409b810a4b4c3978d2e810b021469840978d2e18ec4804085800630e4699864d011e021459f80651a5e025c44a40958c723ae2042c08f00ca2cfc0428d2f013602540018b850c1604245e4409b80ea026c6978ba9010a2cfc5ca81e08137019404740858b06023c04d80a700ea000c5c28893071a1bdc724839d01720212053c30d0b06025c04786f700ea1ba4449838d25220e72052c5b306fe0bc435282390c1618a449b878f0f263ecc3af851f0be5026e04d8b3f011e019469780a505b2067a052c003127d026e59f808f01360194697409ba70a1dac406878d0c5201d463c40998d961b4c35886c6812f025c04786df0dce579a04bc6e70dbe023ca7f8b3f012e01d46978697172a18c49708893071a026c39380990eb6029400c80a705be2ef45e4882104c62ac2053cba919a6336c10e8ab0814b023c37386df29fe01d437186ff027627ec363889d03de430a04dc1c9215d026604b8d2f0d2e01d45ca863124a21b6c5d48cdb0eda31e204bc6e70dbe52b4047409180ea000c00b408f800625040478bcb0006172400e8c3a811f01d40018b3f19ba30fc1ec87ad0f32326477a8d3e811b26ec31b8a3080df02a439940658c7e1bdc0328e3506121b4a032c63f0dee19ac032806f011a1114759408d8dee18fc08085da80df18fc37b80650cc64b8433584b90aba21ec1c681cd1c51019631f86f70cc64b8414a866b1ba201942ae887b0ab653a403790b1097218fc046848b02f9023659f849310e901be184825280cb18fc37b866325c20a543358dd100ca01a602a825280cb1bdc31f866b00ca11142f185db0d0222aa032cdd10ac604ec03a8b3f0a160642031c73b22d6007c06381a0803b01d400e822b269900764a98f170972256c116801d21fe1bec323813105a23a0c063827b0dd21664a7e865a80af179c2bb405187d6039a027c34513a9009e0138706807b009c98e402b804e4be2006c5bb26f600341fb86b70b7605e46e2907f01021764aac894a801b37142dd94d90012474c7e4800d27ce106c2f280651f3200f425c887307e611141e7931124d24764ad087c90e4600ac04b8951128640642a39260805721cc2dd81790d6e00ac924403d8b76536403291d31f92115401e8450801b3f242dd81db29b2474c00691e326f600f60328f99088a17648ef803d23b212f44b6403d820a128c00480630836) (q (ReplayFast.packedGroup 6 0x85c9c1883f007600d434a8d41277d01060598612805304ec01440378056014a01ac03527e620f44078021005235749c18217021d00d602d86128053184c010805b026620f43f2880f0d7a00ec014817b008500a6099883d0fca17dc03340218052024401b8021006a01e417c88fa806f184c014805b026620f440780372706085c41286330b6a499c1e68459012201e472d80a90076154c54d8e5113a100de014809100f21af43098087014602f4060803700c202ac2b28040806f1af4014809100f2184c04380a31ede02f406080370e82134c061827f0dca3a0a061c07924ee309c9e08564817b00a432482b70612024403c80290c92184c04380a3056e02ac05992f703de0bec14687e109a6125493b860e8167013c01440ab805208a410b8133108e1dd441e87e5101e016c1e680610ba217540e386770daa013c27c8ac5142232bc8478cf081470d4c1848f66810f00a4099883d101e016c32483bd042e4e0c4b740419cb60102033c88700310186043813e8053019c01480cd0b8e0244030805b174a028c5f1813b00f2299c5e98e8517ad028e34e806100761b0c4df406180520334099883d101e016c9c182171cb500a601480670276028c03085c70d2a02a463e8732814720f40998612805311cc02d80610b8e019c5d9807d00524f1a030c0611732028c34e86c30075028e03e8bad07c901862e3809100f204ec051403987a201ba015c0ab0dbe0adc3a080ab0dbe0ac4a1982b7017a3d9c14683970b3e02042ba857b00c20af49e581f9007219149d992ed00561f343964039872e0e940ce803908c211bc25d93b92516127c01540ab915e1b8436e86ed07661d047cf4085a392470c2bc909c8083169403e8085008201e40558a2d00862b746c989211a0d02ae04280410b8e01e402d80ab13a20c3c05493731da102ae020808500f204cc4238775107a0c3c05480431ace2b248478cf4810b01042e39507033101062e3803b00f201041c68085003207bc03e8913237a24ac4c89229139501068019341071a07bc03e8913007655946f282d502e6010484140a580fa4b246354085871a0d344c091bc80f3134c466405d85f60d141da40478082430a01dc03b008e33e201dc0750076541401d8065008e33e401d86f908ba0d2c0c081d1010a017462b8b5d00f2363a042c03b030226944e480d314410176631803b0df207442d28149010a2d9403c8bd4808f011c6cc80650075011e01d92e118c62d9402e8643061a011c2f281550c1608e41bd8397071a4572023cd9b014a367401d865126d61abc02e837b061a171c1cb8047036e02ac2cb80b32a0a01bc4c386170032343c1c691ee816700ec32886af26d606dc319854100ba190c34b80b3042e1bc403e40b3803202cc71588150ece55da059c04700320f5c87e40ababce00bc09380da814b029401d405d80ba072402340a5a6d619440df80a880bb0dec5f6809716c900ee0528d9f002e367c34e80ab016600eca358d9f00ba269201dc0ab0166367c023803b0392031201dc0ab016618dc6cf80a5008e32044858cbb06d6035401d40b397da02ac6cf8133107a2094407805b0d3a011c47e80b30286017409d8a0310422822059cd9f0186287a055c0ab1b3e04cc4238775014a33fc65f8bf31d562da2055c0ab0276011a055c07d014a33e40558d9f026620f402d8695008e0d940b780a90e663c7c6d140a5814a02cc6cf80cd0bca04cc41e880f00b6396c10b814d00ee011a059cd9f014a03340278d9f014a03342e38f091cb608c410480b30d6e3c2472d811d0c0102ce6cf80a500ce2fc2052c0a500fa367c03f93f3107a02ac34a8047004a1bec40c80b317e654cc6ab8367114d02ce0558d9f0df6076cad2863f17da09cc0628e951c0102ae47e8d9e814b367c50f80c31b450266001817e81270f54037408587624182023c0e5010a03cc07d80470696456c2af89310d0a23e2023c0f3010a011c3578dfd16ca03ec07e80e51b32318c67c80a906f6025c5f6404781fa03ec079808501ca031c023809316ce2fbc67d89d318ca35c416f80490d32521432586610165024e02380ff01f62d9404c8cfd2752024c5d8409996ca011c07e80ff01f602645c48c67201a024a04ccb65008e03fc07d80990b1a296c3b58d7281330dec5b2869701f603cc042809717e254145f380a51739011e07e80ff01f603cc04280e5018e0404341869b250a02cc0828697008e2cb458389a5202e0fc2023c0c701ca03fc07e80f302021a6c0428683250a03ec0598105008e319c67e8bf11aaa0262023c0c701ca03fc07e80f302021a6c0428683250a03ec05981050abe011c30581091852337c5d894f5047202ac7fc937d1ff9042607280fb016603f407f8109171225c404941098d2e03ec063876b06f626dc2bf952e820b2d9c67d8a1f1b4231946a9837b03ba08e46fa866f1f8104060798dfd010903fe0798a9d01fe4b8453b40ff948a03ec52f82df01ca2b3c31d8697010a031c9b2876b290a166c5688de5160602a207dc0fb01e64d8c04240fda5c203ca07dc0e51b3203cc07d834b13a903ee07992e10a6e1a5c67c8acd1aa2318c09c80f98c72109206dc64325c21bdc7218667105d021606d800300ea02145b5828b011d02661bd8096810b021403a800300de039407d8099159e319467d8a1f1ae2) (ReplayFast.packedGroup 6 0xb72020c0a7000b1ae400284e705f604f408b804b1cb6005c002813b09ce1ae409e8117015e139c00286b905f6000c09e81350096156408b8079012200d403580411606476c25d82191b89010605f86970276020c39887530e3a1e04030938d079a44fc02082790085012e42083090096020208bc98310823f72059c0dd00ed018605f80610166014a030c061007601f403b83770182064a059c60b0b06165c2ca807d00ce18e403b80b306ca2a9a07cc2970189015608d87108063409c77a402b818a07bc1a6850f052d008e07c8023022e0f8c232813b00562fac184864324b60ada015c02b022e0fd402992530062047402a403181f2045c0118445162605e4018813b24b6014c92984d502be0314129820b214e013a08bc02b021f005c031c0eb00a500ae02980f92a960fe444f95af29ae494c011810f0056018c07c802304064e5c70f8f53072256fa031c02500c622b2087c0f92a9601d207cc0f9017e043c1f980170223182c029410f81f202fc078805281f3043c088844522b6045c07c8d030c162cba07cc69709a604ec08c860b1696405c44d80f9148d046634b8d5b15b230d42ab80f8822f01945138111088a456c08786f7222a01946c6811382920c3468080bb06f60c5438a88671d163752088c111022600cc5b7411380ca2db2088c06501e203ac6d4410fa5c2043c0328c6b0c162c22087cc6d2586157c001406f881601ba086c40d00dd042e20e806e8213109c0374105884601ba080c42900dd03fe21a806e80e301c403740fd888201ba07dc42f00dd03ce21e806e80e701cc03740f18c2201ba075c61700dd0396219806e81b7108403740d5887601ba069c55100dd012e33f804a815b182c08640ab80ca0092050ce0300d5027618d80a08097012c401402780be009a031c075018100de34c8c7317fe34246b0836b06f6339a015c117066200940f8401d80ea00d437d8e8312a6007437d86430cd61bec32184d1092635a4015818f0a9d00ae01586e918ba0694aab893a803b007400b85b512b61bec321809d1e2e254c74195cd09a2192c32c80f500c600dc62e838f266a02ac35a853f0d1a042c30040ab807602ac056841900cd018e37d86432b9a254c7418062813b1bec32195cd12a619644ad8f1709a203d47418389013a018a066c07b0e6e019a00bc0171b59031e00b8118814f005c053408f802e023a050c0170141031600b8a2c8187005c09540c1802e03c2035c01700d502fe00b8db0817b005c4b140b3802e2f6a057c01713d502b600b8d768157005c46740a5802e17a2051c0171469024600b8bd8811b005c6194087802e528a041c017294101fe00b897480f7005c6c94077802e341a033c0171abd018600b8adc80a7005c5b9404f802e2ff2026c01718e1010e00b8b248083005c57d4035802e36ca019c60900dd00a601981512181008612f8f94802f00a401a8017004202441a280eb00121022014c02111fa00d409d8035128201e402080290a6e010a020c021006a552c4a04035804223f40278021006a0104029869d0122076c02d81c727ce01fc360883d0fca02a47a78631028a534493183cd009a21f462f405b9886080c6504053804201042dd8035015201fc02793f320b220f43cc8941120a05141b99084809f01f4020803500fe0d9c5c5804da7e620ec3c6869d06fe21a4178864b029501060268035002e008447e8941008217ec482404d806a02a400b802100520074021c69d00fa53240218daf018a2fe2021c07f1a76409201ac017004201fc35e807b0121005e00b802111fa00d43728583008601342a988fd0169013600b813312661a742a283770289010e47e80910b2e038a01ac02111fa024402180e30086008447e8091006a061c47e80172992154a01ac78b0069010e805802103b60244098815080430244029804f009a010c010807f00f22f4ca43905880a70134021802114c5013e021804f009a02a4010807f14c64162027c04d004227a2026c04d004236aa026c02100862b5c03f93f3107a1a5403e83692bca3564029809100421a5456b83692bca3564269804f1a025184026405380fe00844a0801718d6134c2ef404380a6010c03e8f670392008434e807f0106072c2db8d0080a7010c010807f0052014c03b807d1a020d940b781cb00b60724768405b804204ec4944053802e00dc0ec801700764284010807f1c1e20ec91c878d209a31ac03e80a5181e13f42cd949d028236a41118229015d010e01080910086014c5e98539011a01e4351803b0d862f82029c043002e0e54048807f00a6020c32084d3017e279c932839880a7010c00b86fb05361af4010807f005204ec054892920b2383c16788430ebe014c1848f631312437c5c3405380421af40298367035e3ac45ff40539832223466540438276010c099883d0d7a008403f80290d2a02a44948733180a1bec72d8f09068a53841188a8f005a09042b2891e808704cc4238775012201fc01480210c622f4c021859709a6126402981d30df6396c1a28e4f29c209043bd405380423aac5fb4043999a18dc5d0404181c62502014c091004200a45978b6d117a23f4579836b16e218dc62d8035920e02a2014c6fb012200845b681db003a43fc3f68af310622d2c056863d0b06044c62d40218082184c02d8133107a203c01080290ade)))) (q (q (ReplayFast.packedGroup 6 0x8445840b38042226a058c0210fe502be0109316815b008444740abaa06000a053d3d3000502969b18002814700849dd40a18522000a04cc709000502463288002811f4af4001408d8aba000a045c6b30005021e3588002810b1abc00140838abe000a040c6f7000501fe0108d0a80f700845984077804233d203ac02119c101ae0108ce280cf008451d406580420e32031c0211a01018601081ee80bb00844f7405b804227b202cc02113e5014e0108d0480a30084644404f80422cd2026c02113e1012e01089c4808f0084599404580422eca021c021185501063648002807f5414001403d8042207a00bc021002d009e01e810d004d00ae00180050abe00a604c80008023009401480030042001467a855f00220c6c03c802b0dee37f432886830cfe144c72483cd03a6522c0168035007e044c4f7403f80421a5c89f80ad0eb6275c39340358042340a016c021165d00ae001802100f2308c57f831b185a00042af80110dee37f4328867f185e392430583090196138c5c14029805200b401581dd139500b6001855f002218c437b8e4f1bf900ae001802106da157c00880790dee37f4328867f1c92032c82a8c4503de0a64161402980060db42af802914da07744d293650042000c000830903661944321890302aa094a014c00306f60c6c03c8005007616740148697142a353431c8df48053285c3aa8cb4804b4b84001402180060d2c000401d80060944985868d27a1006e06a80db1f71003e00780fd01ca04247d5400f801e3ed40858fbe802b48640828fcc801f03fc08092028003000c9708003003a008400086f700ca54149b587f11ca64b8c2af867f0d0a00ac4728dcf001e428452180e113aa2a3c07a802912624f940d581c50316540c765803b11ba237c0428015007e433443f80ec801f0e34000c01d004a0944000801b005a00940078b6e8043006c4bd91b712f6006c9488f8b01f646fa00ac015029d003e00e85e504a202dc00e85e504a2006c00785e5003a239432d401d8006008416b820d006a060400e80b716dd0076010820d006a007445a4035871a008600180ef00361bdc015802d134a00841d788e8805b46fc12e9194805700046018025a6d6000a00ac01504724f22010c01b008e009200ec1530005006e00180170df20dc41d7401780064b8448940158b3a2d7a009c5470031004637386e50cd6000c37286d3000a026411e851108a5003648d860b0df90026032800380060044004809d014e0034002834d12d2004a001c009027601f40018067002e1a5c021800d00ee020c03040038006002403c810e800700340048079000a000c046838d013246fa009c00d001200142b4802a802304ec004400d801201d403c8035003a027409d8083002e1a5c05e80a30e621fdc01d8009000a021c066400980220034004830f0026396c00480c526821594063905e801b014c00880130df600344c48001002a00242b28a8f00422e1a00ac009061d0036004830f0012004c054801d0032013c029807b001a137c00b94e109f61fa43ad938500ba02fa006c01300ea002403f86fb0c7e089c0a8800d0242524c0628565151e2e1c01081468013004c00e8009002a00b400d90a10462371200ac009002601d437d801d002a396c78482fb29c21ae454792a50eae0cec0408209070e016486f833101c2551200ac0150012004c00e86fb13120004020893102c6030a020c0130df626240208f6321bd010600986fb1312030c00040158616058c0204009802601d400a800900b60106061808a802300640088013068a031403d804d003a013c0548699008201f41b395cf191d00c610e80308023004c00e8345006a013c03e804d00220dfc77a86a905e202fc3cd879d0f061d8c18b8233194217fca758016802701f40288045002e004c00c404598760fa402580450005004e03180510152010400983cd012601dc033869909a638e4030c0c10135004e05980350d3202a4020873300264f643d6806100ed018e01a807700a211d4025801700820d9442480b10eb61dd46b1882100c3507c13180528097190c025405180a21a6400c4051814a02a403e80410e661eb402780531d5601da025c22504560fa410a40418082019c021c6350069010602080170c6600d2020c0350c6e01040218045000630ec027404587de4fb407140438156165c45f80b88083007403a89050bf6038a015c1ef0182432a011c0eb27b1004e08a8034800b004c0b38023002e018c0b380230026001403a813b0089009606780d68047004c0b3800509ce010401580250086143c184807503de030486790cb004603cc0254043804a144c03a8060805704ec021801302ce0014028929100ea00aa028c63f00a2004c0b38adb00ea028475a4061869a07bc06090c5218e042c082804b1ba23cd2025c34d03de03048644043800a004c0b3828b0616010c0028ea716b5010e21b80051d4e0104273851300863dd4ac64041800a139c37385110a1a012c020835101ce16fc7538eb48083004c0b380408097059c009850d26fe144437385e10a1a16541848075252207bc07c4041861201d40478052802702740208167002604ec0518167002e012c0b3801300a60874027404b82ce04ec0418017017e16cc03c8013012204442d140418ab2129c002c00500820c6c00140438dbe) (q (ReplayFast.packedGroup 6 0x182c0104017804a009a007c009004a009c037807f139602dc9b986a901090036016808d000b00944d28b0916be24741bd80550b3a00ea001c003011e022c048806501723e8a001c009011e022c7e88003001a3e8a001c08f01160192000c001004a002400b80050006269402e804d00fa003c025400380064a4400b8005073a002400e80ab008201ac7cd807300f6011c01991ee803b00440698017000a002400e8067008e01e48b186a5003640c2002c0092522009405c80bf001a02dc00280731f6a0104040806c802f00940658025005e0024008802d002e024c035805d0c82011400e4017805a0094017800900064a4400b80ab00823e6c8f7807301d6017200bc02d00fe002400e805d00b2031c011400180064a44012802b000200a40048041002e00f4ad7889f006226940288f9b21a2059406790648063000c9488025099e4e5c12a4029805600940048641005e01fc0148045002200c405f80b7000a02f4039810280630024008869900fe009401889a50fce02c4013880916464d743548b08806300240088699005201fc00e80c70062030c062809301d61f7a018c07f26e62022015c00325220094015803101720e740048641008a28a400e8b0d1642292c01386a9285900760048003252201cc00e806101d6030c79b40318022000c94880250c8200c405f86a500360e74060804510ce1f9c3ba80b3074100760019291003900c6078800900064a4401280210062413400e89cc806303c43208025012600c405b807301a601fc0818081017900c62d980f10042006c3528003252200941ce86f3008a217c43084f1101e1e2407b93dd0ba1003e00d800e805700440159291004a00240208031017e003405b800500e63ed2018c0090082000c01880f1006e024c8f7403781e200840208003252200944e68c4700e600e47cd403180120104001802500a2006c8f8932523de454c01980ba8057009405c803100562c345908b4f00121a6401386a906ca162c04a8b748063009405c80032522015c01b800900e600c402080711f35015e01280b900064a4434c80090082015c7cd8073145e273c50380270d5218e42c5808580fa0d9475c40578072015a002c005015901ae002806a80270014009408181020222041c00501ad01fe00280a880f300140664071800a0f4a037c005141901b600289fc80bf02043354057800a3452028c0051d3d013e04095ca808b02049264041800a0ffa01bc005141d00c60028d80805700145ac4029800a15042a18087011d008600d823906f64ff454b88610cf23ea200cc0050032151c03b4011800a0062007c60b0b661fd2002c025019600140148005002201dc040809d013201e46c7807d1b1a31646a683650d2e18e4354800f1d72161c01d401180420194002802b00524d0401885a7027601b400882d5132100c6002802b268201940d34027809e006c01880410c82190c0138a2f16ea00dc6c0800501da363a013c0410062013c00d8697004e011409d801115b1011603280a90036011401a40278c86009a020c64b0081009e014897b2522001405c8b6f0032024c07580271f4e47bc12b8311223d00c6027864b012200ac03280510062010434b80a9008b190c318837b0d52006c325807d016a026cae38731274e440c083878d277a12cc0dc866511aa1da411e823304aa07f2018c0510c960244015804f0032014c03e802d008219043218075008a0f5c0184051812200ac027904d015202043258dab00fa006417886991d3a2fdc3218662809f31ac584864b003631b406580910056020433180a90c86010c04b8b8a803700943268c6f001f19342f2830d0036003c4bd9291005a08e407880e7004f45749be84ce803b01cc7d3400f80361934004807f009e1a5c2d982390c160c3402880e705e2003a00dc01b0c9a19545b8837b0d4a4d941ec876b04720b7c3d787710f061e2494a831505e60bd402f81bd00ae09a413680d90436149400e807300e201bc013401d807e007202bc3d90f5e1e0c11c837b062a1dac004808101e2028400e8149144d00760048d948037037400e837b061a193402b80810c86006a02bc64b15f21a5c30580410c6219045eb89bf1bea03a4533813b17c501060408662803b00243268c0106f60204321830d00371794ae5806500ad003e18686a5062e1e3c3c992e50ebe13742f9800f00ee148426f8517002a4d0483e400f814e166c49b4003804a25ea000c0250002000c04880610146071400780af01c20104269808300361974733401b810a0072007c0af039a02ac0714003800202440208aa3004a02440078009281a0004020866b0dbe0294001808502c6347c228400f8002024400d8003015e00240209283039a1ba432083ff001d020e23780da807b00f404180e501fe3e9a041cfa101aa47e201ed1eb1f3603f48f7401d803a17fa00ac0830031003e007801480374bac01e401581de006c00a40ef9f5e482407d91fe815b02b4049904c80d70064049803900d5008609d8060801b00840064037804200da076c021022500be010802e81cf00849f740e3804223aa070c02111d1036e010882e81af00840d84003837e000a066c0210fa9032e0108912816b008405a40c780422742062c0211bd5030e0108b568183008449c40bf80421bf205ec02105d502e6010862c816f) (ReplayFast.packedGroup 4 0x6c009860b005e008462c40138012004a002c001007e001200fc0010022003c01f8017005e363a007c001007e0062006c003047a190c02f400b814a0002003c03f0001000e0088001001e002c00b800d004a007c01f8003000e00a462c8d9127fa0124319885f17d220944c586430c4e2b2402280d1007500a6005801701221504017400f8002003c012801f0d2e00fc00880770d4e137c01c400d800202442a0800c803f002c0078011000200240488541007e018c009c0291b19002e000800b003e00fc6c780130062004200bc009002d007e514800b8016007600e89a48017002c034801e804716cc01b401f800200fc016800580320012005c001007e009400d8ea526fa093c1289325009e548c052801f01be002c32180c9123a027c5794003800200fc001401d9452008c02d4003800600662a080910022006400e8547134a008c514401d801200640128541012236345af8d8f003a316200cc01900b5000e00480010006023400780330022020c03b80250d4e137c03180398086014c2da8037819601f4178867d1dbd00ce0008003002a009400080090062000c046802718b24ff442f93ab007500c60048025004e00be01d93952756217a015c001011a00a600484df004a31ac7459524801f003c02d40238012009451389cb003b))) (q (ReplayFast.packedGroup 2 0x18c04880230069003e3a08002801b00140048082800b00040048005012200542a0803f001a289c0158d8c801b000400480050122005434c807f007e009400580170396003405a8731247255a40048001000a072c04880150d3201fc2a086a709be2c64ad18eb8800b000400f800f007e001400e8011004a) (q (ReplayFast.packedGroup 1 0x16c0318043000e006403b81610292003422584490016009c03a8eef08ee1fa43b1862700a500360048011000a0034012804300b6001c03b84df0d52) (ReplayFast.packedGroup 0 0x800300120094008800f000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37625 : (runProg 6 (evenMask 217) (s37625,get4 s37625 0) p37625).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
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
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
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
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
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
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h48 h63 h64 h74 h76 h84 h88 h90 h93 h94 h99 h109 h112 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37625 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3742,Z6973,(R u1 Z3 1)⟩,⟨(R u1 Z830 1),(R Z4850 u76 76),(R Z7799 u99 99),(R u1 Z830 1)⟩,⟨Z1760,(R Z5299 u117 117),Z1760,Z1760⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6076 u99 99),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4023 u48 48) u76 76) u112 112),(R Z7292 u116 116),(R (R Z188 u76 76) u84 84)⟩,⟨Z1049,(R Z4966 u93 93),Z1049,Z1049⟩,⟨Z1942,(R (R Z5513 u93 93) u109 109),Z1942,Z1942⟩,⟨(R u121 Z2955 121),(R Z6441 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4371 u93 93),Z7503,(R u7 Z339 7)⟩,⟨(R u121 Z1276 121),(R Z5090 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2162 u10 10),(R (R Z5632 u48 48) u112 112),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3319,Z6728,Z3319,Z3319⟩⟩,⟨⟨Z625,(R Z4734 u76 76),Z7652,Z625⟩,⟨(R u63 Z1568 63),(R Z5208 u93 93),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2320 u61 61),Z5774,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3531,(R Z6830 u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3792,(R Z7014 u116 116),(R u65 Z23 65)⟩,⟨Z887,(R (R Z4878 u76 76) u109 109),(R Z7831 u99 99),Z887⟩,⟨Z1821,Z5431,Z1821,Z1821⟩,⟨Z2731,Z6224,Z2731,Z2731⟩⟩,⟨⟨Z261,(R Z4121 u84 84),Z7367,Z261⟩,⟨Z1092,Z4985,Z1092,Z1092⟩,⟨(R u7 Z1981 7),(R Z5537 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3021 57),(R Z6512 u88 88),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4432,Z7542,(R u74 (R u65 Z415 65) 74)⟩,⟨Z1372,(R (R Z5110 u84 84) u93 93),Z1372,Z1372⟩,⟨Z2204,Z5670,Z2204,Z2204⟩,⟨Z3357,Z6767,Z3357,Z3357⟩⟩,⟨⟨(R u74 Z689 74),(R (R Z4758 u76 76) u84 84),(R (R Z7698 u88 88) u99 99),(R u74 Z689 74)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5229 u93 93),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u63 Z2417 63),(R Z5823 u109 109),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3596,Z6851,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,Z7206,(R u1 Z41 1)⟩,⟨Z942,(R Z4911 u84 84),Z942,Z942⟩,⟨Z1837,Z5454,Z1837,Z1837⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6292,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z292,(R Z4172 u84 84),(R (R Z7442 u88 88) u116 116),Z292⟩,⟨(R u7 Z1139 7),Z5015,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2024 u99 99),(R (R Z5564 u93 93) u109 109),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6589,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z493,(R (R Z4564 u48 48) u112 112),(R Z7588 u28 28),Z493⟩,⟨Z1392,(R Z5132 u84 84),Z1392,Z1392⟩,⟨Z2242,(R Z5709 u109 109),Z2242,Z2242⟩,⟨Z3425,(R Z6791 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z733 71),(R Z4782 u76 76),(R (R Z7741 u28 28) u99 99),(R u71 Z733 71)⟩,⟨(R u65 Z1692 65),Z5249,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),Z5898,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3644,(R Z6868 u99 99),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3883,(R Z7254 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z982,(R (R Z4930 u48 48) u112 112),Z982,Z982⟩,⟨Z1885,Z5479,Z1885,Z1885⟩,⟨(R u120 (R Z2925 u116 116) 120),(R Z6364 u28 28),(R u120 (R Z2925 u116 116) 120),(R u120 (R Z2925 u116 116) 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4316 u93 93),(R Z7471 u99 99),(R u71 Z322 71)⟩,⟨Z1194,Z5045,Z1194,Z1194⟩,⟨(R u57 Z2089 57),(R (R Z5601 u48 48) u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3198 126),Z6672,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4652 u48 48) u112 112),(R Z7612 u99 99),(R Z544 u76 76)⟩,⟨(R Z1472 u61 61),(R Z5159 u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2289 u112 112),Z5738,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3475,Z6810,Z3475,Z3475⟩⟩,⟨⟨(R Z780 u48 48),(R (R Z4824 u76 76) u93 93),(R Z7763 u28 28),(R Z780 u48 48)⟩,⟨Z1739,Z5271,Z1739,Z1739⟩,⟨(R Z2611 u122 122),Z6000,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3706,Z6912,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R Z6983 u88 88),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),(R (R Z4860 u76 76) u109 109),(R Z7810 u116 116),(R u65 Z847 65)⟩,⟨Z1764,(R Z5308 u117 117),Z1764,Z1764⟩,⟨Z2669,(R Z6096 u116 116),Z2669,Z2669⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4044 u76 76),(R Z7309 u88 88),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4970 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1957,(R (R Z5517 u93 93) u117 117),Z1957,Z1957⟩,⟨(R u121 Z2959 121),(R Z6456 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4390 u93 93) u109 109),(R (R Z7512 u28 28) u88 88),(R u7 Z343 7)⟩,⟨(R u90 (R u74 Z1328 74) 90),(R (R (R Z5095 u48 48) u84 84) u112 112),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R u74 Z2171 74),Z5638,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3325,Z6752,Z3325,Z3325⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4740 u76 76),Z7661,(R (R Z651 u93 93) u109 109)⟩,⟨Z1585,(R Z5214 u109 109),Z1585,Z1585⟩,⟨(R u62 Z2358 62),(R Z5790 u109 109),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3547,(R Z6838 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3806,(R Z7032 u116 116),(R u65 Z27 65)⟩,⟨(R u90 Z907 90),(R (R (R Z4884 u48 48) u76 76) u112 112),(R Z7844 u116 116),(R u90 Z907 90)⟩,⟨Z1825,(R Z5435 u109 109),Z1825,Z1825⟩,⟨(R Z2741 u61 61),Z6240,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z266,(R (R Z4134 u84 84) u93 93),(R Z7393 u116 116),Z266⟩,⟨Z1102,Z4992,Z1102,Z1102⟩,⟨(R u7 Z1990 7),(R (R Z5543 u93 93) u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z6528 u88 88) u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z424 65),Z4448,(R Z7562 u116 116),(R u65 Z424 65)⟩,⟨Z1376,(R Z5116 u84 84),Z1376,Z1376⟩,⟨Z2216,(R (R (R Z5680 u48 48) u109 109) u112 112),Z2216,Z2216⟩,⟨Z3375,(R Z6772 u99 99),Z3375,Z3375⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4764 u76 76) u84 84) u117 117),(R Z7708 u88 88),(R Z702 u94 94)⟩,⟨Z1642,Z5235,Z1642,Z1642⟩,⟨(R (R (R Z2450 u109 109) u112 112) u127 127),(R (R Z5838 u48 48) u112 112),(R (R (R Z2450 u109 109) u112 112) u127 127),(R (R (R Z2450 u109 109) u112 112) u127 127)⟩,⟨Z3613,Z6855,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3866,Z7218,(R u74 (R u65 Z63 65) 74)⟩,⟨Z961,(R Z4915 u84 84),Z961,Z961⟩,⟨Z1859,Z5459,Z1859,Z1859⟩,⟨(R u126 Z2818 126),(R Z6308 u88 88),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z296,(R Z4197 u93 93),(R Z7448 u28 28),Z296⟩,⟨(R u7 Z1148 7),(R (R Z5022 u48 48) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2055 u48 48) u56 56),(R (R (R Z5570 u48 48) u93 93) u112 112),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3116,(R Z6604 u99 99),Z3116,Z3116⟩⟩,⟨⟨Z503,(R (R Z4594 u48 48) u112 112),(R Z7592 u28 28),Z503⟩,⟨Z1427,(R Z5138 u84 84),Z1427,Z1427⟩,⟨Z2250,(R Z5713 u117 117),Z2250,Z2250⟩,⟨Z3434,(R Z6796 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4805 u76 76) u109 109),(R Z7745 u28 28),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),(R Z5254 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2561,Z5930,Z2561,Z2561⟩,⟨Z3651,Z6874,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3898,Z7261,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z992 u28 28),Z4935,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1897,(R Z5486 u109 109),Z1897,Z1897⟩,⟨(R u120 (R (R Z2929 u88 88) u116 116) 120),Z6384,(R u120 (R (R Z2929 u88 88) u116 116) 120),(R u120 (R (R Z2929 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u71 Z327 71),Z4334,(R Z7484 u116 116),(R u71 Z327 71)⟩,⟨(R Z1206 u56 56),(R Z5061 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2117 121),Z5608,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6696 u116 116),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z555,(R (R (R Z4657 u48 48) u112 112) u117 117),(R (R Z7616 u99 99) u116 116),Z555⟩,⟨(R u62 Z1510 62),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z5748 u117 117),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3500,Z6815,Z3500,Z3500⟩⟩,⟨⟨Z798,(R Z4829 u76 76),(R Z7769 u99 99),Z798⟩,⟨Z1744,(R (R Z5278 u48 48) u112 112),Z1744,Z1744⟩,⟨Z2620,Z6016,Z2620,Z2620⟩,⟨Z3712,Z6920,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3778,(R Z6993 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R (R Z4864 u76 76) u117 117),(R Z7819 u99 99),(R u65 Z854 65)⟩,⟨Z1787,(R Z5421 u93 93),Z1787,Z1787⟩,⟨Z2676,Z6180,Z2676,Z2676⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4080,(R Z7325 u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1078,(R Z4974 u93 93),Z1078,Z1078⟩,⟨Z1965,(R (R Z5524 u93 93) u109 109),Z1965,Z1965⟩,⟨(R u121 Z2963 121),Z6476,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4399 u93 93),(R Z7521 u88 88),(R u71 Z364 71)⟩,⟨Z1358,(R Z5100 u84 84),Z1358,Z1358⟩,⟨(R u74 Z2180 74),(R (R Z5656 u48 48) u112 112),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3333,Z6756,Z3333,Z3333⟩⟩,⟨⟨Z667,(R (R (R Z4744 u48 48) u76 76) u112 112),Z7682,Z667⟩,⟨(R (R Z1603 u93 93) u127 127),Z5220,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2370 u48 48),(R (R (R Z5798 u48 48) u112 112) u117 117),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3575,(R Z6842 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3835,Z7185,(R u65 Z31 65)⟩,⟨(R Z913 u84 84),(R (R Z4890 u76 76) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1829,(R Z5439 u117 117),Z1829,Z1829⟩,⟨Z2772,(R Z6256 u28 28),Z2772,Z2772⟩⟩,⟨⟨Z270,(R Z4148 u84 84),Z7407,Z270⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5004 u109 109),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u7 Z1996 7),(R (R Z5551 u93 93) u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3047 121),(R Z6548 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R (R Z4488 u48 48) u112 112),Z7569,(R u90 (R u74 Z472 74) 90)⟩,⟨Z1381,(R Z5121 u84 84),Z1381,Z1381⟩,⟨Z2228,(R (R Z5688 u48 48) u112 112),Z2228,Z2228⟩,⟨Z3382,Z6780,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z713 7),(R Z4773 u76 76),(R (R Z7728 u88 88) u116 116),(R u7 Z713 7)⟩,⟨(R Z1655 u94 94),(R Z5239 u109 109),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2507,(R (R Z5845 u48 48) u112 112),Z2507,Z2507⟩,⟨Z3617,Z6859,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R Z7225 u116 116),(R u65 Z67 65)⟩,⟨(R Z968 u84 84),Z4922,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1867 u99 99) u116 116),Z5467,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u63 Z2839 63),Z6328,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4223 u109 109),Z7453,(R u7 Z310 7)⟩,⟨(R u71 Z1171 71),(R Z5031 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u120 Z2062 120),(R (R Z5577 u93 93) u117 117),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z6632 u99 99),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z515,Z4616,(R Z7596 u28 28),Z515⟩,⟨Z1450,(R Z5146 u84 84),Z1450,Z1450⟩,⟨Z2257,(R (R (R Z5725 u48 48) u109 109) u112 112),Z2257,Z2257⟩,⟨Z3443,Z6802,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4813 u76 76) u93 93),(R (R Z7751 u28 28) u99 99),(R u71 Z749 71)⟩,⟨Z1723,(R (R Z5261 u48 48) u112 112),Z1723,Z1723⟩,⟨Z2584,Z5968,Z2584,Z2584⟩,⟨Z3666,(R Z6879 u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z160,(R Z3984 u76 76),Z7268,Z160⟩,⟨Z1023,Z4955,Z1023,Z1023⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5492 u48 48) u112 112),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z2939 57),Z6404,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4343 u48 48) u112 112),Z7489,(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),(R (R Z5065 u84 84) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2131 u109 109),(R Z5613 u117 117),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6715,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z603,(R (R Z4666 u48 48) u112 112),(R Z7630 u116 116),Z603⟩,⟨Z1553,(R (R (R (R Z5174 u48 48) u84 84) u112 112) u117 117),Z1553,Z1553⟩,⟨Z2302,(R Z5762 u109 109),Z2302,Z2302⟩,⟨Z3510,(R Z6819 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R Z808 u112 112),(R Z4833 u76 76),Z7775,(R Z808 u112 112)⟩,⟨Z1751,(R Z5287 u109 109),Z1751,Z1751⟩,⟨Z2635,Z6040,Z2635,Z2635⟩,⟨Z3719,(R Z6944 u116 116),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3784,(R (R Z6999 u28 28) u116 116),(R u65 Z19 65)⟩,⟨Z871,(R Z4871 u76 76),(R (R Z7825 u99 99) u116 116),Z871⟩,⟨Z1791,(R Z5425 u93 93),Z1791,Z1791⟩,⟨Z2686,(R Z6196 u28 28),Z2686,Z2686⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4096 u48 48) u112 112),(R Z7333 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,Z4980,Z1082,Z1082⟩,⟨Z1974,(R Z5530 u93 93),Z1974,Z1974⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6496 u28 28) u88 88),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z387,(R (R Z4407 u93 93) u117 117),(R Z7532 u99 99),Z387⟩,⟨(R Z1364 u28 28),(R (R Z5105 u84 84) u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2194,(R (R Z5665 u48 48) u112 112),Z2194,Z2194⟩,⟨Z3351,Z6760,Z3351,Z3351⟩⟩,⟨⟨(R Z678 u10 10),(R (R (R Z4754 u76 76) u84 84) u93 93),(R (R (R Z7690 u28 28) u88 88) u99 99),(R Z678 u10 10)⟩,⟨Z1609,(R Z5225 u93 93),Z1609,Z1609⟩,⟨(R (R Z2396 u109 109) u112 112),(R (R (R Z5817 u48 48) u109 109) u112 112),(R (R Z2396 u109 109) u112 112),(R (R Z2396 u109 109) u112 112)⟩,⟨Z3591,(R (R Z6846 u28 28) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z35,Z3854,(R Z7200 u116 116),Z35⟩,⟨Z926,(R (R Z4907 u84 84) u93 93),Z926,Z926⟩,⟨Z1833,(R (R Z5447 u48 48) u112 112),Z1833,Z1833⟩,⟨(R u62 Z2789 62),Z6272,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z288,(R (R (R Z4162 u48 48) u84 84) u112 112),(R Z7413 u28 28),Z288⟩,⟨Z1129,(R Z5008 u117 117),Z1129,Z1129⟩,⟨(R u71 Z2013 71),(R (R (R (R Z5559 u48 48) u93 93) u109 109) u112 112),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3060 121),Z6572,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u74 Z484 74),Z4532,(R (R Z7578 u28 28) u88 88),(R u74 Z484 74)⟩,⟨Z1388,(R Z5128 u84 84),Z1388,Z1388⟩,⟨Z2238,(R Z5694 u117 117),Z2238,Z2238⟩,⟨Z3388,Z6785,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4777 u48 48) u76 76) u112 112),(R Z7736 u28 28),(R u7 Z720 7)⟩,⟨(R u1 Z1663 1),(R Z5243 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),(R Z5858 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3632,(R Z6864 u99 99),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R Z7244 u88 88),(R u65 Z71 65)⟩,⟨Z974,Z4926,Z974,Z974⟩,⟨Z1871,(R (R Z5474 u48 48) u112 112),Z1871,Z1871⟩,⟨(R u120 Z2858 120),Z6348,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4228 u48 48) u112 112),Z7465,(R u71 Z318 71)⟩,⟨(R Z1177 u88 88),(R (R Z5037 u48 48) u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u120 Z2075 120),Z5592,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u62 Z3193 62),(R Z6652 u99 99),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z538,(R Z4628 u109 109),Z7600,Z538⟩,⟨Z1464,(R Z5152 u84 84),Z1464,Z1464⟩,⟨Z2270,(R (R Z5732 u48 48) u112 112),Z2270,Z2270⟩,⟨Z3456,Z6806,Z3456,Z3456⟩⟩,⟨⟨Z761,(R (R (R Z4818 u76 76) u93 93) u109 109),(R (R Z7757 u28 28) u116 116),Z761⟩,⟨Z1732,Z5266,Z1732,Z1732⟩,⟨Z2605,Z5984,Z2605,Z2605⟩,⟨Z3690,Z6904,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z164,(R Z4000 u76 76),(R (R Z7276 u99 99) u116 116),Z164⟩,⟨Z1041,(R (R Z4959 u48 48) u112 112),Z1041,Z1041⟩,⟨Z1926,(R Z5509 u93 93),Z1926,Z1926⟩,⟨(R u57 Z2946 57),(R Z6424 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4350,Z7497,(R u7 Z335 7)⟩,⟨(R u57 Z1254 57),(R (R Z5069 u84 84) u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2157,(R (R (R Z5625 u48 48) u109 109) u112 112),Z2157,Z2157⟩,⟨(R u126 Z3303 126),(R Z6721 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z618,Z4688,(R Z7643 u28 28),Z618⟩,⟨Z1558,(R Z5181 u84 84),Z1558,Z1558⟩,⟨Z2310,(R (R Z5768 u48 48) u112 112),Z2310,Z2310⟩,⟨Z3521,Z6825,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z814 1),(R Z4840 u76 76),(R Z7789 u116 116),(R u1 Z814 1)⟩,⟨Z1755,(R (R Z5293 u48 48) u112 112),Z1755,Z1755⟩,⟨Z2657,Z6052,Z2657,Z2657⟩,⟨Z3735,(R Z6957 u116 116),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3752,Z6976,(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R (R Z4851 u76 76) u109 109),(R (R Z7801 u99 99) u116 116),(R u65 Z840 65)⟩,⟨Z1761,Z5301,Z1761,Z1761⟩,⟨(R (R Z2664 u99 99) u116 116),Z6080,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩⟩,⟨⟨(R Z189 u76 76),(R (R (R Z4024 u48 48) u76 76) u112 112),Z7298,(R Z189 u76 76)⟩,⟨Z1050,(R Z4967 u93 93),Z1050,Z1050⟩,⟨Z1951,(R (R (R Z5514 u48 48) u93 93) u112 112),Z1951,Z1951⟩,⟨(R u121 Z2956 121),(R Z6444 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4372 u93 93),Z7506,(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),(R Z5091 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2164,(R (R Z5633 u48 48) u112 112),Z2164,Z2164⟩,⟨Z3321,Z6748,Z3321,Z3321⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4737 u76 76) u93 93),(R Z7653 u99 99),(R Z646 u93 93)⟩,⟨(R u63 Z1571 63),Z5209,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2348,(R Z5775 u117 117),Z2348,Z2348⟩,⟨Z3534,(R Z6831 u88 88),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3801,(R Z7018 u99 99),(R u65 Z24 65)⟩,⟨(R u90 Z895 90),(R (R (R Z4879 u76 76) u109 109) u117 117),(R (R Z7832 u99 99) u116 116),(R u90 Z895 90)⟩,⟨Z1822,Z5432,Z1822,Z1822⟩,⟨Z2735,(R Z6228 u116 116),Z2735,Z2735⟩⟩,⟨⟨Z262,(R Z4124 u84 84),(R Z7375 u116 116),Z262⟩,⟨Z1098,Z4986,Z1098,Z1098⟩,⟨(R u7 Z1984 7),(R (R Z5538 u93 93) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3022 57),(R Z6516 u88 88),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4440 u109 109),(R Z7547 u99 99),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1373,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1373,Z1373⟩,⟨Z2206,(R (R Z5673 u48 48) u112 112),Z2206,Z2206⟩,⟨Z3359,(R Z6768 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u74 Z691 74),(R (R (R Z4760 u76 76) u84 84) u109 109),(R Z7700 u88 88),(R u74 Z691 74)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5230 u93 93),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2423 u48 48),(R (R Z5824 u109 109) u117 117),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3608,Z6852,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3862,Z7211,(R u1 Z42 1)⟩,⟨Z943,(R Z4912 u84 84),Z943,Z943⟩,⟨Z1838,(R Z5456 u109 109),Z1838,Z1838⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6296,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z293,(R (R Z4176 u84 84) u117 117),(R Z7444 u28 28),Z293⟩,⟨(R u7 Z1141 7),Z5016,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,(R (R (R Z5566 u48 48) u93 93) u112 112),Z2030,Z2030⟩,⟨(R (R Z3094 u28 28) u64 64),Z6592,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z496,Z4584,(R Z7589 u28 28),Z496⟩,⟨Z1393,(R Z5133 u84 84),Z1393,Z1393⟩,⟨Z2244,(R (R Z5710 u48 48) u112 112),Z2244,Z2244⟩,⟨Z3427,Z6793,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4799 u76 76) u93 93),(R Z7742 u28 28),(R u71 Z736 71)⟩,⟨(R u65 Z1694 65),(R (R Z5251 u48 48) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),Z5906,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3645,Z6870,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3884,(R (R Z7255 u28 28) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z983,Z4931,Z983,Z983⟩,⟨Z1888,(R (R (R Z5481 u48 48) u109 109) u112 112),Z1888,Z1888⟩,⟨(R u120 (R (R Z2926 u88 88) u116 116) 120),Z6368,(R u120 (R (R Z2926 u88 88) u116 116) 120),(R u120 (R (R Z2926 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u71 Z324 71),Z4319,(R (R Z7472 u99 99) u116 116),(R u71 Z324 71)⟩,⟨Z1199,(R Z5058 u84 84),Z1199,Z1199⟩,⟨(R u57 Z2095 57),Z5602,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3201 126),Z6680,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z545,(R (R Z4654 u48 48) u112 112),(R Z7613 u99 99),Z545⟩,⟨(R Z1473 u61 61),(R Z5163 u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z5739 u117 117),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3489,(R Z6811 u99 99),Z3489,Z3489⟩⟩,⟨⟨(R Z782 u48 48),(R Z4826 u76 76),(R (R Z7764 u28 28) u116 116),(R Z782 u48 48)⟩,⟨Z1740,(R Z5273 u117 117),Z1740,Z1740⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z6004 u99 99),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3707,Z6913,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R Z6988 u88 88),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R (R (R Z4861 u48 48) u76 76) u112 112),Z7812,(R u65 Z849 65)⟩,⟨Z1768,(R Z5418 u93 93),Z1768,Z1768⟩,⟨Z2670,Z6100,Z2670,Z2670⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4052 u84 84),Z7320,(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z4971 u93 93) u109 109),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1961,(R Z5519 u93 93),Z1961,Z1961⟩,⟨(R u121 Z2960 121),Z6460,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4392 u93 93) u109 109),(R Z7513 u88 88),(R u7 Z344 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5096 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2173,(R Z5639 u117 117),Z2173,Z2173⟩,⟨Z3326,(R Z6753 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z652,(R Z4741 u76 76),(R Z7665 u116 116),Z652⟩,⟨(R Z1600 u93 93),(R (R Z5215 u48 48) u112 112),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u62 Z2365 62),(R Z5794 u109 109),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3550,(R Z6839 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,Z7175,(R u65 Z28 65)⟩,⟨(R u90 Z908 90),(R (R (R (R Z4885 u48 48) u76 76) u112 112) u117 117),(R Z7849 u116 116),(R u90 Z908 90)⟩,⟨Z1826,(R (R Z5436 u48 48) u112 112),Z1826,Z1826⟩,⟨(R Z2743 u61 61),Z6244,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z267,(R (R Z4136 u84 84) u93 93),Z7398,Z267⟩,⟨Z1108,(R (R Z4995 u48 48) u112 112),Z1108,Z1108⟩,⟨(R u7 Z1992 7),(R (R (R Z5544 u48 48) u93 93) u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3033 57),(R Z6532 u88 88),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4464,(R Z7564 u116 116),(R u65 Z427 65)⟩,⟨Z1377,(R Z5117 u84 84),Z1377,Z1377⟩,⟨Z2219,(R (R Z5683 u109 109) u117 117),Z2219,Z2219⟩,⟨Z3376,Z6773,Z3376,Z3376⟩⟩,⟨⟨Z705,(R (R Z4770 u76 76) u93 93),(R (R Z7713 u88 88) u99 99),Z705⟩,⟨Z1651,Z5236,Z1651,Z1651⟩,⟨(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R (R Z5839 u48 48) u112 112) u117 117),(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R (R Z2451 u109 109) u112 112) u127 127)⟩,⟨Z3614,(R Z6856 u99 99),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R Z7220 u99 99),(R u65 Z64 65)⟩,⟨(R Z964 u84 84),(R Z4916 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1862,Z5464,Z1862,Z1862⟩,⟨Z2825,(R Z6312 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z297,(R Z4200 u93 93),(R Z7449 u28 28),Z297⟩,⟨(R u7 Z1149 7),Z5027,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z5572 u93 93),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R (R Z3118 u116 116) u122 122),Z6612,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z509,(R (R Z4595 u48 48) u112 112),(R Z7593 u28 28),Z509⟩,⟨(R u90 Z1433 90),(R (R (R Z5141 u48 48) u84 84) u112 112),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2251,Z5715,Z2251,Z2251⟩,⟨Z3437,Z6797,Z3437,Z3437⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4806 u48 48) u76 76) u112 112),(R (R Z7746 u28 28) u116 116),(R u71 Z745 71)⟩,⟨(R Z1706 u99 99),Z5256,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2576,Z5942,Z2576,Z2576⟩,⟨Z3661,Z6875,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3947 u48 48) u112 112),Z7262,Z141⟩,⟨(R Z994 u28 28),(R Z4952 u93 93),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R Z1919 u109 109),(R (R Z5488 u48 48) u112 112),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u120 (R (R Z2930 u88 88) u116 116) 120),Z6392,(R u120 (R (R Z2930 u88 88) u116 116) 120),(R u120 (R (R Z2930 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4340 u109 109),Z7485,(R u71 Z328 71)⟩,⟨(R Z1207 u56 56),(R Z5062 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 Z2119 121),(R (R Z5610 u48 48) u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 Z3229 63),(R Z6704 u116 116),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z564,(R (R (R Z4658 u48 48) u112 112) u117 117),Z7622,Z564⟩,⟨(R u62 Z1515 62),(R (R Z5170 u84 84) u109 109),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2294 u76 76) u112 112),(R (R Z5754 u48 48) u112 112),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3501,(R Z6816 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4830 u76 76) u109 109),Z7771,(R Z805 u76 76)⟩,⟨Z1746,Z5283,Z1746,Z1746⟩,⟨Z2623,Z6020,Z2623,Z2623⟩,⟨Z3713,(R Z6922 u28 28),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3780,(R (R Z6994 u28 28) u99 99),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R Z4866 u76 76),(R (R Z7821 u99 99) u116 116),(R u65 Z856 65)⟩,⟨Z1788,(R Z5422 u93 93),Z1788,Z1788⟩,⟨Z2680,Z6184,Z2680,Z2680⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4092 u109 109),Z7326,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,(R (R Z4975 u93 93) u117 117),Z1079,Z1079⟩,⟨Z1971,(R (R (R Z5525 u48 48) u93 93) u112 112),Z1971,Z1971⟩,⟨(R (R u121 Z2964 121) u122 122),Z6484,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4400 u93 93),(R Z7522 u28 28),(R u71 Z365 71)⟩,⟨Z1359,(R (R Z5102 u84 84) u93 93),Z1359,Z1359⟩,⟨(R Z2183 u122 122),Z5657,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3337,(R Z6757 u99 99),Z3337,Z3337⟩⟩,⟨⟨(R Z675 u10 10),(R Z4749 u76 76),(R Z7683 u116 116),(R Z675 u10 10)⟩,⟨(R Z1604 u127 127),(R Z5222 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2391 126),(R (R Z5800 u48 48) u112 112),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3577,(R Z6843 u28 28),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3837,(R Z7192 u28 28),(R u65 Z32 65)⟩,⟨Z917,(R Z4892 u76 76),Z917,Z917⟩,⟨Z1830,Z5441,Z1830,Z1830⟩,⟨(R u62 Z2777 62),Z6260,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z271,(R Z4154 u84 84),Z7408,Z271⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z5005 u48 48) u112 112),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u7 Z1997 7),(R (R (R Z5552 u48 48) u93 93) u112 112),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3048 121),(R Z6552 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u74 Z473 74),Z4506,Z7572,(R u74 Z473 74)⟩,⟨Z1384,(R Z5122 u84 84),Z1384,Z1384⟩,⟨Z2234,(R (R (R Z5689 u48 48) u112 112) u117 117),Z2234,Z2234⟩,⟨Z3384,(R Z6782 u88 88),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z714 7),(R Z4774 u76 76),(R (R Z7732 u88 88) u116 116),(R u7 Z714 7)⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z5240 u48 48) u112 112),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u57 Z2509 57),(R (R (R Z5848 u48 48) u112 112) u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3618,Z6860,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R Z7227 u88 88),(R u65 Z68 65)⟩,⟨Z969,(R Z4923 u93 93),Z969,Z969⟩,⟨(R (R Z1868 u99 99) u116 116),Z5468,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u63 Z2840 63),Z6332,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4225 u48 48) u112 112),Z7457,(R u7 Z314 7)⟩,⟨(R u71 Z1172 71),(R (R Z5032 u109 109) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 Z2068 120),Z5587,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z6636 u99 99),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z518,(R (R (R Z4622 u48 48) u109 109) u112 112),Z7597,Z518⟩,⟨Z1458,(R (R Z5149 u84 84) u109 109),Z1458,Z1458⟩,⟨Z2258,(R Z5726 u109 109),Z2258,Z2258⟩,⟨Z3446,Z6803,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4814 u76 76) u93 93),(R (R (R Z7752 u28 28) u99 99) u116 116),(R u71 Z751 71)⟩,⟨Z1724,Z5262,Z1724,Z1724⟩,⟨Z2585,Z5972,Z2585,Z2585⟩,⟨Z3668,(R Z6881 u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z161,(R Z3990 u76 76),(R Z7273 u99 99),Z161⟩,⟨Z1032,Z4956,Z1032,Z1032⟩,⟨(R (R Z1923 u109 109) u117 117),Z5494,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z2940 57),(R Z6408 u88 88),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4344 u48 48) u112 112),(R Z7490 u88 88),(R u71 Z332 71)⟩,⟨(R u57 Z1250 57),(R (R (R Z5066 u48 48) u84 84) u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2136,Z5615,Z2136,Z2136⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6717,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z609,(R (R Z4667 u48 48) u112 112),(R Z7634 u88 88),Z609⟩,⟨Z1554,(R (R (R Z5176 u48 48) u84 84) u112 112),Z1554,Z1554⟩,⟨Z2304,(R Z5763 u109 109),Z2304,Z2304⟩,⟨Z3512,Z6820,Z3512,Z3512⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R (R Z4834 u76 76) u117 117),(R Z7778 u99 99),(R (R Z809 u76 76) u112 112)⟩,⟨Z1752,(R (R Z5288 u109 109) u117 117),Z1752,Z1752⟩,⟨Z2637,Z6041,Z2637,Z2637⟩,⟨Z3722,Z6947,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3786,Z7001,(R u65 Z20 65)⟩,⟨Z876,(R Z4874 u76 76),(R Z7827 u99 99),Z876⟩,⟨Z1818,(R Z5426 u93 93),Z1818,Z1818⟩,⟨Z2722,Z6200,Z2722,Z2722⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4100,(R Z7341 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1086,Z4981,Z1086,Z1086⟩,⟨Z1975,(R (R Z5534 u93 93) u109 109),Z1975,Z1975⟩,⟨Z3018,(R Z6500 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4408 u93 93) u117 117),Z7534,(R u1 Z398 1)⟩,⟨(R Z1365 u28 28),(R (R (R Z5107 u84 84) u93 93) u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2196,Z5666,Z2196,Z2196⟩,⟨Z3352,Z6761,Z3352,Z3352⟩⟩,⟨⟨(R u74 Z679 74),(R (R Z4755 u76 76) u84 84),(R (R Z7693 u28 28) u88 88),(R u74 Z679 74)⟩,⟨Z1614,(R Z5226 u93 93),Z1614,Z1614⟩,⟨Z2401,(R (R (R Z5818 u48 48) u109 109) u112 112),Z2401,Z2401⟩,⟨Z3593,Z6848,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,Z7202,(R u1 Z36 1)⟩,⟨Z938,(R Z4908 u84 84),Z938,Z938⟩,⟨Z1834,Z5448,Z1834,Z1834⟩,⟨(R u62 Z2790 62),Z6276,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z289,(R (R (R Z4163 u48 48) u84 84) u112 112),Z7420,Z289⟩,⟨(R u7 Z1132 7),Z5010,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),(R (R Z5560 u93 93) u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3069 u127 127),(R Z6576 u99 99),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R Z4540 u117 117),(R Z7579 u88 88),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1389,(R Z5129 u84 84),Z1389,Z1389⟩,⟨(R Z2239 u99 99),Z5696,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3390,(R Z6786 u99 99),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z722 7),(R Z4778 u76 76),(R Z7737 u28 28),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),Z5245,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),Z5874,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3633,(R Z6865 u99 99),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z88,Z3880,(R Z7248 u28 28),Z88⟩,⟨Z976,Z4927,Z976,Z976⟩,⟨Z1874,Z5475,Z1874,Z1874⟩,⟨(R (R Z2877 u117 117) u127 127),Z6352,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),Z4232,(R Z7466 u116 116),(R u71 Z319 71)⟩,⟨Z1184,(R (R (R Z5038 u48 48) u112 112) u117 117),Z1184,Z1184⟩,⟨(R Z2078 u112 112),(R Z5594 u117 117),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z6656,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4636 u109 109) u117 117),Z7602,(R Z540 u76 76)⟩,⟨(R Z1469 u61 61),(R (R Z5153 u84 84) u117 117),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2271,(R (R Z5733 u48 48) u112 112),Z2271,Z2271⟩,⟨Z3469,(R Z6807 u88 88),Z3469,Z3469⟩⟩,⟨⟨Z764,(R (R (R (R Z4819 u48 48) u76 76) u93 93) u112 112),(R Z7759 u28 28),Z764⟩,⟨Z1734,Z5268,Z1734,Z1734⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z5988 u88 88),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3691,Z6905,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z165,(R Z4002 u76 76),Z7287,Z165⟩,⟨Z1044,Z4960,Z1044,Z1044⟩,⟨Z1928,(R Z5510 u93 93),Z1928,Z1928⟩,⟨(R u57 Z2947 57),Z6428,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4352,Z7498,(R u7 Z336 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5071 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2159 u10 10),(R Z5626 u109 109),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6722,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z620,(R Z4696 u117 117),(R Z7646 u28 28),Z620⟩,⟨(R u63 Z1560 63),(R (R Z5183 u84 84) u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2313,(R (R Z5769 u48 48) u112 112),Z2313,Z2313⟩,⟨Z3522,Z6826,Z3522,Z3522⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4842 u48 48) u76 76) u112 112),Z7791,(R u1 Z817 1)⟩,⟨Z1757,(R (R (R Z5294 u48 48) u112 112) u117 117),Z1757,Z1757⟩,⟨(R (R Z2660 u99 99) u116 116),Z6056,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3737,(R Z6961 u28 28),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3753,Z6978,(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R (R (R Z4852 u48 48) u76 76) u112 112),(R Z7806 u116 116),(R u65 Z843 65)⟩,⟨Z1762,(R Z5303 u117 117),Z1762,Z1762⟩,⟨(R Z2665 u99 99),Z6084,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4028 u76 76),(R Z7305 u116 116),(R Z190 u84 84)⟩,⟨(R Z1072 u117 117),(R Z4968 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1954,(R Z5515 u93 93),Z1954,Z1954⟩,⟨(R u121 Z2957 121),Z6448,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4380 u93 93),Z7508,(R u7 Z341 7)⟩,⟨(R u90 (R u74 Z1317 74) 90),(R Z5092 u84 84),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R u74 Z2166 74),(R (R (R Z5634 u48 48) u112 112) u117 117),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3322,Z6750,Z3322,Z3322⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4738 u76 76),Z7654,(R (R Z649 u93 93) u109 109)⟩,⟨Z1574,Z5210,Z1574,Z1574⟩,⟨(R u62 Z2354 62),Z5777,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3545,(R Z6835 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3803,(R (R Z7020 u99 99) u116 116),(R u65 Z25 65)⟩,⟨Z897,(R (R Z4881 u76 76) u109 109),Z7837,Z897⟩,⟨Z1823,Z5433,Z1823,Z1823⟩,⟨Z2738,Z6232,Z2738,Z2738⟩⟩,⟨⟨Z263,(R Z4130 u84 84),(R (R Z7381 u99 99) u116 116),Z263⟩,⟨Z1100,(R Z4987 u117 117),Z1100,Z1100⟩,⟨(R u7 Z1986 7),(R Z5540 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6520 u88 88),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z4442 u48 48) u112 112),(R Z7548 u99 99),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1374,(R (R Z5113 u84 84) u93 93),Z1374,Z1374⟩,⟨Z2207,Z5674,Z2207,Z2207⟩,⟨Z3372,(R Z6769 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z693,(R (R (R (R Z4761 u48 48) u76 76) u84 84) u112 112),(R Z7701 u88 88),Z693⟩,⟨Z1638,(R (R Z5231 u93 93) u117 117),Z1638,Z1638⟩,⟨(R (R (R Z2448 u109 109) u112 112) u127 127),(R Z5826 u109 109),(R (R (R Z2448 u109 109) u112 112) u127 127),(R (R (R Z2448 u109 109) u112 112) u127 127)⟩,⟨Z3610,Z6853,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,Z7215,(R u1 Z45 1)⟩,⟨Z954,(R (R Z4913 u84 84) u109 109),Z954,Z954⟩,⟨Z1855,(R (R Z5457 u48 48) u112 112),Z1855,Z1855⟩,⟨(R u126 Z2815 126),Z6300,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z294,(R Z4184 u84 84),(R Z7445 u28 28),Z294⟩,⟨(R u7 Z1143 7),(R Z5017 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2052 u48 48),(R (R (R Z5567 u48 48) u93 93) u112 112),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6596 u116 116),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z499,(R Z4590 u109 109),(R (R Z7590 u28 28) u99 99),Z499⟩,⟨(R u90 Z1421 90),(R (R Z5134 u84 84) u117 117),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2245,Z5711,Z2245,Z2245⟩,⟨Z3428,Z6794,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z739 71),(R Z4800 u76 76),(R Z7743 u28 28),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),Z5252,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2556 u117 117),(R Z5910 u88 88),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3647,Z6871,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3885,Z7257,(R u71 (R u65 Z115 65) 71)⟩,⟨Z986,Z4932,Z986,Z986⟩,⟨Z1893,(R Z5482 u109 109),Z1893,Z1893⟩,⟨(R u120 (R (R Z2927 u88 88) u116 116) 120),(R Z6376 u99 99),(R u120 (R (R Z2927 u88 88) u116 116) 120),(R u120 (R (R Z2927 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u71 Z325 71),Z4320,(R Z7481 u116 116),(R u71 Z325 71)⟩,⟨Z1203,(R (R Z5059 u84 84) u93 93),Z1203,Z1203⟩,⟨Z2105,Z5603,Z2105,Z2105⟩,⟨(R u126 Z3202 126),(R Z6684 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z551,(R (R Z4655 u48 48) u112 112),(R Z7614 u99 99),Z551⟩,⟨(R u62 Z1504 62),(R (R (R (R Z5165 u48 48) u84 84) u109 109) u112 112),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R Z2291 u76 76) u112 112),Z5741,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3491,Z6812,Z3491,Z3491⟩⟩,⟨⟨(R Z783 u48 48),(R Z4827 u76 76),(R (R Z7766 u28 28) u116 116),(R Z783 u48 48)⟩,⟨Z1741,Z5275,Z1741,Z1741⟩,⟨Z2613,Z6008,Z2613,Z2613⟩,⟨Z3708,Z6918,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3775,(R (R Z6990 u88 88) u116 116),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R Z4862 u76 76),(R Z7813 u116 116),(R u65 Z851 65)⟩,⟨Z1770,(R Z5419 u93 93),Z1770,Z1770⟩,⟨Z2674,Z6172,Z2674,Z2674⟩⟩,⟨⟨Z194,Z4064,(R Z7322 u28 28),Z194⟩,⟨Z1076,(R (R (R Z4972 u48 48) u93 93) u112 112),Z1076,Z1076⟩,⟨Z1962,(R Z5522 u93 93),Z1962,Z1962⟩,⟨(R u121 Z2961 121),(R Z6468 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4394 u48 48) u93 93) u112 112),(R Z7518 u88 88),(R u71 Z361 71)⟩,⟨Z1341,(R Z5097 u84 84),Z1341,Z1341⟩,⟨(R u74 Z2175 74),(R Z5643 u117 117),(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨Z3327,(R Z6754 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z654,(R Z4742 u76 76),(R (R Z7671 u99 99) u116 116),Z654⟩,⟨(R (R Z1601 u93 93) u127 127),Z5216,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u62 Z2367 62),(R (R Z5796 u48 48) u112 112),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3572,(R Z6840 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R Z7178 u28 28),(R u65 Z29 65)⟩,⟨Z909,(R (R (R Z4887 u48 48) u76 76) u112 112),(R Z7851 u116 116),Z909⟩,⟨Z1827,Z5437,Z1827,Z1827⟩,⟨(R Z2744 u61 61),Z6248,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z268,(R Z4140 u84 84),Z7399,Z268⟩,⟨Z1121,(R Z4998 u117 117),Z1121,Z1121⟩,⟨(R u7 Z1993 7),(R Z5546 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3034 57),(R Z6536 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4484 u109 109),(R Z7566 u116 116),(R u65 Z428 65)⟩,⟨Z1378,(R (R Z5119 u84 84) u109 109),Z1378,Z1378⟩,⟨Z2222,(R Z5685 u109 109),Z2222,Z2222⟩,⟨Z3378,Z6776,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z707 7),(R Z4771 u76 76),(R (R Z7714 u88 88) u99 99),(R u7 Z707 7)⟩,⟨(R (R Z1653 u88 88) u94 94),Z5237,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R (R Z2452 u112 112) u127 127),(R (R Z5841 u48 48) u112 112),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3615,Z6857,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,Z7223,(R u65 Z65 65)⟩,⟨(R Z966 u84 84),(R (R Z4917 u84 84) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1865 u99 99) u116 116),(R Z5465 u109 109),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R u63 Z2836 63),Z6316,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z298,Z4206,(R Z7450 u28 28),Z298⟩,⟨(R u71 Z1167 71),(R (R (R Z5029 u48 48) u109 109) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2057,(R (R Z5573 u93 93) u117 117),Z2057,Z2057⟩,⟨(R (R Z3119 u116 116) u122 122),Z6620,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z512,(R (R Z4596 u48 48) u112 112),(R Z7594 u28 28),Z512⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5142 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2252,(R (R Z5718 u48 48) u112 112),Z2252,Z2252⟩,⟨Z3439,(R Z6799 u99 99),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z746 71),(R Z4807 u76 76),(R (R Z7749 u28 28) u99 99),(R u71 Z746 71)⟩,⟨Z1712,Z5258,Z1712,Z1712⟩,⟨Z2581,Z5956,Z2581,Z2581⟩,⟨Z3663,(R Z6876 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z158,Z3966,(R Z7263 u116 116),Z158⟩,⟨(R Z995 u28 28),Z4953,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R Z1920 u117 117),(R (R Z5489 u48 48) u112 112),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2936 57),(R Z6396 u116 116),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4341 u48 48) u112 112),(R Z7486 u116 116),(R u71 Z329 71)⟩,⟨(R Z1208 u56 56),(R Z5063 u84 84),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u121 Z2123 121),Z5611,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u63 Z3230 63),Z6708,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R (R (R Z4659 u48 48) u112 112) u117 117),Z7627,(R (R Z572 u10 10) u28 28)⟩,⟨(R u62 Z1516 62),(R (R (R Z5172 u48 48) u84 84) u112 112),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2297,Z5759,Z2297,Z2297⟩,⟨Z3503,Z6817,Z3503,Z3503⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R (R Z4831 u48 48) u76 76) u112 112),Z7772,(R (R Z806 u76 76) u112 112)⟩,⟨Z1749,(R (R (R Z5285 u48 48) u109 109) u112 112),Z1749,Z1749⟩,⟨Z2632,(R Z6024 u116 116),Z2632,Z2632⟩,⟨Z3715,(R Z6936 u28 28),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3782,(R Z6996 u28 28),(R u1 Z17 1)⟩,⟨Z859,(R (R (R Z4869 u48 48) u76 76) u112 112),(R Z7822 u99 99),Z859⟩,⟨Z1789,(R (R Z5423 u93 93) u109 109),Z1789,Z1789⟩,⟨Z2681,Z6188,Z2681,Z2681⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4094 u48 48) u112 112),Z7329,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1080,(R Z4977 u93 93),Z1080,Z1080⟩,⟨Z1972,(R Z5527 u93 93),Z1972,Z1972⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6488 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4404 u93 93),(R (R Z7529 u28 28) u116 116),(R u71 Z367 71)⟩,⟨(R Z1362 u28 28),(R (R Z5103 u84 84) u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2189,Z5658,Z2189,Z2189⟩,⟨Z3339,Z6758,Z3339,Z3339⟩⟩,⟨⟨Z676,(R (R Z4751 u76 76) u84 84),(R (R Z7688 u28 28) u88 88),Z676⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5223 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u126 Z2393 126),(R Z5803 u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3579,(R Z6844 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3840,Z7193,(R u65 Z33 65)⟩,⟨Z919,(R Z4904 u84 84),Z919,Z919⟩,⟨Z1831,Z5444,Z1831,Z1831⟩,⟨(R u62 Z2780 62),Z6264,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z285,(R Z4156 u84 84),(R Z7409 u116 116),Z285⟩,⟨(R Z1127 u94 94),Z5006,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2007 71),(R Z5553 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3058 121),(R Z6560 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R (R Z4526 u48 48) u112 112),Z7575,(R u90 (R u74 Z476 74) 90)⟩,⟨Z1386,(R (R Z5123 u84 84) u117 117),Z1386,Z1386⟩,⟨(R Z2236 u99 99),(R (R Z5691 u48 48) u112 112),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3385,(R Z6783 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z716 7),(R Z4775 u76 76),(R Z7733 u28 28),(R u7 Z716 7)⟩,⟨(R (R Z1658 u88 88) u94 94),Z5241,(R (R Z1658 u88 88) u94 94),(R (R Z1658 u88 88) u94 94)⟩,⟨(R u57 Z2512 57),(R Z5853 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3619,(R Z6861 u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3877,Z7232,(R u74 (R u65 Z69 65) 74)⟩,⟨Z971,Z4924,Z971,Z971⟩,⟨(R (R Z1869 u99 99) u116 116),Z5471,(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R u63 Z2843 63),Z6340,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4226 u48 48) u112 112),(R Z7461 u99 99),(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),(R Z5034 u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2069,Z5588,Z2069,Z2069⟩,⟨(R u62 Z3191 62),(R Z6644 u99 99),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z519,(R (R (R Z4623 u48 48) u109 109) u112 112),(R Z7598 u99 99),Z519⟩,⟨Z1459,(R (R (R Z5150 u48 48) u84 84) u112 112),Z1459,Z1459⟩,⟨Z2262,(R Z5727 u109 109),Z2262,Z2262⟩,⟨Z3451,(R Z6804 u116 116),Z3451,Z3451⟩⟩,⟨⟨Z754,(R (R Z4816 u76 76) u93 93),(R (R Z7753 u28 28) u99 99),Z754⟩,⟨Z1726,Z5263,Z1726,Z1726⟩,⟨Z2586,Z5976,Z2586,Z2586⟩,⟨Z3670,(R Z6883 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z162,(R (R Z3996 u76 76) u93 93),(R Z7274 u99 99),Z162⟩,⟨Z1034,Z4957,Z1034,Z1034⟩,⟨Z1924,(R Z5495 u117 117),Z1924,Z1924⟩,⟨(R u57 Z2941 57),(R Z6412 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4347,(R Z7491 u28 28),(R u71 Z333 71)⟩,⟨(R u57 Z1251 57),(R Z5067 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2141,(R (R Z5618 u48 48) u112 112),Z2141,Z2141⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6719,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z612,(R (R Z4668 u48 48) u112 112),(R Z7639 u88 88),Z612⟩,⟨Z1555,(R Z5178 u84 84),Z1555,Z1555⟩,⟨Z2306,(R (R Z5764 u109 109) u117 117),Z2306,Z2306⟩,⟨Z3515,(R Z6822 u99 99),Z3515,Z3515⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4836 u76 76),(R Z7779 u99 99),(R (R Z810 u76 76) u112 112)⟩,⟨Z1753,(R Z5290 u109 109),Z1753,Z1753⟩,⟨Z2638,Z6044,Z2638,Z2638⟩,⟨Z3725,Z6950,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3787,(R Z7007 u116 116),(R u65 Z21 65)⟩,⟨Z877,(R (R (R (R Z4876 u48 48) u76 76) u109 109) u112 112),(R (R Z7828 u99 99) u116 116),Z877⟩,⟨Z1819,(R (R Z5427 u93 93) u117 117),Z1819,Z1819⟩,⟨Z2723,(R Z6208 u99 99),Z2723,Z2723⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4108 u117 117),(R Z7354 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R Z4983 u109 109),Z1088,Z1088⟩,⟨Z1976,(R (R (R Z5535 u48 48) u93 93) u112 112),Z1976,Z1976⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6504 u88 88),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4416 u93 93),Z7535,(R u1 Z404 1)⟩,⟨(R Z1366 u28 28),(R (R (R (R Z5108 u48 48) u84 84) u93 93) u112 112),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2198,Z5667,Z2198,Z2198⟩,⟨Z3353,(R Z6762 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z680,(R (R Z4756 u76 76) u84 84),(R (R (R Z7695 u28 28) u88 88) u116 116),Z680⟩,⟨Z1620,(R (R Z5227 u93 93) u109 109),Z1620,Z1620⟩,⟨(R u63 Z2413 63),(R (R (R (R Z5819 u48 48) u109 109) u112 112) u117 117),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3594,(R Z6849 u99 99),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3859,Z7203,(R u1 Z38 1)⟩,⟨Z940,(R Z4909 u84 84),Z940,Z940⟩,⟨Z1835,(R Z5450 u117 117),Z1835,Z1835⟩,⟨(R u62 Z2792 62),Z6284,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z290,(R (R (R Z4164 u48 48) u84 84) u112 112),(R Z7421 u116 116),Z290⟩,⟨(R u7 Z1135 7),(R Z5013 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),(R (R Z5561 u93 93) u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3071,Z6580,Z3071,Z3071⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4548,(R Z7584 u88 88),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1390,(R (R Z5130 u84 84) u109 109),Z1390,Z1390⟩,⟨(R Z2240 u99 99),Z5700,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3422,Z6788,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z723 7),(R Z4779 u76 76),(R Z7738 u28 28),(R u7 Z723 7)⟩,⟨(R u1 Z1668 1),Z5247,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2541 121),Z5878,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3635,(R Z6866 u99 99),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3881,(R (R Z7250 u28 28) u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨Z977,Z4928,Z977,Z977⟩,⟨Z1877,Z5476,Z1877,Z1877⟩,⟨(R u120 Z2907 120),Z6356,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4240 u117 117),(R Z7469 u99 99),(R u71 Z320 71)⟩,⟨Z1187,(R (R Z5040 u48 48) u112 112),Z1187,Z1187⟩,⟨Z2083,Z5596,Z2083,Z2083⟩,⟨(R u126 Z3195 126),Z6664,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4644 u109 109),(R Z7603 u116 116),(R Z541 u76 76)⟩,⟨(R Z1470 u61 61),(R (R Z5157 u84 84) u109 109),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2276,(R (R (R Z5734 u48 48) u112 112) u117 117),Z2276,Z2276⟩,⟨Z3471,(R Z6808 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z770,(R (R Z4820 u76 76) u93 93),(R Z7760 u28 28),Z770⟩,⟨Z1735,(R Z5269 u109 109),Z1735,Z1735⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z5992 u28 28),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3692,(R Z6906 u88 88),Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z166,(R Z4014 u76 76),(R Z7288 u116 116),Z166⟩,⟨Z1046,Z4961,Z1046,Z1046⟩,⟨Z1931,(R Z5511 u93 93),Z1931,Z1931⟩,⟨(R (R u57 Z2948 57) u61 61),Z6432,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4356 u117 117),(R Z7499 u116 116),(R u7 Z337 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5088 u84 84) u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2160 u10 10),(R Z5627 u109 109),(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨Z3317,Z6725,Z3317,Z3317⟩⟩,⟨⟨Z621,Z4704,(R Z7648 u28 28),Z621⟩,⟨Z1564,(R Z5185 u84 84),Z1564,Z1564⟩,⟨(R Z2316 u61 61),(R (R (R Z5770 u48 48) u112 112) u117 117),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3524,(R Z6827 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4845 u76 76) u117 117),(R Z7792 u116 116),(R u1 Z823 1)⟩,⟨Z1758,(R (R Z5296 u48 48) u112 112),Z1758,Z1758⟩,⟨(R Z2661 u116 116),(R Z6060 u88 88),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3738,(R Z6969 u116 116),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3754,(R Z6980 u116 116),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),(R Z4854 u76 76),Z7808,(R u65 Z845 65)⟩,⟨Z1763,Z5305,Z1763,Z1763⟩,⟨Z2668,Z6092,Z2668,Z2668⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4030 u76 76),Z7308,(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4969 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1956,(R Z5516 u93 93),Z1956,Z1956⟩,⟨(R u121 Z2958 121),(R Z6452 u88 88),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4384 u93 93),(R Z7510 u116 116),(R u7 Z342 7)⟩,⟨(R u90 (R u74 Z1322 74) 90),(R (R Z5094 u84 84) u109 109),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R u74 Z2169 74),(R (R Z5636 u48 48) u112 112),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3323,Z6751,Z3323,Z3323⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4739 u76 76),Z7655,(R (R Z650 u93 93) u109 109)⟩,⟨Z1584,Z5211,Z1584,Z1584⟩,⟨(R u62 Z2356 62),(R (R (R Z5789 u48 48) u109 109) u112 112),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3546,(R (R Z6837 u88 88) u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3805,(R Z7029 u116 116),(R u65 Z26 65)⟩,⟨(R u90 Z899 90),(R (R (R Z4883 u48 48) u76 76) u112 112),(R Z7838 u116 116),(R u90 Z899 90)⟩,⟨Z1824,Z5434,Z1824,Z1824⟩,⟨(R Z2740 u61 61),Z6236,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z265,(R Z4132 u84 84),(R Z7390 u116 116),Z265⟩,⟨Z1101,Z4989,Z1101,Z1101⟩,⟨(R u7 Z1987 7),(R Z5542 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6524 u88 88),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z4443 u48 48) u112 112),Z7561,(R u74 (R u65 Z422 65) 74)⟩,⟨Z1375,(R Z5115 u84 84),Z1375,Z1375⟩,⟨Z2212,(R Z5676 u117 117),Z2212,Z2212⟩,⟨Z3373,Z6770,Z3373,Z3373⟩⟩,⟨⟨(R u74 Z696 74),(R (R Z4762 u76 76) u84 84),(R (R Z7703 u88 88) u116 116),(R u74 Z696 74)⟩,⟨Z1639,(R Z5233 u93 93),Z1639,Z1639⟩,⟨(R (R Z2449 u109 109) u112 112),(R (R Z5828 u109 109) u117 117),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3611,(R Z6854 u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,(R Z7217 u28 28),(R u65 Z62 65)⟩,⟨Z958,(R (R (R Z4914 u48 48) u84 84) u112 112),Z958,Z958⟩,⟨Z1857,Z5458,Z1857,Z1857⟩,⟨(R u126 Z2816 126),Z6304,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z295,Z4195,(R (R Z7446 u28 28) u99 99),Z295⟩,⟨(R u7 Z1146 7),Z5019,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2053 u56 56),(R (R (R (R Z5568 u48 48) u93 93) u112 112) u117 117),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3107,Z6600,Z3107,Z3107⟩⟩,⟨⟨Z500,(R Z4592 u109 109),(R Z7591 u28 28),Z500⟩,⟨(R u90 Z1424 90),(R Z5136 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2246,Z5712,Z2246,Z2246⟩,⟨Z3430,(R Z6795 u88 88),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z740 71),(R Z4801 u76 76),(R Z7744 u28 28),(R u71 Z740 71)⟩,⟨(R u65 Z1703 65),Z5253,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,Z5918,Z2560,Z2560⟩,⟨Z3649,(R Z6872 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3886,(R Z7258 u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨Z989,(R Z4933 u117 117),Z989,Z989⟩,⟨Z1894,(R Z5483 u109 109),Z1894,Z1894⟩,⟨(R u120 (R Z2928 u88 88) 120),Z6380,(R u120 (R Z2928 u88 88) 120),(R u120 (R Z2928 u88 88) 120)⟩⟩,⟨⟨(R u71 Z326 71),Z4327,Z7483,(R u71 Z326 71)⟩,⟨(R Z1205 u56 56),(R Z5060 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2112 121),(R Z5604 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3207 126),Z6688,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z553,(R (R Z4656 u48 48) u112 112),(R Z7615 u99 99),Z553⟩,⟨(R u62 Z1509 62),(R (R Z5166 u84 84) u109 109),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2292 u76 76),(R Z5743 u117 117),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3498,Z6814,Z3498,Z3498⟩⟩,⟨⟨Z787,(R Z4828 u76 76),(R (R Z7768 u28 28) u116 116),Z787⟩,⟨Z1743,(R Z5277 u109 109),Z1743,Z1743⟩,⟨Z2619,Z6012,Z2619,Z2619⟩,⟨Z3710,Z6919,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3776,(R Z6992 u28 28),(R u1 Z14 1)⟩,⟨(R u65 Z853 65),(R Z4863 u76 76),(R Z7817 u116 116),(R u65 Z853 65)⟩,⟨Z1773,(R Z5420 u93 93),Z1773,Z1773⟩,⟨Z2675,Z6176,Z2675,Z2675⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4068 u93 93),Z7323,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R Z4973 u93 93),Z1077,Z1077⟩,⟨Z1963,(R Z5523 u93 93),Z1963,Z1963⟩,⟨(R u121 Z2962 121),Z6472,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4396 u48 48) u93 93) u112 112),(R (R Z7520 u88 88) u116 116),(R u71 Z362 71)⟩,⟨Z1352,(R (R Z5098 u84 84) u117 117),Z1352,Z1352⟩,⟨(R u74 Z2177 74),(R Z5655 u109 109),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3328,Z6755,Z3328,Z3328⟩⟩,⟨⟨Z656,(R (R Z4743 u76 76) u109 109),(R Z7676 u116 116),Z656⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5218 u117 117),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u62 Z2368 62),(R (R Z5797 u48 48) u112 112),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3574,(R (R Z6841 u28 28) u99 99),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3833,Z7179,(R u65 Z30 65)⟩,⟨(R u90 Z910 90),(R Z4889 u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1828,Z5438,Z1828,Z1828⟩,⟨(R Z2745 u61 61),(R Z6252 u88 88),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z269,(R Z4142 u84 84),(R Z7401 u28 28),Z269⟩,⟨(R (R Z1123 u88 88) u94 94),Z5002,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u7 Z1995 7),(R (R Z5547 u93 93) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3046 121),(R (R Z6544 u28 28) u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4486 u48 48) u112 112),(R Z7568 u28 28),(R u65 Z430 65)⟩,⟨Z1379,(R (R (R Z5120 u48 48) u84 84) u112 112),Z1379,Z1379⟩,⟨Z2225,(R (R Z5687 u48 48) u112 112),Z2225,Z2225⟩,⟨Z3380,Z6779,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z710 7),(R Z4772 u76 76),(R (R (R Z7716 u88 88) u99 99) u116 116),(R u7 Z710 7)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5238,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R (R Z2453 u109 109) u127 127),(R (R (R Z5843 u48 48) u112 112) u117 117),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3616,Z6858,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3874,Z7224,(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z967 u84 84),(R Z4919 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1866 u99 99),(R (R Z5466 u48 48) u112 112),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2837,(R Z6324 u99 99),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z304 7),Z4208,(R (R Z7451 u28 28) u116 116),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),(R Z5030 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 Z2059 120),(R Z5575 u93 93),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R Z3120 u122 122),(R Z6624 u116 116),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z514,Z4602,(R (R Z7595 u28 28) u116 116),Z514⟩,⟨Z1449,(R Z5143 u84 84),Z1449,Z1449⟩,⟨Z2256,Z5723,Z2256,Z2256⟩,⟨Z3441,Z6800,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z748 71),(R Z4808 u76 76),(R (R Z7750 u28 28) u99 99),(R u71 Z748 71)⟩,⟨Z1720,(R Z5260 u109 109),Z1720,Z1720⟩,⟨Z2582,Z5964,Z2582,Z2582⟩,⟨Z3665,Z6878,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z159,(R (R Z3978 u76 76) u84 84),Z7267,Z159⟩,⟨(R Z996 u28 28),Z4954,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R (R Z5490 u48 48) u112 112) u117 117),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z2937 57),Z6400,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4342 u48 48) u112 112),(R Z7488 u116 116),(R u71 Z330 71)⟩,⟨Z1235,(R Z5064 u84 84),Z1235,Z1235⟩,⟨(R u121 Z2125 121),Z5612,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u63 Z3231 63),Z6714,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z599,(R (R (R Z4660 u48 48) u112 112) u117 117),(R Z7628 u116 116),Z599⟩,⟨(R u62 Z1520 62),(R (R (R Z5173 u48 48) u84 84) u112 112),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2299,(R (R (R Z5761 u48 48) u109 109) u112 112),Z2299,Z2299⟩,⟨Z3505,(R Z6818 u88 88),Z3505,Z3505⟩⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R Z4832 u76 76),(R Z7774 u116 116),(R (R Z807 u76 76) u112 112)⟩,⟨Z1750,(R Z5286 u109 109),Z1750,Z1750⟩,⟨Z2634,Z6028,Z2634,Z2634⟩,⟨Z3716,Z6942,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3783,(R Z6997 u28 28),(R u1 Z18 1)⟩,⟨Z864,(R Z4870 u76 76),(R Z7823 u99 99),Z864⟩,⟨Z1790,(R (R (R Z5424 u48 48) u93 93) u112 112),Z1790,Z1790⟩,⟨Z2682,(R Z6192 u88 88),Z2682,Z2682⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4095 u48 48) u112 112),(R Z7332 u88 88),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1081,Z4979,Z1081,Z1081⟩,⟨Z1973,(R (R Z5528 u93 93) u117 117),Z1973,Z1973⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6492,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4405 u93 93) u117 117),Z7531,(R u71 Z369 71)⟩,⟨(R Z1363 u28 28),(R (R Z5104 u84 84) u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2191,Z5661,Z2191,Z2191⟩,⟨Z3341,Z6759,Z3341,Z3341⟩⟩,⟨⟨(R Z677 u10 10),(R (R Z4753 u76 76) u84 84),(R (R Z7689 u28 28) u88 88),(R Z677 u10 10)⟩,⟨Z1606,(R Z5224 u93 93),Z1606,Z1606⟩,⟨(R u126 Z2394 126),Z5805,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3589,(R Z6845 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3841,Z7199,(R u65 Z34 65)⟩,⟨Z922,(R Z4906 u84 84),Z922,Z922⟩,⟨Z1832,Z5445,Z1832,Z1832⟩,⟨(R u62 Z2781 62),(R Z6268 u99 99),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z287,(R (R Z4160 u84 84) u109 109),(R Z7412 u88 88),Z287⟩,⟨(R (R Z1128 u88 88) u94 94),Z5007,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u71 Z2012 71),(R Z5557 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3059 121),(R (R Z6564 u28 28) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R (R Z4528 u48 48) u112 112),(R Z7576 u116 116),(R u90 (R u74 Z483 74) 90)⟩,⟨Z1387,(R Z5127 u84 84),Z1387,Z1387⟩,⟨(R Z2237 u99 99),Z5693,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3386,Z6784,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4776 u76 76) u109 109),(R (R Z7734 u28 28) u99 99),(R u7 Z719 7)⟩,⟨Z1659,Z5242,Z1659,Z1659⟩,⟨(R u57 Z2516 57),Z5855,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3620,Z6862,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3878,(R Z7239 u88 88),(R u74 (R u65 Z70 65) 74)⟩,⟨Z973,Z4925,Z973,Z973⟩,⟨(R Z1870 u116 116),(R Z5473 u109 109),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u120 Z2857 120),(R Z6344 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4227 u48 48) u112 112),Z7464,(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),(R (R Z5036 u48 48) u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 Z2072 120),(R (R Z5591 u48 48) u112 112),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u62 Z3192 62),(R (R Z6648 u99 99) u116 116),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z535,(R (R (R Z4624 u48 48) u109 109) u112 112),Z7599,Z535⟩,⟨Z1461,(R Z5151 u84 84),Z1461,Z1461⟩,⟨(R Z2264 u48 48),(R (R Z5728 u109 109) u117 117),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3452,Z6805,Z3452,Z3452⟩⟩,⟨⟨Z758,(R (R Z4817 u76 76) u93 93),(R Z7755 u28 28),Z758⟩,⟨Z1729,(R Z5264 u117 117),Z1729,Z1729⟩,⟨Z2596,Z5980,Z2596,Z2596⟩,⟨Z3689,Z6903,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z163,(R Z3997 u76 76),(R Z7275 u99 99),Z163⟩,⟨Z1038,(R Z4958 u109 109),Z1038,Z1038⟩,⟨Z1925,Z5497,Z1925,Z1925⟩,⟨(R u57 Z2945 57),Z6416,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z334,Z4348,Z7492,Z334⟩,⟨(R u57 Z1253 57),(R Z5068 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2147,Z5623,Z2147,Z2147⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6720 u88 88),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z615,(R Z4680 u117 117),(R (R Z7641 u88 88) u116 116),Z615⟩,⟨(R u63 Z1557 63),(R (R Z5179 u84 84) u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2308,(R Z5766 u109 109),Z2308,Z2308⟩,⟨Z3519,Z6823,Z3519,Z3519⟩⟩,⟨⟨Z811,(R Z4838 u76 76),(R (R Z7780 u99 99) u116 116),Z811⟩,⟨Z1754,(R (R Z5292 u48 48) u112 112),Z1754,Z1754⟩,⟨Z2652,Z6048,Z2652,Z2652⟩,⟨Z3733,Z6955,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,Z7012,(R u65 Z22 65)⟩,⟨(R Z885 u26 26),(R (R Z4877 u76 76) u109 109),(R (R Z7830 u99 99) u116 116),(R Z885 u26 26)⟩,⟨Z1820,(R Z5429 u93 93),Z1820,Z1820⟩,⟨Z2729,Z6212,Z2729,Z2729⟩⟩,⟨⟨Z247,Z4116,(R (R Z7360 u28 28) u116 116),Z247⟩,⟨Z1090,(R (R Z4984 u48 48) u112 112),Z1090,Z1090⟩,⟨Z1977,(R Z5536 u93 93),Z1977,Z1977⟩,⟨(R u57 Z3020 57),(R (R Z6508 u88 88) u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4422,(R Z7537 u116 116),(R u1 Z405 1)⟩,⟨Z1370,(R (R Z5109 u84 84) u93 93),Z1370,Z1370⟩,⟨Z2200,(R Z5668 u117 117),Z2200,Z2200⟩,⟨Z3355,Z6763,Z3355,Z3355⟩⟩,⟨⟨(R u74 Z683 74),(R (R Z4757 u76 76) u84 84),(R Z7697 u88 88),(R u74 Z683 74)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R (R Z5228 u48 48) u93 93) u112 112),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u63 Z2415 63),(R (R (R Z5821 u48 48) u109 109) u112 112),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3595,Z6850,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,(R Z7204 u88 88),(R u1 Z39 1)⟩,⟨Z941,(R Z4910 u84 84),Z941,Z941⟩,⟨Z1836,Z5452,Z1836,Z1836⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6288 u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z291,(R Z4168 u84 84),(R Z7440 u88 88),Z291⟩,⟨(R u7 Z1137 7),(R (R Z5014 u48 48) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3092 u64 64),Z6584,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R (R Z4562 u48 48) u112 112),(R (R Z7586 u88 88) u116 116),(R (R u74 Z488 74) u76 76)⟩,⟨Z1391,(R (R (R Z5131 u48 48) u84 84) u112 112),Z1391,Z1391⟩,⟨(R Z2241 u99 99),(R Z5703 u117 117),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3424,Z6790,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4780 u76 76) u117 117),(R (R Z7739 u28 28) u116 116),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),Z5248,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),Z5894,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3642,(R (R Z6867 u99 99) u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3882,(R Z7253 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z980,(R Z4929 u109 109),Z980,Z980⟩,⟨Z1879,(R Z5477 u117 117),Z1879,Z1879⟩,⟨(R u120 Z2912 120),(R Z6360 u88 88),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4248,(R Z7470 u99 99),(R u71 Z321 71)⟩,⟨Z1193,(R Z5043 u117 117),Z1193,Z1193⟩,⟨(R u57 Z2086 57),(R Z5600 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3197 126),(R Z6668 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4650 u48 48) u112 112),Z7608,(R Z543 u76 76)⟩,⟨(R Z1471 u61 61),(R (R (R Z5158 u48 48) u84 84) u112 112),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2282,(R (R Z5736 u48 48) u112 112),Z2282,Z2282⟩,⟨Z3472,Z6809,Z3472,Z3472⟩⟩,⟨⟨Z779,(R (R (R Z4822 u76 76) u93 93) u117 117),(R (R Z7761 u28 28) u116 116),Z779⟩,⟨Z1736,(R (R Z5270 u48 48) u112 112),Z1736,Z1736⟩,⟨(R (R Z2610 u116 116) u122 122),Z5996,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3696,Z6909,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z180,(R (R (R Z4022 u48 48) u76 76) u112 112),(R Z7290 u116 116),Z180⟩,⟨Z1047,Z4964,Z1047,Z1047⟩,⟨Z1937,(R Z5512 u93 93),Z1937,Z1937⟩,⟨(R u121 Z2954 121),Z6440,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4364,(R Z7501 u88 88),(R u7 Z338 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5089 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2161 u10 10),(R (R Z5628 u109 109) u117 117),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z3318,Z6727,Z3318,Z3318⟩⟩,⟨⟨Z623,(R Z4716 u117 117),(R (R Z7650 u28 28) u116 116),Z623⟩,⟨(R u63 Z1566 63),(R (R Z5188 u84 84) u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2318 u61 61),(R (R Z5772 u48 48) u112 112),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3528,(R (R Z6829 u28 28) u88 88),Z3528,Z3528⟩⟩,⟨⟨(R u1 Z828 1),(R Z4847 u76 76),(R Z7798 u99 99),(R u1 Z828 1)⟩,⟨Z1759,Z5298,Z1759,Z1759⟩,⟨(R (R Z2662 u99 99) u116 116),Z6068,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3739,(R Z6972 u28 28),Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37625 ok37625)
