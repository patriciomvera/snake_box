import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s31762 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473789) (lf 57349) (lf 57349)) (node (lf 126455515504802) (lf 1080987066341130268) (lf 126455515504802) (lf 126455515504802)) (node (lf 42336231399437) (lf 1080987069293920328) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584210991) (lf 6125012663782550487052) (lf 7584210991) (lf 7584210991))) (node (node (lf 81000834017453136398098442) (lf 100062672109579) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11745452199) (lf 8486484153190006341676) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726248130400632852) (lf 123159664476246) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130743) (lf 936839987327189024) (lf 16712130743) (lf 16712130743))) (node (node (lf 1243039678052057092) (lf 7114162187) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 9076626847213796245654) (lf 9150620988537844842550) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765561280206010400794) (lf 137998104789004) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3195157)) (node (node (lf 33537319477269) (lf 1117024657037197323) (lf 33537319477269) (lf 33537319477269)) (node (lf 97926681115941660810297348) (lf 1080969471202000960) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678076771388835266596) (lf 101166210785318) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3178833))) (node (node (node (lf 1335435) (lf 85765799510027) (lf 1335435) (lf 1335435)) (node (lf 58827831877675) (lf 9150404810258172526636) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 1080980466318344268) (lf 7449862223) (lf 7449862223)) (node (lf 62129856716849) (lf 7453250294686092181516) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187979) (lf 7114014731) (lf 1187979) (lf 1187979)) (node (lf 132504104607919) (lf 1116987273641803820) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232641470487) (lf 8486529214475047567450) (lf 52232641470487) (lf 52232641470487)) (node (lf 1711431637323710524) (lf 936849888703545382) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 10256777031044682629126) (lf 123159664746582) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1414163272302936090) (lf 1035937872303685690) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 6241820701) (lf 1130494775867523092) (lf 6241820701) (lf 6241820701)) (lf 3211553)) (node (node (lf 2080595991) (lf 900805692213379100) (lf 2080595991) (lf 2080595991)) (node (lf 14430101705) (lf 8412697187890150195264) (lf 14430101705) (lf 14430101705)) (node (lf 7584145509) (lf 104465416757296) (lf 7584145509) (lf 7584145509)) (lf 3277145))) (node (node (node (lf 9463472261) (lf 1080949679992307723) (lf 9463472261) (lf 9463472261)) (node (lf 26941055082509) (lf 8855301941074556616748) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716465226540220432) (lf 1117018059967332428) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 958563) (lf 828753600833699860) (lf 958563) (lf 958563))) (node (node (lf 2214731785) (lf 123158188351552) (lf 2214731785) (lf 2214731785)) (node (lf 1466531) (lf 900819986133090358) (lf 1466531) (lf 1466531)) (node (lf 66526426882121) (lf 1117024664016584816) (lf 66526426882121) (lf 66526426882121)) (node (lf 17248952545) (lf 909828291610361904) (lf 17248952545) (lf 17248952545))) (node (node (lf 14564139159) (lf 1080983764853276683) (lf 14564139159) (lf 14564139159)) (node (lf 105015575691422) (lf 1035947767908483130) (lf 105015575691422) (lf 105015575691422)) (node (lf 123710025162959) (lf 1130534358420930582) (lf 123710025162959) (lf 123710025162959)) (lf 3522861)) (node (node (lf 1297071879269613584) (lf 7896107269240841109532) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 4899512329) (lf 1116998268758081600) (lf 4899512329) (lf 4899512329)) (node (lf 8121098313) (lf 130854635348078) (lf 8121098313) (lf 8121098313)) (lf 3457381))) (node (node (node (lf 13490069641) (lf 1035922479140667403) (lf 13490069641) (lf 13490069641)) (node (lf 792728653582860428) (lf 1035922479140929580) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839167571) (lf 1035951073825439828) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 972862187813208090) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 1026930672914726923) (lf 1812127763) (lf 1812127763)) (node (lf 1396180759362289702) (lf 9150539923744552026166) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 15101272277) (lf 1130488177992351752) (lf 15101272277) (lf 15101272277)) (node (lf 3211529) (lf 1071975470918910040) (lf 3211529) (lf 3211529))) (node (node (lf 50031738707987) (lf 125353654567012) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161584323) (lf 136347495776314) (lf 14161584323) (lf 14161584323)) (node (lf 1153045214564942032) (lf 16845832224) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3522881)) (node (node (lf 11611185315) (lf 1008922875233206300) (lf 11611185315) (lf 11611185315)) (node (lf 50033081294923) (lf 8855392028460266979400) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742821) (lf 828753600028393480) (lf 7315742821) (lf 7315742821)) (lf 3424627)))) (node (node (node (node (lf 548869) (lf 3383707) (lf 548869) (lf 548869)) (node (lf 3288653861) (lf 9150611967044938924060) (lf 3288653861) (lf 3288653861)) (node (lf 44535388872717) (lf 8855464086054305038408) (lf 44535388872717) (lf 44535388872717)) (node (lf 110620845065368920025317422) (lf 855768600991186956) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 702640716170477700) (lf 1116992772475125814) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040452263) (lf 1026943871886327852) (lf 16040452263) (lf 16040452263)) (node (lf 117112149942421) (lf 8855464093750886432854) (lf 117112149942421) (lf 117112149942421)) (node (lf 2039929) (lf 118760007204896) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670547) (lf 136348770959436) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711622839) (lf 900825483422728250) (lf 16711622839) (lf 16711622839)) (node (lf 122610245001371) (lf 792710508083281932) (lf 122610245001371) (lf 122610245001371)) (lf 3211543)) (node (node (lf 86322065875085) (lf 7379472334386467536924) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377215173) (lf 1008922877649125440) (lf 125908377215173) (lf 125908377215173)) (node (lf 129757741858980) (lf 1130517866820010022) (lf 129757741858980) (lf 129757741858980)) (lf 3293521))) (node (node (node (lf 1597603) (lf 85771235721244) (lf 1597603) (lf 1597603)) (node (lf 90068884532267570048622602) (lf 981879282807029804) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040730831) (lf 123159932780620) (lf 16040730831) (lf 16040730831)) (node (lf 132507192107185) (lf 7453277316283856453644) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1302667) (lf 136347495383051) (lf 1302667) (lf 1302667)) (node (lf 132504104607889) (lf 981884780365168694) (lf 132504104607889) (lf 132504104607889)) (node (lf 122610110881943) (lf 8855473103149164445786) (lf 122610110881943) (lf 122610110881943)) (node (lf 2105581) (lf 909831589474156582) (lf 2105581) (lf 2105581))) (node (node (lf 14429642899) (lf 117657073172566) (lf 14429642899) (lf 14429642899)) (node (lf 4094124077) (lf 7114162234) (lf 4094124077) (lf 4094124077)) (node (lf 14832853149) (lf 1130525562193559572) (lf 14832853149) (lf 14832853149)) (lf 3227943)) (node (node (lf 12819095707) (lf 85769020981276) (lf 12819095707) (lf 12819095707)) (node (lf 15503909071) (lf 9150566950839874437184) (lf 15503909071) (lf 15503909071)) (node (lf 8121098343) (lf 1130534360165761072) (lf 8121098343) (lf 8121098343)) (lf 3440987))) (node (node (node (lf 10000375941) (lf 1116978478823964700) (lf 10000375941) (lf 10000375941)) (node (lf 90673421238059478307651596) (lf 7896107278036934131756) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 132505178595529) (lf 131948912394316) (lf 132505178595529) (lf 132505178595529)) (node (lf 974931) (lf 936853186030469140) (lf 974931) (lf 974931))) (node (node (lf 5436088337) (lf 1035933476740448320) (lf 5436088337) (lf 5436088337)) (node (lf 12416606373) (lf 1008916279908171830) (lf 12416606373) (lf 12416606373)) (node (lf 123709622509781) (lf 1080989262411546724) (lf 123709622509781) (lf 123709622509781)) (node (lf 3187075) (lf 972881984928546864) (lf 3187075) (lf 3187075))) (node (node (lf 14564139145) (lf 125359358771211) (lf 14564139145) (lf 14564139145)) (node (lf 106115691389105) (lf 126458870415418) (lf 106115691389105) (lf 106115691389105)) (node (lf 1008928926708973726) (lf 1130496975293464602) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3522871)) (node (node (lf 3422904355) (lf 8486403079600620503068) (lf 3422904355) (lf 3422904355)) (node (lf 5973286921) (lf 981894675969966152) (lf 5973286921) (lf 5973286921)) (node (lf 61030211084331) (lf 1130534361910591562) (lf 61030211084331) (lf 61030211084331)) (lf 3441003))) (node (node (node (lf 221195) (lf 1116987273641295883) (lf 221195) (lf 221195)) (node (lf 1062946280693858444) (lf 7896161321232462676012) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698586323) (lf 8855464092651374805076) (lf 14698586323) (lf 14698586323)) (node (lf 991349) (lf 7453250302382673575962) (lf 991349) (lf 991349))) (node (node (lf 14161191059) (lf 1080973871060746312) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 963870382929657910) (lf 101717107957927) (lf 101717107957927)) (node (lf 136904298930377) (lf 1130496974085505032) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178765) (lf 972891881472720976) (lf 3178765) (lf 3178765))) (node (node (lf 120407060603027) (lf 1117018061242564708) (lf 120407060603027) (lf 120407060603027)) (node (lf 1859779) (lf 7896107289032050409536) (lf 1859779) (lf 1859779)) (node (lf 7181475939) (lf 138003608223776) (lf 7181475939) (lf 7181475939)) (lf 3260741)) (node (node (lf 15369347237) (lf 9150539909450900865052) (lf 15369347237) (lf 15369347237)) (node (lf 99739700883462732043010058) (lf 8486466154184659615816) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584194637) (lf 104465953783816) (lf 7584194637) (lf 7584194637)) (lf 3375481)))) (node (node (node (node (lf 286739) (lf 3506559) (lf 286739) (lf 286739)) (node (lf 401447) (lf 1080949679992946716) (lf 401447) (lf 401447)) (node (lf 100344827939107644646129676) (lf 1080973869248757832) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131957436235950) (lf 104463000141836) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 139275) (lf 9328754746) (lf 139275) (lf 139275)) (node (lf 62126769446959) (lf 1117015864433901612) (lf 62126769446959) (lf 62126769446959)) (node (lf 990910679573217476) (lf 1080981565830152278) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 140754200477880) (lf 828755800930730020) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1220741) (lf 1035944469373550603) (lf 1220741) (lf 1220741)) (node (lf 1581241) (lf 105560230330426) (lf 1581241) (lf 1581241)) (node (lf 9224371956933029609626) (lf 104463000838156) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162395)) (node (node (lf 120956816408724) (lf 774704904928591900) (lf 120956816408724) (lf 120956816408724)) (node (lf 1026937276696404162) (lf 9150539929242110165056) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1892455) (lf 138001058709546) (lf 1892455) (lf 1892455)) (lf 3424597))) (node (node (node (lf 1409359877) (lf 981870486713761803) (lf 1409359877) (lf 1409359877)) (node (lf 94569476931722) (lf 1080958476085575724) (lf 94569476931722) (lf 94569476931722)) (node (lf 1827023) (lf 125359358771276) (lf 1827023) (lf 1827023)) (node (lf 141303419117745) (lf 909831587729326092) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1695903) (lf 105562445021248) (lf 1695903) (lf 1695903)) (node (lf 8855301943827497320592) (lf 1116992771199549494) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14430134423) (lf 9150666044325327929434) (lf 14430134423) (lf 14430134423)) (node (lf 7986864223) (lf 104465954062378) (lf 7986864223) (lf 7986864223))) (node (node (lf 118209782145171) (lf 123159932780555) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094009373) (lf 1080980466318344250) (lf 4094009373) (lf 4094009373)) (node (lf 1008927827197329564) (lf 1130494776001740822) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3195179)) (node (node (lf 14966841503) (lf 8043645193033766928412) (lf 14966841503) (lf 14966841503)) (node (lf 126458200178888) (lf 1117015865776078912) (lf 126458200178888) (lf 126458200178888)) (node (lf 991335) (lf 138003608961118) (lf 991335) (lf 991335)) (lf 3162463))) (node (node (node (lf 13221666949) (lf 864785695783780396) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292621) (lf 900814490588217388) (lf 97318390292621) (lf 97318390292621)) (node (lf 132505178546321) (lf 8486466160781729382484) (lf 132505178546321) (lf 132505178546321)) (node (lf 13651122103079349665842) (lf 104465953898518) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14026940557) (lf 1080969473014235200) (lf 14026940557) (lf 14026940557)) (node (lf 12349489300) (lf 9150485880549023481910) (lf 12349489300) (lf 12349489300)) (node (lf 123709622509769) (lf 1117019159479009382) (lf 123709622509769) (lf 123709622509769)) (node (lf 3260675) (lf 107764891713604) (lf 3260675) (lf 3260675))) (node (node (lf 972878684649324680) (lf 15033524330) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 140750441922736) (lf 1035953265466703930) (lf 140750441922736) (lf 140750441922736)) (node (lf 123710025212113) (lf 1130511268944838682) (lf 123710025212113) (lf 123710025212113)) (lf 3473723)) (node (node (lf 15235063971) (lf 981870486714155036) (lf 15235063971) (lf 15235063971)) (node (lf 14564335817) (lf 109958276939848) (lf 14564335817) (lf 14564335817)) (node (lf 58830516477995) (lf 1130534363252768862) (lf 58830516477995) (lf 58830516477995)) (lf 3285391))) (node (node (node (lf 1269899) (lf 900819990360948790) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 9150539918246993887276) (lf 7449485359) (lf 7449485359)) (node (lf 14430134467) (lf 1080980466318524500) (lf 14430134467) (lf 14430134467)) (node (lf 991351) (lf 936849887898239002) (lf 991351) (lf 991351))) (node (node (lf 12013756563) (lf 116557561364556) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841255) (lf 9150566945342316298294) (lf 105015642841255) (lf 105015642841255)) (node (lf 9150593986187843240136) (lf 1130514566271811592) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3326221) (lf 8781650092559614853200) (lf 3326221) (lf 3326221))) (node (node (lf 981870491076804746) (lf 1080990363735162982) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 55531042021443) (lf 8486403099391829803072) (lf 55531042021443) (lf 55531042021443)) (node (lf 15369789603) (lf 1130500274499485732) (lf 15369789603) (lf 15369789603)) (lf 3244363)) (node (node (lf 1368103) (lf 9150548916650155622428) (lf 1368103) (lf 1368103)) (node (lf 113263322349706) (lf 1008926176720928840) (lf 113263322349706) (lf 113263322349706)) (node (lf 7315497005) (lf 972881982244192264) (lf 7315497005) (lf 7315497005)) (lf 3506553)))) (node (node (node (node (lf 1204357) (lf 774704900767711243) (lf 1204357) (lf 1204357)) (node (lf 401417) (lf 7084369473998944649260) (lf 401417) (lf 401417)) (node (lf 6376005711) (lf 981901273039798348) (lf 6376005711) (lf 6376005711)) (node (lf 131407076245678) (lf 828753600296828940) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 385055) (lf 15033524282) (lf 385055) (lf 385055)) (node (lf 4362477585) (lf 1035922479409578028) (lf 4362477585) (lf 4362477585)) (node (lf 990910679573102740) (lf 1035951074228093018) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2056411) (lf 828759099599880230) (lf 2056411) (lf 2056411))) (node (node (lf 14295474325) (lf 1080980468130512980) (lf 14295474325) (lf 14295474325)) (node (lf 33539064422427) (lf 954873077803057210) (lf 33539064422427) (lf 33539064422427)) (node (lf 6241869909) (lf 1130525561656688652) (lf 6241869909) (lf 6241869909)) (lf 3375389)) (node (node (lf 1302559) (lf 8043600157037493141532) (lf 1302559) (lf 1302559)) (node (lf 1026937276495052932) (lf 963875880487796800) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577847527) (lf 1130525563669954602) (lf 16577847527) (lf 16577847527)) (lf 3424599))) (node (node (node (lf 2483134469) (lf 1026906486276390940) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131661) (lf 8043645201829859950636) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843418185) (lf 136354475212876) (lf 62127843418185) (lf 62127843418185)) (node (lf 9445818464107209818288) (lf 855768601528057876) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1140957193) (lf 963875882702389312) (lf 1140957193) (lf 1140957193)) (node (lf 3959873587) (lf 8043645207327418089526) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061571222) (lf 1080990369439416422) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 25636487262) (lf 936853187506864170) (lf 25636487262) (lf 25636487262))) (node (node (lf 12416376981) (lf 1035947767908483083) (lf 12416376981) (lf 12416376981)) (node (lf 105565935550638) (lf 1080981565829988410) (lf 105565935550638) (lf 105565935550638)) (node (lf 6376087583) (lf 138001461198870) (lf 6376087583) (lf 6376087583)) (lf 3326251)) (node (node (lf 10625612834976808796176) (lf 8855301932278463594524) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5436416069) (lf 9150611986836148224064) (lf 5436416069) (lf 5436416069)) (node (lf 925797) (lf 138002266832970) (lf 925797) (lf 925797)) (lf 3342687))) (node (node (node (lf 319495) (lf 981879286095626284) (lf 319495) (lf 319495)) (node (lf 130303739125901) (lf 963864884029259820) (lf 130303739125901) (lf 130303739125901)) (node (lf 1080978823360086160) (lf 8412697198885266473044) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2023603) (lf 972881983183716374) (lf 2023603) (lf 2023603))) (node (node (lf 936845489248239752) (lf 963880277192015879) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1499191) (lf 1116992771199696950) (lf 1499191) (lf 1499191)) (node (lf 14564384969) (lf 137998776573974) (lf 14564384969) (lf 14564384969)) (node (lf 3449251) (lf 122058542874718) (lf 3449251) (lf 3449251))) (node (node (lf 32437539397651) (lf 136354475212811) (lf 32437539397651) (lf 32437539397651)) (node (lf 5570650179) (lf 126450951569466) (lf 5570650179) (lf 5570650179)) (node (lf 141302345441489) (lf 137999715434528) (lf 141302345441489) (lf 141302345441489)) (lf 3375425)) (node (node (lf 12013887651) (lf 1080949679992700956) (lf 12013887651) (lf 12013887651)) (node (lf 119310502109321) (lf 1008922878185996360) (lf 119310502109321) (lf 119310502109321)) (node (lf 13355929156955920744490) (lf 6493992579054663139336) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3408241))) (node (node (node (lf 42334217805837) (lf 981884783653765174) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702699) (lf 8855401020266358947884) (lf 11879702699) (lf 11879702699)) (node (lf 8043744303020015894674) (lf 981902373625217110) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974935) (lf 936853186433122330) (lf 974935) (lf 974935))) (node (node (lf 46731190509587) (lf 15033524300) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802505322647) (lf 1026920777712959542) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909840411) (lf 1130534357481406472) (lf 52232909840411) (lf 52232909840411)) (lf 3260687)) (node (node (lf 18143888236557) (lf 131950724382826) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042086981) (lf 954868679756578880) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693667) (lf 1130525563267301412) (lf 7315693667) (lf 7315693667)) (lf 3391821)) (node (node (lf 88859811120685952352403462) (lf 981870487788011548) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921925) (lf 9150566955237920948296) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 828743704692031500) (lf 1957999) (lf 1957999)) (lf 3375485))))) (node (node (node (node (node (lf 90117) (lf 3506557) (lf 90117) (lf 90117)) (node (lf 126456052375714) (lf 1117015863360159772) (lf 126456052375714) (lf 126456052375714)) (node (lf 51132458688525) (lf 1117015866312949832) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449960551) (lf 6272586616372495335436) (lf 7449960551) (lf 7449960551))) (node (node (lf 86321394720901) (lf 100064887128118) (lf 86321394720901) (lf 86321394720901)) (node (lf 12819226795) (lf 981879283881033772) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726246480931749908) (lf 1080987070233444438) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577781975) (lf 1071950177184858144) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220755) (lf 9329000524) (lf 1220755) (lf 1220755)) (node (lf 9076653868811560468630) (lf 1080963973644107830) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765570287405265141786) (lf 1130493675819008012) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3227925)) (node (node (lf 85837127663781805736280084) (lf 1117024658312331376) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 117111478853827) (lf 1116998268757835840) (lf 117111478853827) (lf 117111478853827)) (node (lf 125909316706469) (lf 138001058676774) (lf 125909316706469) (lf 125909316706469)) (lf 3211601))) (node (node (node (lf 1597579) (lf 85771235573788) (lf 1597579) (lf 1597579)) (node (lf 58827831894059) (lf 864785690750566444) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448523) (lf 1117009263874179148) (lf 14027448523) (lf 14027448523)) (node (lf 7583965233) (lf 7674611223571009454092) (lf 7583965233) (lf 7583965233))) (node (node (lf 1302673) (lf 9329000506) (lf 1302673) (lf 1302673)) (node (lf 106114751766673) (lf 9150666019036560490540) (lf 106114751766673) (lf 106114751766673)) (node (lf 12618104422856315822162) (lf 8855464095949909688410) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 2105595) (lf 972878685722574886) (lf 2105595) (lf 2105595))) (node (node (lf 10256777044239291965446) (lf 1026938372113596502) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11584825526706189451290) (lf 1080973869248479290) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6241755165) (lf 1130496974890811412) (lf 6241755165) (lf 6241755165)) (lf 3244321)) (node (node (lf 6375596059) (lf 981870486714007580) (lf 6375596059) (lf 6375596059)) (node (lf 15503843529) (lf 8486484164185122619456) (lf 15503843529) (lf 15503843529)) (node (lf 8121016421) (lf 138001461411888) (lf 8121016421) (lf 8121016421)) (lf 3342681))) (node (node (node (lf 10000343173) (lf 1080949681804935196) (lf 10000343173) (lf 10000343173)) (node (lf 90671650296583557193433100) (lf 9150449846254446313516) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12396716465226540187664) (lf 126450951569484) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 958547) (lf 8781442893991406600212) (lf 958547) (lf 958547))) (node (node (lf 3288473609) (lf 1026926274868150283) (lf 3288473609) (lf 3288473609)) (node (lf 1466515) (lf 7822320307239519846454) (lf 1466515) (lf 1466515)) (node (lf 66526426865737) (lf 1035953265735155812) (lf 66526426865737) (lf 66526426865737)) (node (lf 17248952513) (lf 936849889374634032) (lf 17248952513) (lf 17248952513))) (node (node (lf 12416360585) (lf 1080983766665396314) (lf 12416360585) (lf 12416360585)) (node (lf 1581121) (lf 119853881704506) (lf 1581121) (lf 1581121)) (node (lf 123710025162911) (lf 137999044313114) (lf 123710025162911) (lf 123710025162911)) (lf 3359031)) (node (node (lf 1335331) (lf 8043681221830785957916) (lf 1335331) (lf 1335331)) (node (lf 5973352521) (lf 9150666030031676768320) (lf 5973352521) (lf 5973352521)) (node (lf 991345) (lf 138004682752110) (lf 991345) (lf 991345)) (lf 3506533))) (node (node (node (lf 109960827576452) (lf 1035922481624170540) (lf 109960827576452) (lf 109960827576452)) (node (lf 1062946280693907620) (lf 94565114150956) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107603027) (lf 123159530258516) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 828753601236353050) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 1035937872303685643) (lf 10134659219) (lf 10134659219)) (node (lf 1396180759362289686) (lf 1008923976489680950) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 136903762026697) (lf 137997836353544) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227913) (lf 1071978769453793374) (lf 3227913) (lf 3227913))) (node (node (lf 85232590831888008332066826) (lf 1080989262411497483) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235326147) (lf 1117024657037197370) (lf 15235326147) (lf 15235326147)) (node (lf 1153045214564909264) (lf 16845881376) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3547567)) (node (node (lf 125905692565667) (lf 8412670146501176623132) (lf 125905692565667) (lf 125905692565667)) (node (lf 50032947060803) (lf 9150539933640156676168) (lf 50032947060803) (lf 50032947060803)) (node (lf 7315742797) (lf 8781397851398063046664) (lf 7315742797) (lf 7315742797)) (lf 3506547)))) (node (node (node (node (lf 548871) (lf 3408255) (lf 548871) (lf 548871)) (node (lf 2617548809) (lf 1035913683316555804) (lf 2617548809) (lf 2617548809)) (node (lf 51132727140365) (lf 9150611991234194735176) (lf 51132727140365) (lf 51132727140365)) (node (lf 132507192058063) (lf 7453178237092054122508) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 774698310208405636) (lf 105557411708939) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040583343) (lf 1035951071141085228) (lf 16040583343) (lf 16040583343)) (node (lf 121510599237829) (lf 9150611998930776129622) (lf 121510599237829) (lf 121510599237829)) (node (lf 8121147481) (lf 6494001601647080685604) (lf 8121147481) (lf 8121147481))) (node (node (lf 14295408787) (lf 123159530528852) (lf 14295408787) (lf 14295408787)) (node (lf 12953526455) (lf 981890277923356730) (lf 12953526455) (lf 12953526455)) (node (lf 120410684874907) (lf 1130500272888872972) (lf 120410684874907) (lf 120410684874907)) (lf 3227927)) (node (node (lf 121506572230797) (lf 774704902915325980) (lf 121506572230797) (lf 121506572230797)) (node (lf 117111478853765) (lf 8486457142587358347328) (lf 117111478853765) (lf 117111478853765)) (node (lf 125909249589412) (lf 1130522264866586662) (lf 125909249589412) (lf 125909249589412)) (lf 3342673))) (node (node (node (lf 873787397950750852) (lf 954848888546885643) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 90068884532267569981440010) (lf 123156845510700) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695947) (lf 1026940568519524428) (lf 1695947) (lf 1695947)) (node (lf 141303419363505) (lf 104465953816588) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1433739) (lf 136348770959418) (lf 1433739) (lf 1433739)) (node (lf 864788446912544912) (lf 123157516599350) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16577667287) (lf 9150621008329054142554) (lf 16577667287) (lf 16577667287)) (node (lf 2105565) (lf 972881984257458214) (lf 2105565) (lf 2105565))) (node (node (lf 12282224791) (lf 1080981567642140758) (lf 12282224791) (lf 12282224791)) (node (lf 4094124061) (lf 131948912148538) (lf 4094124061) (lf 4094124061)) (node (lf 15101305045) (lf 1130488178931875862) (lf 15101305045) (lf 15101305045)) (lf 3260711)) (node (node (lf 14966579355) (lf 1080949679992553500) (lf 14966579355) (lf 14966579355)) (node (lf 117661570236610) (lf 1026943873228505152) (lf 117661570236610) (lf 117661570236610)) (node (lf 7584145481) (lf 16845881528) (lf 7584145481) (lf 7584145481)) (lf 3473755))) (node (node (node (lf 11074117765) (lf 819749699509993516) (lf 11074117765) (lf 11074117765)) (node (lf 90673421238057828838834188) (lf 1008916279237083180) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 132506252353743) (lf 136347495776332) (lf 132506252353743) (lf 132506252353743)) (node (lf 974899) (lf 972881983049498644) (lf 974899) (lf 974899))) (node (node (lf 5436219409) (lf 105560230330379) (lf 5436219409) (lf 5436219409)) (node (lf 12013838485) (lf 8412616117599299239990) (lf 12013838485) (lf 12013838485)) (node (lf 119311441764553) (lf 1117018059967381604) (lf 119311441764553) (lf 119311441764553)) (node (lf 3219847) (lf 8781532981377116962864) (lf 3219847) (lf 3219847))) (node (node (lf 101165137297544) (lf 125359359090788) (lf 101165137297544) (lf 101165137297544)) (node (lf 106115624272048) (lf 15033253946) (lf 106115624272048) (lf 106115624272048)) (node (lf 1008928926708908190) (lf 1130500273828397082) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3359035)) (node (node (lf 11208532131) (lf 900805694495195164) (lf 11208532131) (lf 11208532131)) (node (lf 14027399365) (lf 123158724706376) (lf 14027399365) (lf 14027399365)) (node (lf 59930565173291) (lf 1130525566220091472) (lf 59930565173291) (lf 59930565173291)) (lf 3457387))) (node (node (node (lf 352267) (lf 1116987274916986924) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 1008922876306948140) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 9150611997831264501844) (lf 14295916739) (lf 14295916739)) (node (lf 958565) (lf 8781415875692177211418) (lf 958565) (lf 958565))) (node (node (lf 10403111059) (lf 1117002666804314119) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091751) (lf 8855401025763917086774) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272265) (lf 1130500272620437512) (lf 15101272265) (lf 15101272265)) (node (lf 3195149) (lf 999917877283504216) (lf 3195149) (lf 3195149))) (node (node (lf 711654513434574986) (lf 126450951569419) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 14161633475) (lf 8043681241621995257920) (lf 14161633475) (lf 14161633475)) (node (lf 7181492323) (lf 138004682096672) (lf 7181492323) (lf 7181492323)) (lf 3342661)) (node (node (lf 125905692565637) (lf 8043744272225569259548) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291179273090748661770) (lf 963880278534307912) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584194605) (lf 882806691161735176) (lf 7584194605) (lf 7584194605)) (lf 3408249)))) (node (node (node (node (lf 548883) (lf 3539327) (lf 548883) (lf 548883)) (node (lf 319497) (lf 1116978477548781596) (lf 319497) (lf 319497)) (node (lf 100344827939109294114897932) (lf 1117002666804592712) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1080995317645164718) (lf 972854491231813644) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 253969) (lf 116557561364538) (lf 253969) (lf 253969)) (node (lf 4362477613) (lf 8486529189186280128556) (lf 4362477613) (lf 4362477613)) (node (lf 990910679573217428) (lf 1117010363385987158) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1153058410315055288) (lf 8781442902787499622436) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14295408773) (lf 116555346771979) (lf 14295408773) (lf 14295408773)) (node (lf 16711688377) (lf 1080969471201902650) (lf 16711688377) (lf 16711688377)) (node (lf 9224362949183415074970) (lf 138001461116940) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195163)) (node (node (lf 120956816408716) (lf 8855211860285916020764) (lf 120956816408716) (lf 120956816408716)) (node (lf 954873085387358340) (lf 1008923977160769600) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449927719) (lf 138001461362730) (lf 7449927719) (lf 7449927719)) (lf 3473749))) (node (node (node (lf 2483101701) (lf 981870490002604060) (lf 2483101701) (lf 2483101701)) (node (lf 95668988559498) (lf 1116987273641410604) (lf 95668988559498) (lf 95668988559498)) (node (lf 1958095) (lf 126458870415436) (lf 1958095) (lf 1958095)) (node (lf 1153054011731837136) (lf 972881982512627724) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1695919) (lf 954868679756480523) (lf 1695919) (lf 1695919)) (node (lf 1080969475564880016) (lf 7379562420672666271798) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 16577716439) (lf 1035953273654001764) (lf 16577716439) (lf 16577716439)) (node (lf 210014640652382) (lf 882806693443436586) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 118209782210711) (lf 123159933182042) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115691372719) (lf 1117009263874179130) (lf 106115691372719) (lf 106115691372719)) (node (lf 1826911) (lf 1130496975025029142) (lf 1826911) (lf 1826911)) (lf 3244331)) (node (node (lf 999903581552459926) (lf 1008911880116764700) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 126458200178882) (lf 8486529200181396406336) (lf 126458200178882) (lf 126458200178882)) (node (lf 843849) (lf 138004682702958) (lf 843849) (lf 843849)) (lf 3211615))) (node (node (node (lf 13221798021) (lf 94567328743468) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577771) (lf 8855337969871575646252) (lf 130304007577771) (lf 130304007577771)) (node (lf 132506252353681) (lf 963886875604074580) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056439) (lf 1071957876451164182) (lf 2056439) (lf 2056439))) (node (node (lf 11879456905) (lf 1116998268757737483) (lf 11879456905) (lf 11879456905)) (node (lf 101167016476820) (lf 123157516746806) (lf 101167016476820) (lf 101167016476820)) (node (lf 136904298930391) (lf 9150666050922397696102) (lf 136904298930391) (lf 136904298930391)) (node (lf 3285391) (lf 111063426596938) (lf 3285391) (lf 3285391))) (node (node (lf 118759605059720) (lf 131956428636171) (lf 118759605059720) (lf 118759605059720)) (node (lf 140750441873584) (lf 125351439925306) (lf 140750441873584) (lf 140750441873584)) (node (lf 123710025179345) (lf 1130514567479771162) (lf 123710025179345) (lf 123710025179345)) (lf 3506491)) (node (node (lf 11476983971) (lf 123155771916316) (lf 11476983971) (lf 11476983971)) (node (lf 14027399305) (lf 1080973869248512072) (lf 14027399305) (lf 14027399305)) (node (lf 13355938164705535475786) (lf 6124949611188743929864) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3309935))) (node (node (node (lf 1400971) (lf 100064886882358) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 8043744281021662281772) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 1117009263874359380) (lf 14430134419) (lf 14430134419)) (node (lf 8121147479) (lf 999900282681540634) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161240211) (lf 119852807847947) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841239) (lf 1026943872557416502) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 1130517864806744072) (lf 1794139) (lf 1794139)) (lf 3162383)) (node (node (lf 981871590588432522) (lf 1117019159478976523) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 46734412161093) (lf 900825485704495168) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007363) (lf 138001058660388) (lf 15504007363) (lf 15504007363)) (lf 3260747)) (node (node (lf 3691307043) (lf 1008926173768138780) (lf 3691307043) (lf 3691307043)) (node (lf 119860593516682) (lf 8412697192288196706376) (lf 119860593516682) (lf 119860593516682)) (node (lf 16175177957) (lf 7674728314962298044424) (lf 16175177957) (lf 16175177957)) (lf 3539321)))) (node (node (node (node (lf 1335429) (lf 774704907143184412) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 7379517379178834346028) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 123159530078284) (lf 7449747535) (lf 7449747535)) (node (lf 1974385) (lf 7453232280287582666764) (lf 1974385) (lf 1974385))) (node (node (lf 647199) (lf 125353654517818) (lf 647199) (lf 647199)) (node (lf 7583834161) (lf 8855473077860397006892) (lf 7583834161) (lf 7583834161)) (node (lf 1761367) (lf 123159932911706) (lf 1761367) (lf 1761367)) (node (lf 893021) (lf 104465954029606) (lf 893021) (lf 893021))) (node (node (lf 14295408773) (lf 1117009263874179083) (lf 14295408773) (lf 14295408773)) (node (lf 32439015923739) (lf 963880277192015930) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241869901) (lf 1130485979774369812) (lf 6241869901) (lf 6241869901)) (lf 3490077)) (node (node (lf 2214846491) (lf 8412535038512355262492) (lf 2214846491) (lf 2214846491)) (node (lf 1026937276696404100) (lf 8855401031261475225664) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16040911015) (lf 1130534359763107882) (lf 16040911015) (lf 16040911015)) (lf 3490135))) (node (node (node (lf 4630618117) (lf 1035913683047514123) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416811) (lf 1008911881190506540) (lf 59926672416811) (lf 59926672416811)) (node (lf 12396716465226540220488) (lf 1035953265466703948) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1153054011731607728) (lf 7969687075554907602964) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 2214731789) (lf 981890277923356683) (lf 2214731789) (lf 2214731789)) (node (lf 3691405331) (lf 1008911881861595190) (lf 3691405331) (lf 3691405331)) (node (lf 1777753) (lf 1117019166458445926) (lf 1777753) (lf 1777753)) (node (lf 17249018097) (lf 7969903260431649685546) (lf 17249018097) (lf 17249018097))) (node (node (lf 14563860629) (lf 1035947770391609434) (lf 14563860629) (lf 14563860629)) (node (lf 105565935550622) (lf 1117010363385823290) (lf 105565935550622) (lf 105565935550622)) (node (lf 12913148743045081579550) (lf 1130514567211335702) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3375405)) (node (node (lf 1297054836638056464) (lf 9150449837458353291292) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 44535120437257) (lf 1035933474525855808) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121000009) (lf 138002669486160) (lf 8121000009) (lf 8121000009)) (lf 3514795))) (node (node (node (lf 1122313) (lf 123156845395979) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 981879282807177260) (lf 97318390243469) (lf 97318390243469)) (node (lf 8855446076609906933904) (lf 8486484175180238897236) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2056419) (lf 1071961174986047510) (lf 2056419) (lf 2056419))) (node (node (lf 1204243) (lf 963880280748900424) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 1008922876978036790) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885015) (lf 16845881461) (lf 16711885015) (lf 16711885015)) (node (lf 3547567) (lf 130854635896942) (lf 3547567) (lf 3547567))) (node (node (lf 50029725442067) (lf 136354475368568) (lf 50029725442067) (lf 50029725442067)) (node (lf 6644392003) (lf 1080990361923141690) (lf 6644392003) (lf 6644392003)) (node (lf 9445746397716005191888) (lf 137999849668640) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3408193)) (node (node (lf 15235113123) (lf 1116978477548535836) (lf 15235113123) (lf 15235113123)) (node (lf 119311039013001) (lf 8412670170690432434248) (lf 119311039013001) (lf 119311039013001)) (node (lf 13355938164155175485482) (lf 828752500516749320) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3482023))) (node (node (node (lf 80999653353768227677749252) (lf 123157516566539) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702695) (lf 9150548925446248644652) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 9150566962934502342742) (lf 1744981) (lf 1744981)) (node (lf 974903) (lf 972881983452151834) (lf 974903) (lf 974903))) (node (node (lf 46731190509573) (lf 125351037075467) (lf 46731190509573) (lf 46731190509573)) (node (lf 135801968320663) (lf 8855464076158700388406) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765570287955625001034) (lf 1130484879725854732) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3293455)) (node (node (lf 51129505521691) (lf 136347495776263) (lf 51129505521691) (lf 51129505521691)) (node (lf 55531042021381) (lf 981890277923455040) (lf 55531042021381) (lf 55531042021381)) (node (lf 6778806341) (lf 1130534359360454692) (lf 6778806341) (lf 6778806341)) (lf 3440973)) (node (node (lf 127005875298467) (lf 8855419025868775440412) (lf 127005875298467) (lf 127005875298467)) (node (lf 51132727140427) (lf 1026943873765376072) (lf 51132727140427) (lf 51132727140427)) (node (lf 7584211051) (lf 855765302456254476) (lf 7584211051) (lf 7584211051)) (lf 3391869))))) (node (node (node (node (node (lf 155653) (lf 3539325) (lf 155653) (lf 155653)) (node (lf 126456052433063) (lf 1026906484061798428) (lf 126456052433063) (lf 126456052433063)) (node (lf 59928551710733) (lf 8486529204579442917448) (lf 59928551710733) (lf 59928551710733)) (node (lf 61030076833871) (lf 6493947545257412608012) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 95118293049477) (lf 1080963975456096310) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452267) (lf 8855419034664868462636) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400518164) (lf 1117015867252473942) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577781943) (lf 12752191520) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408787) (lf 131950724382796) (lf 14295408787) (lf 14295408787)) (node (lf 12953526455) (lf 1116992771199942710) (lf 12953526455) (lf 12953526455)) (node (lf 122610379350171) (lf 1130494775330652172) (lf 122610379350171) (lf 122610379350171)) (lf 3277077)) (node (node (lf 85837127663781805736280076) (lf 774704901707366428) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125907571876035) (lf 7896161332227578953792) (lf 125907571876035) (lf 125907571876035)) (node (lf 130307497435301) (lf 138001461329958) (lf 130307497435301) (lf 130307497435301)) (lf 3244369))) (node (node (node (lf 1335443) (lf 864776894657298443) (lf 1335443) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 900814488306401324) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1712335) (lf 1035945568885194828) (lf 1712335) (lf 1712335)) (node (lf 13577312605488510795824) (lf 8781415867995595816972) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1433745) (lf 131948912001035) (lf 1433745) (lf 1433745)) (node (lf 132504104607917) (lf 864791188308705334) (lf 132504104607917) (lf 132504104607917)) (node (lf 14564384979) (lf 9150612001129799385178) (lf 14564384979) (lf 14564384979)) (node (lf 2056429) (lf 999900283486847014) (lf 2056429) (lf 2056429))) (node (node (lf 10671546515) (lf 1035945568885194763) (lf 10671546515) (lf 10671546515)) (node (lf 1414162721943142426) (lf 1117002666804314170) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101305051) (lf 138001461182484) (lf 15101305051) (lf 15101305051)) (lf 3277089)) (node (node (lf 6375596055) (lf 123155771768860) (lf 6375596055) (lf 6375596055)) (node (lf 15503909065) (lf 981890278997311552) (lf 15503909065) (lf 15503909065)) (node (lf 6913040457) (lf 1130514568956166192) (lf 6913040457) (lf 6913040457)) (lf 3359067))) (node (node (node (lf 11074084997) (lf 1116978477548142599) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238059478307651620) (lf 900814488574951468) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12396716465226405969936) (lf 1080990361923141708) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 958515) (lf 882809990501924884) (lf 958515) (lf 958515))) (node (node (lf 5435957257) (lf 1026926277485690944) (lf 5435957257) (lf 5435957257)) (node (lf 12282388643) (lf 7896107283534492270646) (lf 12282388643) (lf 12282388643)) (node (lf 1549287205854937160) (lf 8855473108646722584676) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 17248821441) (lf 972878686393663536) (lf 17248821441) (lf 17248821441))) (node (node (lf 14563844233) (lf 1117012562409111563) (lf 14563844233) (lf 14563844233)) (node (lf 175926223011888) (lf 1117012562409111610) (lf 175926223011888) (lf 175926223011888)) (node (lf 1008928926708973774) (lf 1130493676758532122) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3408183)) (node (node (lf 2885984291) (lf 1008916278163341340) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852041) (lf 954873077803089992) (lf 48933703852041) (lf 48933703852041)) (node (lf 925769) (lf 1130517869235929162) (lf 925769) (lf 925769)) (lf 3359083))) (node (node (node (lf 1138699) (lf 94567328989228) (lf 1138699) (lf 1138699)) (node (lf 1062946280693907596) (lf 1080958476085723180) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107619411) (lf 1080987070099226708) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 828755800259641370) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 1035937874786959432) (lf 10403094675) (lf 10403094675)) (node (lf 11437512780695877238806) (lf 8412679167994082541622) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14564368585) (lf 1130493675550572552) (lf 14564368585) (lf 14564368585)) (node (lf 3260681) (lf 936856487383924804) (lf 3260681) (lf 3260681))) (node (node (lf 87421711769747) (lf 1080989264223535204) (lf 87421711769747) (lf 87421711769747)) (node (lf 1663171) (lf 900825483691229248) (lf 1663171) (lf 1663171)) (node (lf 1153045214430691536) (lf 138002265882656) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3195205)) (node (node (lf 15369281699) (lf 954848890023739420) (lf 15369281699) (lf 15369281699)) (node (lf 58829979623499) (lf 1008923977697640520) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742765) (lf 828759097586614280) (lf 7315742765) (lf 7315742765)) (lf 3539315)))) (node (node (node (node (lf 155659) (lf 3441023) (lf 155659) (lf 155659)) (node (lf 319525) (lf 8855473069064303984668) (lf 319525) (lf 319525)) (node (lf 100344827885064449117683724) (lf 8855473093253559795784) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507192058031) (lf 7969687071156861091852) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 774704907479523466) (lf 105562444922938) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1450033) (lf 123156845903916) (lf 1450033) (lf 1450033)) (node (lf 119311307415701) (lf 8855473100950141190230) (lf 119311307415701) (lf 119311307415701)) (node (lf 1693419988264583256) (lf 828753601907441700) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1286293) (lf 1026937269984591883) (lf 1286293) (lf 1286293)) (node (lf 136902151184567) (lf 123158187737146) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029675210) (lf 101164465954828) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3277079)) (node (node (lf 121506572181645) (lf 8043555121041219354652) (lf 121506572181645) (lf 121506572181645)) (node (lf 125907571875973) (lf 954868681233039424) (lf 125907571875973) (lf 125907571875973)) (node (lf 1062975421309026468) (lf 1130525563401519142) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3375445))) (node (node (node (lf 1089541) (lf 954848892238331932) (lf 1089541) (lf 1089541)) (node (lf 783720904639398026) (lf 1026915279751823404) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972619) (lf 1080983764853276748) (lf 14966972619) (lf 14966972619)) (node (lf 132507191877809) (lf 909828289194442764) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1695883) (lf 900825487919087680) (lf 1695883) (lf 1695883)) (node (lf 1080969475564880044) (lf 1026920777309962294) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14564384919) (lf 1080983764853407834) (lf 14564384919) (lf 14564384919)) (node (lf 1941725) (lf 828759099868315690) (lf 1941725) (lf 1941725))) (node (node (lf 14429708439) (lf 1117010363385823243) (lf 14429708439) (lf 14429708439)) (node (lf 4362575917) (lf 136347495530554) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 137998775877654) (lf 15101304989) (lf 15101304989)) (lf 3309863)) (node (node (lf 12819095703) (lf 1116978477548388380) (lf 12819095703) (lf 12819095703)) (node (lf 126457663258818) (lf 1035951072483262528) (lf 126457663258818) (lf 126457663258818)) (node (lf 925799) (lf 138002266783818) (lf 925799) (lf 925799)) (lf 3490139))) (node (node (node (lf 13221601413) (lf 94567328596012) (lf 13221601413) (lf 13221601413)) (node (lf 90673421238059478307602444) (lf 8412616112101741101100) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 132506252353737) (lf 1117024657037197388) (lf 132506252353737) (lf 132506252353737)) (node (lf 811091) (lf 828753600967917590) (lf 811091) (lf 811091))) (node (node (lf 9731940489) (lf 105562445267008) (lf 9731940489) (lf 9731940489)) (node (lf 12416491669) (lf 900819988146356278) (lf 12416491669) (lf 12416491669)) (node (lf 136903762043093) (lf 9150666049822886068324) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227907) (lf 8191291214212866113584) (lf 3227907) (lf 3227907))) (node (node (lf 118757323341960) (lf 126458870415371) (lf 118757323341960) (lf 118757323341960)) (node (lf 1153027620231119024) (lf 131956428636218) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1008928926440472734) (lf 138001058578458) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3391803)) (node (node (lf 11476967587) (lf 8855337961075482624028) (lf 11476967587) (lf 11476967587)) (node (lf 14564270277) (lf 1026930672914759752) (lf 14564270277) (lf 14564270277)) (node (lf 59930564976683) (lf 1130534362313244752) (lf 59930564976683) (lf 59930564976683)) (lf 3506539))) (node (node (node (lf 614411) (lf 864791188308672523) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 954857686116761644) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 8855473099850629562452) (lf 14295916691) (lf 14295916691)) (node (lf 958549) (lf 104465953931290) (lf 958549) (lf 958549))) (node (node (lf 12013723795) (lf 1117002666804314123) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091735) (lf 8412697182392592056374) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711950553) (lf 138001058430984) (lf 16711950553) (lf 16711950553)) (node (lf 3244301) (lf 1071975471321563224) (lf 3244301) (lf 3244301))) (node (node (lf 8043492070650799079562) (lf 126453166194790) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235375299) (lf 1008916280579260480) (lf 15235375299) (lf 15235375299)) (node (lf 15504023779) (lf 1130494776941264932) (lf 15504023779) (lf 15504023779)) (lf 3162443)) (node (node (lf 15369281669) (lf 1008923974744850460) (lf 15369281669) (lf 15369281669)) (node (lf 99740291233317385855918090) (lf 8855401035659521736776) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315693645) (lf 936849886690279432) (lf 7315693645) (lf 7315693645)) (lf 3424633)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85771235328007) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 401445) (lf 9150666010240467468316) (lf 401445) (lf 401445)) (node (lf 1695823) (lf 9150666034429723279432) (lf 1695823) (lf 1695823)) (node (lf 131957436039342) (lf 7453223273088327909388) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 385041) (lf 117657073008698) (lf 385041) (lf 385041)) (node (lf 7583703085) (lf 1026915280154820652) (lf 7583703085) (lf 7583703085)) (node (lf 972894631594852500) (lf 9150666042126304673878) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 136905708208312) (lf 104465954013220) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1745045) (lf 116557561544788) (lf 1745045) (lf 1745045)) (node (lf 2039993) (lf 1116998268757737530) (lf 2039993) (lf 2039993)) (node (lf 9224371956382669815962) (lf 1130514566540247052) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244315)) (node (node (lf 990878240020267148) (lf 9150359765465805717532) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1026930679425286276) (lf 8412679173491640680512) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911075) (lf 1130514568553513002) (lf 16040911075) (lf 16040911075)) (lf 3490133))) (node (node (node (lf 4630585349) (lf 123155771523083) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 7379562415175108132908) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 15033253964) (lf 16040845519) (lf 16040845519)) (node (lf 1153054011731837104) (lf 1071961174314958860) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 927837191354318986) (lf 954868683447631936) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1080969475564863632) (lf 7822284278442500816950) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14967038103) (lf 1080989269927788644) (lf 14967038103) (lf 14967038103)) (node (lf 25636552814) (lf 909828291207708714) (lf 25636552814) (lf 25636552814))) (node (node (lf 963870386419851410) (lf 1026940568519524363) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 106115691372703) (lf 123159664312378) (lf 106115691372703) (lf 106115691372703)) (node (lf 6376087639) (lf 1130500273559961622) (lf 6376087639) (lf 6376087639)) (lf 3260715)) (node (node (lf 35736342749213) (lf 8412580074508629049372) (lf 35736342749213) (lf 35736342749213)) (node (lf 1646665) (lf 1026926275271098432) (lf 1646665) (lf 1646665)) (node (lf 8121098341) (lf 138001864179780) (lf 8121098341) (lf 8121098341)) (lf 3277151))) (node (node (node (lf 73735) (lf 954857688331354156) (lf 73735) (lf 73735)) (node (lf 95119232770189) (lf 9150485875051465343020) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080987069898670280) (lf 9150548947436481200212) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2023651) (lf 909831588400414742) (lf 2023651) (lf 2023651))) (node (node (lf 14026940553) (lf 1116998270033264704) (lf 14026940553) (lf 14026940553)) (node (lf 11946721428) (lf 1026920777310109750) (lf 11946721428) (lf 11946721428)) (node (lf 15101272279) (lf 1117024657037197418) (lf 15101272279) (lf 15101272279)) (node (lf 3318163) (lf 114361961480272) (lf 3318163) (lf 3318163))) (node (node (lf 118759605043336) (lf 131956428857456) (lf 118759605043336) (lf 118759605043336)) (node (lf 1597507) (lf 1080989262411497530) (lf 1597507) (lf 1597507)) (node (lf 141302345490641) (lf 1130517866014703642) (lf 141302345490641) (lf 141302345490641)) (lf 3522875)) (node (node (lf 12013854883) (lf 1026906483658948636) (lf 12013854883) (lf 12013854883)) (node (lf 14564270217) (lf 1117002666804346952) (lf 14564270217) (lf 14564270217)) (node (lf 13355938164705535475754) (lf 6493884492663606050824) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3342703))) (node (node (node (lf 1663115) (lf 954863185889493046) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 1008923975818592300) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 9150666041026793046100) (lf 14698569923) (lf 14698569923)) (node (lf 8121147447) (lf 882809990904578074) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 119856096297036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 1035951071812173878) (lf 105015642742935) (lf 105015642742935)) (node (lf 51133398212635) (lf 1130522262853320712) (lf 51133398212635) (lf 51133398212635)) (lf 3211535)) (node (node (lf 1286173) (lf 1117019160754192486) (lf 1286173) (lf 1286173)) (node (lf 55530505183301) (lf 8855337980866691924032) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007331) (lf 138001461313572) (lf 15504007331) (lf 15504007331)) (lf 3293515)) (node (node (lf 3691372583) (lf 8412697168098940895260) (lf 3691372583) (lf 3691372583)) (node (lf 119860392116362) (lf 8486484168583169130568) (lf 119860392116362) (lf 119860392116362)) (node (lf 16175177901) (lf 7969876220142187741192) (lf 16175177901) (lf 16175177901)) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 819740897712504843) (lf 1597573) (lf 1597573)) (node (lf 58827026571307) (lf 819749695282135084) (lf 58827026571307) (lf 58827026571307)) (node (lf 6375989323) (lf 1026937269984591948) (lf 6375989323) (lf 6375989323)) (node (lf 7584211025) (lf 828755799320117260) (lf 7584211025) (lf 7584211025))) (node (node (lf 647215) (lf 126450682773515) (lf 647215) (lf 647215)) (node (lf 106114751783085) (lf 9150620983040286703660) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106587159) (lf 1080987070501879898) (lf 48934106587159) (lf 48934106587159)) (node (lf 892989) (lf 882806693175001126) (lf 892989) (lf 892989))) (node (node (lf 1237015) (lf 1117009265149542484) (lf 1237015) (lf 1237015)) (node (lf 1414163272303001642) (lf 123158724673594) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 6241869853) (lf 1130488178797658132) (lf 6241869853) (lf 6241869853)) (lf 3522845)) (node (node (lf 2214846487) (lf 9150404801462079504412) (lf 2214846487) (lf 2214846487)) (node (lf 14430052547) (lf 9150548936441364922432) (lf 14430052547) (lf 14430052547)) (node (lf 16577781927) (lf 101166881873968) (lf 16577781927) (lf 16577781927)) (lf 3178841))) (node (node (node (lf 4630683653) (lf 85769020735499) (lf 4630683653) (lf 4630683653)) (node (lf 24741897609229) (lf 8412580083304722071596) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396576851988690042896) (lf 125351439925324) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1153054011597390000) (lf 101165002129428) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 3288473613) (lf 981890281211904064) (lf 3288473613) (lf 3288473613)) (node (lf 3959840787) (lf 864791191127326774) (lf 3959840787) (lf 3959840787)) (node (lf 48934106603593) (lf 131956428636266) (lf 48934106603593) (lf 48934106603593)) (node (lf 17249018081) (lf 104465954111536) (lf 17249018081) (lf 17249018081))) (node (node (lf 12416376969) (lf 119853881704459) (lf 12416376969) (lf 12416376969)) (node (lf 105565935485086) (lf 123159932780602) (lf 105565935485086) (lf 105565935485086)) (node (lf 123710025195735) (lf 1130517865746268182) (lf 123710025195735) (lf 123710025195735)) (lf 3391789)) (node (node (lf 1297071879269629980) (lf 900805692481929244) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 5973286981) (lf 8855473088855513284672) (lf 5973286981) (lf 5973286981)) (node (lf 991333) (lf 138003206357080) (lf 991333) (lf 991333)) (lf 3375461))) (node (node (node (lf 9740205138888510980100) (lf 123156846174252) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130304007577765) (lf 123156845658156) (lf 130304007577765) (lf 130304007577765)) (node (lf 1080987069898621072) (lf 9150566961834990714964) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2056403) (lf 101165404782618) (lf 2056403) (lf 2056403))) (node (node (lf 1543675923) (lf 981894679258415176) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 8412670160794827784246) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622493385) (lf 1130480481410842632) (lf 123709622493385) (lf 123709622493385)) (node (lf 3383707) (lf 936856486981271620) (lf 3383707) (lf 3383707))) (node (node (lf 50031738724379) (lf 1035953265466703883) (lf 50031738724379) (lf 50031738724379)) (node (lf 1614019) (lf 1117019159478976570) (lf 1614019) (lf 1614019)) (node (lf 1013431976714764496) (lf 138000118136864) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3440961)) (node (node (lf 1351717) (lf 7896161312436369653788) (lf 1351717) (lf 1351717)) (node (lf 972891882211803272) (lf 8486457146985404858440) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1941613) (lf 8781388844198808289288) (lf 1941613) (lf 1941613)) (lf 3359091))) (node (node (node (lf 81000833945388945089052676) (lf 123157517262902) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819243183) (lf 1008926174841880620) (lf 12819243183) (lf 12819243183)) (node (lf 48933972254741) (lf 1026943874704900182) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130791) (lf 1071961175254482970) (lf 16712130791) (lf 16712130791))) (node (node (lf 1243008891726479364) (lf 125353654517836) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 9076653869361651925158) (lf 9150611981338590085174) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765570287955625000986) (lf 1130485979237498892) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3326223)) (node (node (lf 15944730714125) (lf 136347495776267) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926090784102505085681668) (lf 123158187835456) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693637) (lf 1130496976098770982) (lf 7315693637) (lf 7315693637)) (lf 3457357)) (node (node (lf 127005875364007) (lf 9150566931048665137180) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928820162635) (lf 1035951073020133448) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129856929839) (lf 5682272791614206427148) (lf 62129856929839) (lf 62129856929839)) (lf 3416479))))) (node (node (node (node (node (lf 286725) (lf 3359103) (lf 286725) (lf 286725)) (node (lf 1035927981531652258) (lf 8855464061865049227292) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 51132727140421) (lf 1026930673317609544) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449960527) (lf 828747003226963980) (lf 7449960527) (lf 7449960527))) (node (node (lf 6346382602072256233604) (lf 1116992771199516683) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819226791) (lf 9150566939844758159404) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530437) (lf 8486529212276024311894) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577650871) (lf 111063425695776) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537312403) (lf 136347495530507) (lf 10537312403) (lf 10537312403)) (node (lf 1515703) (lf 9150666024534118629430) (lf 1515703) (lf 1515703)) (node (lf 122610245066907) (lf 1130496974353940492) (lf 122610245066907) (lf 122610245066907)) (lf 3162391)) (node (node (lf 85837127663780156267462668) (lf 7084324429206577840156) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 125908377182403) (lf 8043735284817523802176) (lf 125908377182403) (lf 125908377182403)) (node (lf 129757741859012) (lf 1130514568285077542) (lf 129757741859012) (lf 129757741859012)) (lf 3260753))) (node (node (node (lf 1597587) (lf 864776899690758172) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 954857684640153644) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966989007) (lf 1117010363385823308) (lf 14966989007) (lf 14966989007)) (node (lf 132507192107217) (lf 828759097855049740) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1695889) (lf 131950724382778) (lf 1695889) (lf 1695889)) (node (lf 132503030833297) (lf 900819985864540214) (lf 132503030833297) (lf 132503030833297)) (node (lf 14967054551) (lf 1035947768177016922) (lf 14967054551) (lf 14967054551)) (node (lf 2056413) (lf 1071957877524906022) (lf 2056413) (lf 2056413))) (node (node (lf 12282159251) (lf 117654858416139) (lf 12282159251) (lf 12282159251)) (node (lf 4362575931) (lf 15033008186) (lf 4362575931) (lf 4362575931)) (node (lf 14832853205) (lf 1130514567077117972) (lf 14832853205) (lf 14832853205)) (lf 3326241)) (node (node (lf 10671579287) (lf 1026906483658801180) (lf 10671579287) (lf 10671579287)) (node (lf 15503909059) (lf 8855419045659984740416) (lf 15503909059) (lf 15503909059)) (node (lf 843877) (lf 1130525564072607792) (lf 843877) (lf 843877)) (lf 3391835))) (node (node (node (lf 13221568645) (lf 1116978477548142603) (lf 13221568645) (lf 13221568645)) (node (lf 90673421184014633310388236) (lf 7822320301741961707564) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 123709085573321) (lf 1117019159478976588) (lf 123709085573321) (lf 123709085573321)) (node (lf 974947) (lf 909831588266197012) (lf 974947) (lf 974947))) (node (node (lf 3288604689) (lf 1035933474257109003) (lf 3288604689) (lf 3288604689)) (node (lf 12282388627) (lf 8043681236124437119030) (lf 12282388627) (lf 12282388627)) (node (lf 1549304248486510664) (lf 9150621013826612281444) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 1157561459784024256) (lf 1071957878195994672) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 14564139157) (lf 1117012563684425818) (lf 14564139157) (lf 14564139157)) (node (lf 175926223011872) (lf 125359358771258) (lf 175926223011872) (lf 175926223011872)) (node (lf 8265145767599913156766) (lf 1130494776270176282) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3424567)) (node (node (lf 2886000675) (lf 8412616103305648078876) (lf 2886000675) (lf 2886000675)) (node (lf 5436416009) (lf 963880277192048712) (lf 5436416009) (lf 5436416009)) (node (lf 991305) (lf 1130525565817438282) (lf 991305) (lf 991305)) (lf 3391851))) (node (node (node (lf 106507) (lf 1080958477897957420) (lf 106507) (lf 106507)) (node (lf 1062944631225090188) (lf 1116987273641558060) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430150867) (lf 1117015867118256212) (lf 14430150867) (lf 14430150867)) (node (lf 1126035161941164210) (lf 855777398023864346) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 12013707411) (lf 109958276907019) (lf 12013707411) (lf 12013707411)) (node (lf 1396180759362191382) (lf 8486466144289054965814) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 16711885013) (lf 1130494775062216712) (lf 16711885013) (lf 16711885013)) (node (lf 3326217) (lf 1071967774740168778) (lf 3326217) (lf 3326217))) (node (node (lf 120407194837147) (lf 1117018059967332363) (lf 120407194837147) (lf 120407194837147)) (node (lf 1728707) (lf 7822320312737077985344) (lf 1728707) (lf 1728707)) (node (lf 6913040483) (lf 138002668584992) (lf 6913040483) (lf 6913040483)) (lf 3227973)) (node (node (lf 11611185285) (lf 8855392004271011168284) (lf 11611185285) (lf 11611185285)) (node (lf 58829979639883) (lf 8412679177889687191624) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584194661) (lf 8781442887394336833544) (lf 7584194661) (lf 7584194661)) (lf 3252619)))) (node (node (node (node (lf 548875) (lf 3473791) (lf 548875) (lf 548875)) (node (lf 3288653833) (lf 9150620974244193681436) (lf 3288653833) (lf 3288653833)) (node (lf 100344827939109294114947084) (lf 9150620998433449492552) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131957436235982) (lf 101164465258508) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 774704907278172292) (lf 5100748811) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4362477615) (lf 1080987067414872108) (lf 4362477615) (lf 4362477615)) (node (lf 121510330671253) (lf 9150621006130030886998) (lf 121510330671253) (lf 121510330671253)) (node (lf 140754200477912) (lf 8781397866791225835556) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 14295474325) (lf 1026937272601968724) (lf 14295474325) (lf 14295474325)) (node (lf 16711622839) (lf 1026926274868150330) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675162) (lf 138001058463756) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326231)) (node (node (lf 86321998758028) (lf 8412490002516081475612) (lf 86321998758028) (lf 86321998758028)) (node (lf 125908377182341) (lf 8855392024062220468288) (lf 125908377182341) (lf 125908377182341)) (node (lf 129757741613220) (lf 1130500274902138922) (lf 129757741613220) (lf 129757741613220)) (lf 3391829))) (node (node (node (lf 872488965) (lf 963856087935844363) (lf 872488965) (lf 872488965)) (node (lf 95669055742090) (lf 94565114003500) (lf 95669055742090) (lf 95669055742090)) (node (lf 16040714443) (lf 1117012562409111628) (lf 16040714443) (lf 16040714443)) (node (lf 132507057660081) (lf 1071957875780075532) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1433759) (lf 105558217064459) (lf 1433759) (lf 1433759)) (node (lf 1080961229026328720) (lf 100062672142390) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14967038163) (lf 1117012562409242714) (lf 14967038163) (lf 14967038163)) (node (lf 140754267504860) (lf 855780697632538666) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 14429905047) (lf 1117010364661170262) (lf 14429905047) (lf 14429905047)) (node (lf 4362575901) (lf 123159530078266) (lf 4362575901) (lf 4362575901)) (node (lf 14832803997) (lf 1130493676490096662) (lf 14832803997) (lf 14832803997)) (lf 3162411)) (node (node (lf 14966579351) (lf 7379562406379015110684) (lf 14966579351) (lf 14966579351)) (node (lf 126458200129730) (lf 123158188081216) (lf 126458200129730) (lf 126458200129730)) (node (lf 8121016393) (lf 138002669437008) (lf 8121016393) (lf 8121016393)) (lf 3539291))) (node (node (node (lf 11074183301) (lf 864785690750451723) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 8486403088396713525292) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085524113) (lf 1008923978502946900) (lf 123709085524113) (lf 123709085524113)) (node (lf 679987) (lf 855780696290361366) (lf 679987) (lf 679987))) (node (node (lf 11879456909) (lf 1080969471201902603) (lf 11879456909) (lf 11879456909)) (node (lf 12349489316) (lf 8855337975369133785142) (lf 12349489316) (lf 12349489316)) (node (lf 14564384981) (lf 1080990361923174502) (lf 14564384981) (lf 14564384981)) (node (lf 3252619) (lf 8781623053369664536624) (lf 3252619) (lf 3252619))) (node (node (lf 118759605059732) (lf 15033253899) (lf 118759605059732) (lf 118759605059732)) (node (lf 140750441922744) (lf 136354475212858) (lf 140750441922744) (lf 140750441922744)) (node (lf 1004422578034032798) (lf 138001461231642) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3440955)) (node (node (lf 12013838499) (lf 9150485866255372320796) (lf 12013838499) (lf 12013838499)) (node (lf 13490495625) (lf 1035937872303718472) (lf 13490495625) (lf 13490495625)) (node (lf 61030076604459) (lf 1130525566756962392) (lf 61030076604459) (lf 61030076604459)) (lf 3539307))) (node (node (node (lf 1155211) (lf 864791193341919286) (lf 1155211) (lf 1155211)) (node (lf 3288719399) (lf 8855392013067104190508) (lf 3288719399) (lf 3288719399)) (node (lf 14698602707) (lf 9150621005030519259220) (lf 14698602707) (lf 14698602707)) (node (lf 2023543) (lf 909828290133966874) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 1117002668079775816) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 981884781439172662) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885001) (lf 138001461084168) (lf 16711885001) (lf 16711885001)) (node (lf 3260685) (lf 7969930296323065118788) (lf 3260685) (lf 3260685))) (node (node (lf 981871590655615114) (lf 1080990361923141643) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1613893) (lf 8412616123096857378880) (lf 1613893) (lf 1613893)) (node (lf 15369789635) (lf 1130496975964553252) (lf 15369789635) (lf 15369789635)) (lf 3195211)) (node (node (lf 1026915284114751620) (lf 8486466129995403804700) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 9150548940839411433544) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315693613) (lf 972878683709308936) (lf 7315693613) (lf 7315693613)) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 100064886702087) (lf 1138821) (lf 1138821)) (node (lf 303113) (lf 819749694074175532) (lf 303113) (lf 303113)) (node (lf 5436465227) (lf 963886874261880908) (lf 5436465227) (lf 5436465227)) (node (lf 1080995317645164718) (lf 6494001588452941152268) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 385031) (lf 119856096297018) (lf 385031) (lf 385031)) (node (lf 62126769446957) (lf 9150611975841031946284) (lf 62126769446957) (lf 62126769446957)) (node (lf 990909030104334484) (lf 1026943874973335642) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140754200232120) (lf 828755801064947750) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 10537312389) (lf 1080980466318344203) (lf 10537312389) (lf 10537312389)) (node (lf 16711688377) (lf 109956263641146) (lf 16711688377) (lf 16711688377)) (node (lf 1810525) (lf 1130517865075179532) (lf 1810525) (lf 1810525)) (lf 3277083)) (node (node (lf 120956816359564) (lf 7379517370382741323804) (lf 120956816359564) (lf 120956816359564)) (node (lf 8412670170696942895236) (lf 8486466149786613104704) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007335) (lf 1130517867088445482) (lf 15504007335) (lf 15504007335)) (lf 3359063))) (node (node (node (lf 1409392645) (lf 123155772432412) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131685) (lf 864785691555921964) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 131956428636236) (lf 1712209) (lf 1712209)) (node (lf 1085498367919390896) (lf 828747003763834900) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1187857) (lf 963875879145439243) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 7896071254737473241142) (lf 1466419) (lf 1466419)) (node (lf 16577650839) (lf 1117018066946818148) (lf 16577650839) (lf 16577650839)) (node (lf 25636552798) (lf 936849888971980842) (lf 25636552798) (lf 25636552798))) (node (node (lf 10134659209) (lf 1026940571136852058) (lf 10134659209) (lf 10134659209)) (node (lf 864796144030826654) (lf 1035945568885194810) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6376087631) (lf 138001058545686) (lf 6376087631) (lf 6376087631)) (lf 3309867)) (node (node (lf 35736342732817) (lf 864776897476165660) (lf 35736342732817) (lf 35736342732817)) (node (lf 48933703852101) (lf 8855464081656258527296) (lf 48933703852101) (lf 48933703852101)) (node (lf 7584129097) (lf 111063426048074) (lf 7584129097) (lf 7584129097)) (lf 3318163))) (node (node (node (lf 188423) (lf 963864887586111532) (lf 188423) (lf 188423)) (node (lf 130303739125925) (lf 954857684640301100) (lf 130303739125925) (lf 130303739125925)) (node (lf 1008921229322158224) (lf 1008926177526235220) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023635) (lf 936853186164686870) (lf 2023635) (lf 2023635))) (node (node (lf 14027202705) (lf 954873077803057163) (lf 14027202705) (lf 14027202705)) (node (lf 12349374612) (lf 1080963973643862070) (lf 12349374612) (lf 12349374612)) (node (lf 136903762043081) (lf 137997837049864) (lf 136903762043081) (lf 136903762043081)) (node (lf 3350935) (lf 118760007991384) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 136354475212807) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 1117018059967332410) (lf 5033730115) (lf 5033730115)) (node (lf 123709890961617) (lf 1130534358689366042) (lf 123709890961617) (lf 123709890961617)) (lf 3350935)) (node (node (lf 15235080355) (lf 85769021128732) (lf 15235080355) (lf 15235080355)) (node (lf 114912455598217) (lf 8043735289215570313288) (lf 114912455598217) (lf 114912455598217)) (node (lf 13355938164705535279146) (lf 6125057697579801018376) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3375473))) (node (node (node (lf 1155085) (lf 963870385144250422) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 8486466138791496826924) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 8486484176279750525014) (lf 14698569875) (lf 14698569875)) (node (lf 974951) (lf 909831588668850202) (lf 974951) (lf 974951))) (node (node (lf 1220629) (lf 15033008139) (lf 1220629) (lf 1220629)) (node (lf 135802505322663) (lf 1117015865104990262) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232909905947) (lf 1130525561388253192) (lf 52232909905947) (lf 52232909905947)) (lf 3244303)) (node (node (lf 18143888236565) (lf 131948912394251) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042054213) (lf 9150485886046581620800) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 1130514568150859812) (lf 1876069) (lf 1876069)) (lf 3375437)) (node (node (lf 6912663591) (lf 8486484144393913319452) (lf 6912663591) (lf 6912663591)) (node (lf 981897982089117834) (lf 8855419050058031251528) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906676909) (lf 7969930263337716285448) (lf 15906676909) (lf 15906676909)) (lf 3219847)))) (node (node (node (node (lf 1204363) (lf 819740903416971292) (lf 1204363) (lf 1204363)) (node (lf 32438613270563) (lf 8412535047308448284716) (lf 32438613270563) (lf 32438613270563)) (node (lf 7449731147) (lf 116555346772044) (lf 7449731147) (lf 7449731147)) (node (lf 7584210993) (lf 855777397084340236) (lf 7584210993) (lf 7584210993))) (node (node (lf 81605370723245044590002182) (lf 126453166161978) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132503030849709) (lf 1080958476085968940) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232775720983) (lf 1117015867520909402) (lf 52232775720983) (lf 52232775720983)) (node (lf 761917) (lf 909828290939273254) (lf 761917) (lf 761917))) (node (node (lf 10256632915856606773254) (lf 123159664312331) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1414163272303001626) (lf 1026930672914726970) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 6241820749) (lf 137998641659924) (lf 6241820749) (lf 6241820749)) (lf 3178785)) (node (node (lf 6375612447) (lf 864776894657544220) (lf 6375612447) (lf 6375612447)) (node (lf 15503794371) (lf 1008926176184057920) (lf 15503794371) (lf 15503794371)) (node (lf 1108016365720846502) (lf 138001058758704) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3227993))) (node (node (node (lf 4630814725) (lf 85771235967004) (lf 4630814725) (lf 4630814725)) (node (lf 59926403964941) (lf 864785693569187884) (lf 59926403964941) (lf 59926403964941)) (node (lf 101553901283135817486237712) (lf 1080989262411497548) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974965) (lf 104463537012756) (lf 974965) (lf 974965))) (node (node (lf 5435957261) (lf 123158187737099) (lf 5435957261) (lf 5435957261)) (node (lf 1499315) (lf 9150449851752004452406) (lf 1499315) (lf 1499315)) (node (lf 66526426882133) (lf 136354475212906) (lf 66526426882133) (lf 66526426882133)) (node (lf 17249018049) (lf 882806693846089776) (lf 17249018049) (lf 17249018049))) (node (node (lf 14563860617) (lf 119856096428122) (lf 14563860617) (lf 14563860617)) (node (lf 864796144030826654) (lf 1026940568519524410) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025195679) (lf 1130525562327777302) (lf 123710025195679) (lf 123710025195679)) (lf 3457325)) (node (node (lf 1297071879269629968) (lf 7822320292945868685340) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 48933166948361) (lf 9150620994035402981440) (lf 48933166948361) (lf 48933166948361)) (node (lf 827465) (lf 138003609010270) (lf 827465) (lf 827465)) (lf 3424613))) (node (node (node (lf 13490004101) (lf 1026915282369413164) (lf 13490004101) (lf 13490004101)) (node (lf 130303739076749) (lf 1026915279751970860) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 1026943874570682452) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 104463939665946) (lf 2056371) (lf 2056371))) (node (node (lf 1812111379) (lf 123158724673543) (lf 1812111379) (lf 1812111379)) (node (lf 1396146124410372118) (lf 8855392018564662329398) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 136904298930389) (lf 1130485978969063432) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178761) (lf 972891881070067792) (lf 3178761) (lf 3178761))) (node (node (lf 50031738740763) (lf 125351439925259) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624713411) (lf 131948912394298) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214564942040) (lf 138000520839200) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3473729)) (node (node (lf 6778363941) (lf 8043735265026314502172) (lf 6778363941) (lf 6778363941)) (node (lf 1663051) (lf 954873079279550536) (lf 1663051) (lf 1663051)) (node (lf 7584194667) (lf 6494001586253917896712) (lf 7584194667) (lf 7584194667)) (lf 3391859))) (node (node (node (lf 81000834017446539126980612) (lf 1026920779927552054) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040468655) (lf 8412697176895033917484) (lf 16040468655) (lf 16040468655)) (node (lf 102762974726248130400632900) (lf 1035951073959657558) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130775) (lf 101166210138144) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182981046450943836164) (lf 126450682920971) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653869361651925142) (lf 8855473083357955145782) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287955624935450) (lf 1130488178260787212) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3178773)) (node (node (lf 18143888187405) (lf 136348770959466) (lf 18143888187405) (lf 18143888187405)) (node (lf 97926681079912863791333380) (lf 105560230428736) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 1130500274633703462) (lf 6778560549) (lf 6778560549)) (lf 3490125)) (node (node (lf 100067236438178) (lf 1026943870812586012) (lf 100067236438178) (lf 100067236438178)) (node (lf 44535388921869) (lf 123158724952136) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211047) (lf 6051225687487578062860) (lf 7584211047) (lf 7584211047)) (lf 3441021))))))
set_option maxRecDepth 524288 in
private def p31762 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xce2809cd65033a34ea804d0090681340e6818d2b033634b2808c1991aba066c0ce8d490e2e34ca7dcc11f01c2037468e46d3844e027c36987308e5f1fd43974d6f860e3ee211bcd6f046e341a804c30506793f6634c8f531b2935be12082391add3f263918d218fce1b8a367c6991ea633c2364cdb304e21b2c80886cf1fb21b240d6871705da351c19c8d5b0686066c09e813919ce348402a81771f911b263658fd90d9e34c4364819d1ab53f66032806900d6351c6be81a91fb11b3e0638d5a8d931b2c69880571b664044138809f0de61bdc36486cf0e3e1c2c6ad900900ae047c16c8339068606fa808c699083e403e7a98d86a013036c0709008a01b032c04f500b90121d2a804cfbb1a8d401e0588340a00b1a64801c07507e5400606380c319c5340e0ce81a11a8508de11b8d029fff1fdc3754f118ca21a8478887dc9ffb3fe435b4ffb8cd23e1c7fcc6a11e22201a7fbcd711b95021e02580869ae310c46b84ff5833605e404f807d0de61fd43744ff38bf62d627f8c6a70082010c0ca4a9b8bf62a6a7f3c4231fcd1b5e04f86d70df93fbe37b809e9fcf01bc7f0c69907e53f76351865f0ca60c041a983389ae31a646b84fd99f1a0a0c7ebc02504653eb614182329ae312d42a74a838d32107c7a98da48e2f01c47d646cb95061c5c7d98db30d9636446d98a830d960a1c351806b1ae20d4c19c833d05b20bd40cc81b103523f826b8cdb315061b2c6cf4d0b80ea108c05a46cb8e2e3ecc14386a70d320bac1a081ff015202c40cc81b1035200a40e181cb03260fdc7eb86cb1abe352c6858d711b1e369c6d2817909f208f44c646cb80ae3f947ec8fdd0d9608dc11c8d029fbb09c46b28d151aa6371c063817908423f8a7ecc6a703261a646838d6f1a9235746ca8d99048205e427c898c9faf06b40548fb31fba34ca541c2871fb2072c54182871b661a8c7f38199036206b40d4835306720b647eb4fed9fd2027a7f5c7e70e153f5e0378fd71fca367c7f0c2711a6e35846a6805701c2031c08f8fe11fd31c2c3f386f69fcf0a1c3518f949fcb01a40358d489fb71fd43834fd99fb20a1c32f8fdb03fd3f8e02b8fc09f57027c7d586de9fc334dc6d880570842027a7efc28715070bac0ff46cb84ea01ac34c841f0b9e2a0c11387310d961bd404f80c71a8613e46b44fdd804a3eec0148699016206c40d683f71a6a34bc6958d3b1a7e08dc2e784f915052a6654f85ff15313f6632f8fd91fb70bac1674fd980361a94143806f1fae098c7d0808a9faf074c1194fd587960e527e9c34303713f461a482eb06713f3e1a182d906713f363fb87128ee7038427c81628e2f1a94132826900e60a0c0e682328da71fdc37a400b82c61c4c38b86cb0da61bd43b9809f00160fa27cbc6a31f2d3f2e19e80b5068610547e4c1b9013e3eac38f4fc78d323f16038816e9f87028c1554fc1813e3efe37986c91f7b1c7c0dd4fbb83523e327dcc31106713ede39087018fee1c026d9cfb7062236ca7dbc339060e36ca7d9c0731f653ed6405872d8ffa1f1a36ac72d013e1b5437d4fad8d323eb27d9c283045d3ec637686cf0e0603f27d7c0711f5b03ac0b94fab8fea1bca7d4c049010d3e9e34c841d1f4b3d4c6e44fa389aa12e27d0c0a3014a0d027cfc1cb03fd3e7618486909f370a1c7ccc1cb04013e5e05280d31f2b0d4c19e4f93808e018a7c8c0471e393e3e353865d071212427c6c699067701c40b94339867602bc19c47498516186436dc0b10679075e36d874883ab07540eb86669f171d641a34f89825e0c020c1c15d03053e1e33886b69ec73d8c3a54f85857e0b427c1c68106121a4a7c0c6bb0d1d3dfe0e8802a8dbb1b743ac4f7d8cf61ada7bdc4671ee13de63ac874390121d0a7bbc0b30a993dd618a82d09ee7119c2678f718a5e3dbe08784929edb0c4408a82d09ed719a43464f698cfe136c35f83130d251f863f086508f231fbc3c84f67809e07ba7b2c7ad0f761d4a3d2c8090f493d8e40487e89ec3114c2b246d98db21d1c171479789461e3440487969ebf0aa415080b49ebb137c35e868e88bb201c40487d688ab1154053845c9eb7161c35684909eb319ec1704f578cda12f4230847e9eab006401383929ea701d4215836507ed307661185bd18393d4635e86969e9f028c053854a9e9b0eb434183aa9e971f443864f49815a00aa7a3c6a10f7e1fbc3ff41d1839e07443334f458d0610ac1d64f4388560eaa7a0c6330c7a09fc79fc43501693cf607484789e77195433084b89e731afc34b4f378cfa1a5279ac36106c60b2c33347b18fea1ec2799c4e90d2d3cc6213845a9e5f034c0314f2d8fea1e02795c1031e5307840154f2784fe185a792c6a30d4e15922aac5550aa21aba791ccf109f233da790c4b90d063c7e21283cb0a930d741d645458a9202c42a24f19884a3c6278ec0d507ae018a78dc42507a60eaa78cc3d308b53c5e35083450ff61ff43ad4f1583da07940154f138a360f942f184fb0d421e94788c8090ff13c3e1228f0d8d421cfc3ed88009e1714dc281841f0d65113e28d83e50a01111e223844f01693c2635a8f078fd23c1640488069e071af41878f0189da1a4a77fcc65097e320a77ec6690cea1a3277dc32f066229024dcc9b9065a264a77cc46b08da00aa77bc2b9064e0c7277ac2970bd60912779c4391871) (ReplayFast.packedGroup 6 0x3416060816f0332015468f82131a8e01a483087070e1a1fd43e886e90df21cac04f8d05042e35b2682c16f1a8e01a41a180c1014602bc1478d7f010e0aac6828235005e3512395d00f0e5535160bc807a9a3f0d0c0b786a70326347c6a280690d4e05bc0c9805503323514830820b041e1c2c3f3871501c205d46ac816309f235e46d381b11b4535e605790371af206c46ba4d4582de02bc107820b1a8a352a6acc6a702de064c057820f041635646bb90371b49356605880a91fc1347e0b78175033202c405480550d32351c03480e120c21c2c3f3871502c6347c1f98d869a3f13e4395cd8d036236120b7c1a90426361405880af20d642343758fa702dd1bae035806d1fb105be83581a91b2606a481486eb210a35640d48199015e02a402a869902de05c401280db023e1c343e886f9013e09d4100859b1b851bae02d80c1200202e43958d5e82df016c0b79079035205bc84881750332015404f86f31a3e1fd4375871f047206ec6af509184da368a0b7c1750352066405880af00aa05bc3958d1f013e421e13a90891b85347e8428d590332015437986f70fea1f9c38f870b023e03740dd8d1ea04f0c1c17f4d1f9a02409c68f472b82ae415405880af018203146b38d011fce421c6b2416f82ea41ac0ab90550352066402a86a70d4601dc05c81970dd608d410e823d013e1bcc3fa871f02de1cac847c2cd069d1bae05c90851ab206a40cc80b100aa01ec83286ed0dd60ed43f387f70e161bd4091809f093609d46e1859b076142360d581a91b7d374605880af083e42246e85085842606a48428d84a117015401a83c100b9403e34c900e9f4f10847d390898b361862842c2172109421e2e788811ad5421616c81a920fa35d2841c6a30d4a166c31a50818d323d4c6bb507f8b9e364a83ec0af1f3d41ee1a182b2a0f303048008d5ea0ef10847d3503d9ea635927e9c3f31b7135660d4903c8e57066405180af0d4a099c6ac8fd30555181613981c700d61be4395809f03f2164430286191f4e3742816c27d205941d63db873685db0bb4517507384fe1862833c1cd20cd1d9e3f38766a0e301bc128822ea0df1bd404f4f2d813e110c79686f2a0db09fc3194fb98d323ee408f807101b605c2835c073173141a606782aa9a1f05d40bc80871a1d419e039824f04613f7e0e58fdea0cb015405c807b00ba418e69086eca0c3038408f505f835209f419e505b8c161a8c352905a82df01c4353869904f60aac05180cf02de3e340728196a0bb0c1c168505b884a18ca82cc3270689415e13c8232a0ab1a347d1805b060e414e38b865f0ca6052c7d482fea0a3202c3a6c7fd0e99413e02a80c1033a06e408f904d9fd61c8a825c6a70ca61a8c32e904ca08b1e2c3ab86f09a8b351481bc0cf04b60aaa7d1c68d060e3532043c06f010d362e353819112fe284c67d8087819e096c0434c81a0821d7236bc6d70f152e660e9828104652d6613d81fe96a71a843f587fd0ff52c4600c8041032e05c255ec6a30d4e157c329865d097234c46c68d8b093e3202557c139069d220631686148e9709ec7cf468d8e961a3455788a30d32197c4408a2f1a9e2af469282d506222c444d4816f015e028c1558d6304b605fc6894b118d4e196c3298197019e096c155827b04fe36140fb859f16b12af64518699206d28be1a48338910322041668d6f0d1a1a946a7904b1b46409c5888269052628ba440c68d0cbe0b546b78da306220c545888b61052628bc0f485bd16a51a363468b9911022af25ccc68d208a220419c8dab207e047418a8bc1173214cc7c3880b0ffa1d3481285bd06522ed40f48a3e97331a645d286530cba36fc29a8b991f462eba811c65f2045413624f85330972157c64046c98d9235fa822c68d0cbe0b3c16a83112089412e32f904986220b3a822c699067223346a79037820604340b84b0390161e9e3fe87a691030c443a5c65f206e36aa346c343064e0ce481f811d1b561a3415c831f0e961d3c3aa88090fde1d8c3ac874710261fb418a888095d30a6c1a248819efa1a6465786530cba14cc29a8c931f4632fa3f6c67505c208441a2468d8d322bbc4408343067240fc08e8cdb064e194c32e9045160a19c4581831f0642072415e90490eba1d843f787630fda204c3468f87097614cc29a84b915d1412602b8345068e0a4c147819d044e047c823cfeb0e652c0e33886a30d4a1d2c3aa88090ec61d6440983450d6a0a3414d85f90c6a2c0a822c34320870ce418a8daa9f1740943a588091f1541063f787ec8df71bec04f503f9a9e40f638b8d38a0771c5c6a6478f8ffa1e3a81cc10d05a140de1688fa91a9940d6188834ea06708cc6c950318692353236ec3450dba1d2a817cdb9083e370a815c071205540b60d48340a05708c41178025015e3e3238bc1a70e2d409e0388699204d40a60388699005e00c46898d25204f03940c48170a04b0ae418f48079012201c7c350239f520b4280ecd490b9e354a7cac28d1f2a1b2c6b782111b053e5e0518f969f2b35bc14686a3051640747ca50219e46338280fc63d0c2940761458d6f051a02c40d686190b363f7280dc42901694066136826f1af9403e20e900ea02f06b417683409f5303947dd4d1d814602a47d44cfba02e347467d817719fd34760bf81791a39405e68f8d4302fa340280ac317061e)) (q (ReplayFast.packedGroup 6 0x10bc802400980121bf421980092112084c6c64b99869236c2389c2f520c208a2004c69909f2002405580b305163f4a004c4f9001210a430a862d200a08646d240098d3210cc80184330c2a002427c80070d4e1a8c6dc833d0e263d7c2b088988e271a8c352863c86ab083c6d2416f973208cc6c381cd041635da016c6a500e608bc11980b5039a00b2004c15d02c205bc00483550dfb0a2c6df43559a7e001c6df8341067a0b641a1904f1ad1002634c800909f205bc0b0815d000e08a46dc828b06820cf416c8343209e35920b7c16f1b7e0a2c80b8db082df13e434c80091b720a2c80b8dac805b0344134400980ea10bc1f94007800e030c060802d1abe427c8078007805a02c40578699000e3d4c84490aa800f001c0b7802d20d63f940cc80b1015e015434c8355036206bc11290b700123d4c37e87130fee1bd4817809e8dfb058c0708d38801342dc1aa81b10d3200240adcf53205d00260ba815b216e02bc058802d06aa06c411281af000e05bc8358fe50332015434c809f0de61bd43fa87f70dbe1dbc6e18f531a72358c6dc8d6d214e002402e415b82b60d56016906b06aa42dc05780b1044a36cc13a90951fa236421aad0b7005a425468c800702de41ac7f2819900aa027c37e8fd1035a36cc0b7802d20d63f940cc8055013e1bd43fb876f000e1a646828f5306aa004c07090a71a750d5668286991ea605bc016906b1fca066402a809f0dee1f9c38586f50fee1dbc37987f50dbe001c69b90af09360d548538dac86ab02c402a835500120eac1da805c9a0b00b4594d06b1b211bf637a87f70ede1c4c7f281990d321bf40b180131b26370c7a990a71b711bf605180a902ea3e9c6b146e38dfa027a114cd3f09f234ea003c02d016202bc34c8229036208940038f53211240ba112d0871a51001e0b7802d20d63f940cc8055013e08a400386f30fea1c7c0cc8fce82b706c46974007845206bc00390b702b63f846b5415b805a41ac682809d02b605740ba909502de3f940cc80b100aa05dc0bc8b29083e401469d8d271a2a021c68e8d77046a00cc0e282250e661f9c36686e30e16005402e90af06aa0ed424d83aa965305747d283e707c22ca2682cfd9083e366a003c229036200b483590b7210208a40d890b702de00b48358fe50332015434c809f0de61bd43fa87f70dbe1cc46978f531ab605740ba81af036242540b7802d20d63f940bb81791a0a370c858816f005a41ac7f280550456001c6b6805c9a0b346c67e80871a0934be0168d29a0d6364a114c16f005a41ac7f2819900aa42cc68c8d29036642dc6d98275013e1bcc37b87f50fce1c7c38582291a5e34fc6bd8d689a5f08a4016906b216605bc69481b3216e36cc13a8d191fca066434c84f91ea635947f18d3a845305bc016906b1fca34640cc8055216634a40d990b71b6609d404f86f50fee1cc434c817502ba08a40ae817502de00b48358fe5212a34640cc8055216634a40d990b71b6609d404f86f50fee1cc434c84f91ea635940bb81791a4e34540438d1d046a34ba694c1ad2169346605880af0d32422483b8dd1205108a66b48f5302ee05e46e38d291a32173c68e823504513e9634c8fa4a16f00b405880af211142d634c8dbf1ea613e46dc50b39fb213e46cc50b18b9e36e2840cd9304ea370a7e7c1bb1ab535ee0dc8fcf20c134be0b7802d20d63f941128229038a35ec2e790809a4735740bb8d229a0b34cc67e8d2f1a3a071468250af80aa0482856c0b1014602a434c83f30112345427c8d18a15700b4835816f215341546abd01d1aad429e2e783eea14b028c0548088a1470b640ff50a19b66370a84fcfd11ac142766ad8d68a1371fd43c08442a1333f446d850979a421e1284ac02d016202bc10c8da321121b2a849cdbf035e34e2848c6f3013d42368488d92a10b084c6c250798d32107481ecf531b7100b6109802d035a3612819cdc304ee3612814cf531b8d403e0608d62805b00b41098d30a00302bc05481c3038e08cc6994fe18d32107c81e402d842600b26adc1b11ac5351608c84969a3f1ff43ef86509a0b08d4112402d9ab600b41098d1f1a0a0b645178d829a0b3414109816f1a8e03040cc805520c21c1c3fa871f037d347e10982191afd00b668280c102de066402a802d1b0a083c6a78da301c24184827870702ea05e43fa8d6d1a261b7c02e8087006635d2016cd051b0a05bc06081990162015435386a31a9e35e403480e1005a05d40c881931a8a06e402483510e461f9c36686e30e16048424d8d1f00ba00541da83550755347e05180a9006635d412d808a9a0b0d0c68282d90672347c6a2802d9ada3f8405180a9005a00bc0448d129fc305bc6a780c10332015402e86e30fce1c8c7f04d79815e02a40e181c7206535b608e816f03661a641da8d791b7635b46da83bf1b7a129c2a985449af30f146bc84a71b7935b60b78d4f01c203040cc80551ada048438387f50e3e3f860dd80a301523e9e0bb81791a4a344c02480889adb02c424d8d589a8b05bc16c83391a9e038408e81b30182066405880550d3205d40dd87230fce1b8c3858d4502420ed424d85451af236ec2a98dbd077e35b26bcc3b501620eec6b6cdb51ab30d741d54d458d4e05bc0c982d9067204740d985330182015402e8033041e35e46d14d1f8686341416c83391b09) (ReplayFast.packedGroup 6 0x30c6af4b298012415434c8d1521422ca42e7903c96532ca413c8d929a3b1a9c34c8d1c9a7300248544d379a66413c6ae4d358b9e34ca68ac009000e1a9c34c827f1a9e01c47e3817301ca10cc68a4d1d80e23f1c0b980e51a2b345405a4d19818203146b34d15819e065a440c42911012ca600480070d32353c6c980711fae05ca004c0090182030c6af8b29001203046b04b29a01e0022254c0751a39002610c800887cf196c329859e801300241f38d6f1b3d0f9e0048da286331a646568603195108968198d9b1b65082e80c82731afd002600480070d32082c13d8225082a0c6484490a1083e0f9c06b80b50c0e24fa1f3d0051b890c6620a841b082e35b47d24225841609ec0038fd3044a082c13d906b001201a40ab800700aa1a9c34c8319067a0d041a182d905ea0f9c8448db3095209d404f86f70fce1c2c59480d71a3202d4037893f0326173c4198d6502f23452254c0071b2e357469980d701c202d4827806f02f2341a1f3c06900aa0f9c2548275013e1bdc3f3870b084a2ca602a90611a790c66112820b04f6002400386b1211236ec85080d71a320c6405a46b1884a36ea254c433084a37321f3c4251b2d0896105827b000e3f4c1f38437041609ec83580070d4e1a64351822506820b6417a86b11ada36cc254876f8a9e3f642a544a980d201546cc84a904ea3fb2358c2250d62082c003827b06820bd416c833d1fa20f9c21b906b00121a9c34c86a30a662ca42b090a107fa18547af82a5127e088442c422587ce082c13d8009000e1a641128d3b214236fc7a98d2f063334e46dc422580d201541f3820b04f6089404f86f50fee1dbc83580090d3234d466d8d9321423d4c18c8db89a6b0f9c6b6820a967b0ffc47a47358a661cd479643e7841609ec835800707ce0d047e88fd305b20bd42198b291b6512a602a84a8965301a402a8d9104ea027c37b87e70e16418469b46b184163f4459443fd8d322cf21f6c2a501150f9e1f384311a690f9e105906b08664204004806900aa1a6404f86f50fee1dbc66d8d9321423d4c2188db91b7e0c662e783e716860fb41ac835b06360c6435883fb07fa3c4269ac1a31b7d1cd621b86a70d46158434c8b3d1936088c6c944a9a0c234fa105c0070cbe194c842827d067a0d041a48301041612a439a8d711a691cd613e8db320ee107c7fb8d191ae2371a254c415086e12a439a420ba10a00241058d731b8636cc13e8007067a0d2434c8daf1ea6035c6d680b500e624fc2e78d909b8709f4003833d069222046d74d738416421413e8007067a002435386990d4610dc2548561193624cc7af8615193a17ec6d94d61800e09f419e83491ac1082e842800704fa0cf41a4820b03363582105c433210a36cc13e8007067a0d241058d829a1f10dc35386990d46158464d86031931082e003908504fa0cf41a4834300d2015413b809f0de6082c3fa8d611ae61c7c68781b89a731a64039907f127d220613f88809a6b105434c827f0c2a3d4c3168dcb083a3712541c7f70edd1cd634c8419082e40a2364c2a701690f9e85383e91b260ffc0b78d12805b0ffc6144009800e002401680b70182030c05c80c51ac6357c680827d00de359c0adc427016900b600386a3005a056c1f38287067a0d04175835287cf056c016906b1b861a647a98d6d211a40bc7f9415b805a1a6400480071b86152c2a7805b04f6056c7e8834105ea3f842a9815282b7370c016827b21124014817901e805b1a6400480071b86153c24d8157005a17e40ad83e71b3635c46818fdd0d921cd41078a828e6b01a402a809f0dee1f9c385820f1a6a038485743e782b61a6400480071b86153c32f865304fa0cf41a083491f11056e01685f90d32056c80b402d8d3200240038dc30a96153c8509071005a4284115c28b000e0cf4351900906a500b60048dc30d32001c2a7854b20e2126c0348d851b46358c7a98d71005a40640cd8db91a72364c7f983e701c2071c85787070e1a1fd43e8871f0e6a06ec0ae822aa0e31a9c351827f094e18543168564a03f08947f95017a0663fca254c6990a96153c353865f0ca61a8c13e833d068215941a484a906013fce0048699000e370c2a7849b00d201546b88d3901c206847f4c09f1fd204827f2c6a30d4a0a2c80f4fe18d4e1a8c7ecc4a70ac93f4e0ab819b1a06358c7e7c2f50681349e13e8d269f4f1a646e4c07507ed370e218800896b72d6c2ff8b5e9b4f18842214b5b9fe62d6a6c3c20f1b0d366e13882771afd36566c7820f1af935ee13d80b49aef0eec21e4d6d851242226b5cfc9037d34ee14486150c32420c13d90888f8f1f1c3fe880b0d650fce03a842d07e534be35386990d4610c42a7854b016a129c06b85649733109c2a7402d8d461a941428615005a18f20b7c27920e10026004816f1b7e2e646c690990d952e660b78b99041e369a5ccc00704fa2e6419e4d29814e0aca693cd191acd347621183f29a371a647a94d1980ea108c06b80b482df1a647a9816e9417083c6d147138bf617fc7f9815d14150d56017807e82df13e40b78db9050e09f41aa416f801213e46e4816f1b2a09d483b81a300d20154389809f1a0b03046b2471389f2068c00380550dee1f9c3858db906820cf416c8d050e26361a0b7c4f902dd0d561aa8d8682df01cc0b74d05841e36b41a48da48dfb))) (q (q (ReplayFast.packedGroup 6 0xed40368d6302ae40fc0ce8d850e2e08ac32f865306061a340b98d930b9e17342e890a1110236ec1058417013e1bcc37b87f50fce1c7c3c0870b1b56105c0ce800719de336c0a181491a4a36f406e811f024210f40dd82db05ba12741fd81811e2108de02180710d4e1a64588422b80ae016469841b980da0164003827f110233cc0dc8417013e1bdc3f38729045607e40e181c7046633a2115c27f0b2210cc30c421d9a9e087483580070d4a08ac6778db91b46364c59490a10b9e2d7c06a8d1300c6010c02280411fe2098c11b8cfb1321344e00383d319dd2d7e6dc821d20d6364c1158b292142173c6d1800719de1a8c35386990d4a18e46dd862116be32b40ae8dab05d62842398c12701e91ac60e581ee84570874003827b045633bc398821d1a26001c67786b10455323e64385bd191d1cc621380d307a6018c00b801d1a5e3c6c2a184568d631a8c352863301a609ec83586a70d321a8c35282b3055e0d3c39882670082018c18581490d62081268ac3a50a89344e594821c9a0b2cf46b380bf1a012cf606480bb1a2d08ae10e906b000e33bc6dc8d9301a62ca485085cf04552ca62198d6c94170644044473186161d2a10ec21d0e62361239ac04500c51cc61088da28e0b1be404f46fd827a0c0a37ac4172019087610e8d4e87ef001c670840107fe354478e8d54843b361410e87351b25087637e902f214240cc10e8d851af236e40038cef0332028c2e787050366356c50583d307ee01640038cef00d2344c05d809f0dea1fdc3988063044e011411e8d74941708746c28db90dfa42842e787050366356c81790331af201640038cef00d2066405180a90416027c37a87f70e62089c11a8a0b0082022a505cdbb1b721a9c689819307fe05e44eb4705814606bc11546fd9102087405780b10c3236140038cef0d4e1a643518705041a36ac6ba80450dfa3cba382c705036608723b7c04121491c166dc88811b76105c10e80b1015e185430d8d8500d204740d79093041642d43828735a0ce08346ba47059b0a01640038cef0332028c39a83b507723e4c6da46fd82921ac61d285650a8900b635186a70ac21a646cb8d07216600b2175c143032108766a782eb043a01cc13c82330036001c35186a519de428406980b51a5e089437e90b50d6218cc30e83188dfb034c1d18062844b035c21280b482b7035c0ad421d800e1a9c34c86a30d4a0bac1128d9319de36e485080d30b9e0874115854b0a9e129c2b283d300c6010c02280411fe233ec1338d751a2608f44c8422b800e33bc34c90b504560f4c031804300823fc467d89f8843b10c410e43f78082018a175cd4f11021a9c34c86a308661dbc440827f0d32083c06980b500de36e485a8dbb167a344a115c6a70d321a8c2b08c9a844b355c7d1421d884a36e435186a70ac236fc34c84f92142173c64d420f800e33ba105cdbb0192358a0dcc00719c6032467941739b2609cc6c2400989f236c2003ca0b0012001c143834105d6408c5058d650013282c0038699001201d41078173004e0fdc059842d067a0d041a182d90371002650580070d32083c0388173004a3eb410787171416082c0048db281871f4438240098186002482a90110b9e404a105ca0b165208aa0dcc69900e2001c0b980db1f8e05d438b80c30372413c0d28d68837334b40cf8d3e8187282c10580c30372087437e86ca843b282c10580c30372001c143834105ea0b6419e834320d601d434c821d1f8e05cc6af8d1d02ea036c2178d3704ea36ca10ec0070416282c0618d610371030e50580070182031469380c28373082c03a80070d322ca41078173004e0fdc0598415085e08940dc420b9416002482a80070d32082c8358287067a0d041a182d905ea087468c8d051a2a01c47e38173018605d406d88811a6e173c6d9421d9416082c003828706820bac8358d71043a001c505834100b6414a10eca0b000e0cf400490551a7235241368223043a352c21986151ebe0a944264d719416082c003828706820bac19e86a31ae20d4c6afc69900e2001c0b980db004a3f1c0ba8a0b050e0d0417a82d9067a0d0c83580551a3a34dc053841500d63f2c04f8d5f1a5935c6505820b1acb001c6b0c28706820bac0048d4c8417282c32f86530416345438b80c31abb417c81683490601345606080091a85082e50580070d32197c3298d1504d60cf41a0834305b2357403887171f8e05cc1808175004a036c1a48233041634da6aeca0b000e09ac19e80091a8e09bc8188d4a9a2b3574505800920aa34543038db29a2b357420a820f00e2001c7e38a0b1f522ca414580b51a2a3f926aec00920aa2ca4505820f03720a0c1458d5d1b6636542e78d8683731a64038800702e6036c0128fc702ea1c5c5058055067a0d04119834305b234dc035809f0de61bdc3fa87e70e3e1c2c0dc811f1a59083e59480091a96083c6a34b2994160024003865f0ca609f419e8341069240ec1804a0b8012001c34c8d4f00e205cc0138a0b07ea36e2505c009207e353c34c8071000e05cc06d80251652030c82a806d141636148358d93211a173c85082891ac235940ce8d629acb01546af809e9ac310546b64d5f80aa1bdc3f3870b2146047a505cb2914153506310843e9a6b34d46a04d5d9b4a363c2e78da89a77113431e4d158d4e03440cb40c38182) (ReplayFast.packedGroup 6 0x19b4240447f8cda11fa3b0cefb13711d5e1968ef48eab1fbc3f047478fde1e623a0c7ef0e8d1cfe3f787be8a271ff4289473d8ffa1de239bc7fd0e790fee3f383fa8e571f9c3cf47038fce1c0a394c7f521211c963fa876c8e3f1d8c3b0471d8ec61d5238dc7630e811c5e3b1871c8e271eec3d647118f761e6a386c7bb0f291c2e3dd877e8e0f1eec38d46f98fb61f2a37bc7db0ef91bd63ed87c087fb20241fe46f390121f1236ac7570fa91b463ab87b88d9f1d5c3d146cd8eae1e2a363c7570ed51a863db87d28d1b1f443da46518fa21e82302c7d10e4917463fb87648b9b2014350451590061a82289c7fb0d4114463fc86a08a1f2004350450d8ffe1a8227ac7e50ca110163f1865087fb1f7432840158da200521fdc6cd00290fde06a8f18811f01bc047408b80de022a1f8c07507e10fd603a83f4846701cc119422d80e608b2117c073045d08c6039823087df1a6428743ed8d3214421f3c6990a250f6e34c850c811301bc044408d80de02320b6c07102d905ae038816a82e301c40b8435b8d321452004c3df00110d6600386ce863319f47c042ed86ca3d0a175c0451e5d0b760038cf685b7001c67a4277800e33c2137c00719d508de0038ce88457001c6714229800e337a111c00719b908760038ce083f3001c66b41b98516406a04fc6c70d5d02063ed873e801719fc347400982e6197c32980090e2e3572004c17304fa1a9c0058341067202c4004816f1f66064c15286151b660f9c04081f91f4502060b9800b04fa0d04058833900123ecc152861507ce36cc0dc817304fa002c1a081b1145e027a004c00b044600240408173145e09f41a081ad0d322bbc0c0804103623e8403182291b660f9c65381f7157a343c1ed8d888103088c7d1817304fa002c10e400984463e8c0b9827d00160d040d88a2f0d4e1a643518193010200244fc8cfb028a157c64d400982e60d040d880088103001c8108080845301040b9827d068202c405483391f420fb430a422382e6002c5178d4d00161a9c0b98223145e09f41a081b101620ce43518d910b9e36cc44086150ac20a9434c83fd044229f2111c17304fa08761a081b1145e002204fc0091a99002e04f86530cbe002c10e830083f31a640fc8b5b02ba1c4c508421d8cbe04dc16841f9863217fc65341b98bf60c6204fc18100170b640b9827d00da1a9c34c834905da0cf468180a9036207e40058fa30372419c0b78fb320ae064c11a801b013e40540a18cfb136e26a44fc8a1313ae0c9c27c84f5215a10147fd41b985b2002c0b9827d06920cf405180a90d4e06e410e80410286282a10ec17304fa0d2419e80a305563e8c0d8828d0d4e1a64352865d0326099c02290150292050c6c5849319f619a44f289b7135227e44eb8519064e42b42028f1683730b64005817304fa0d2419e81b1000e339c8108081000e40dc1068ce48103001c6718fa30d4e1a640c98cdd02f227e2005c1f902e609f41a4833d036202a41768d03045601b4353800b20ce05bc7d99057032608d400d809f02863ee467d87070e161fd43f386e90e2a02046a187732139020611a806d037233fc1fb8080837301b40708163215a0f94040c0bb0101027e0038ce119c640846728cdd01c200e40bc80bb00f6058c374802d8fea1c42005c17304fa0d2419e81b101520bb468186a70d4606e4005802d04e6173c1118d471b1a36cc27c88810ac20ff2016c17304fa0d2419e81b11a9235f413b8db3110208a4016400b82e609f41a4833d05da340c05481b903f206c4036821d0b9e36cc44082291a0a027c6a1909d1ace34040a180e1083a13e41ff8cfb001508a60b9827d06920cf435382eb0edd027e0588d0304561a9c0c98b3d02863ee438687d10df21814395809e843b1a9c34c86a31a92366427c81490286157c0c88d2313e506e60038ce719d209cc2e781b919f107e60b9827d06920cf40d880b101460bb4681822b051a01b434c8d311a5634b466c90011a7e08a420e82ab046a08dc699821d04e62e941138b43064e1ccc39b831b068a1f9c3db875b0e521dd43fe81f907de1f7c33b835906b6194211bc17305da09f41a4833d036234ac1148cd91a5a0a34353869902de064c67e81791362268c4e88327080a100c78b421d80da34cc69a82731102186469e859101921b540fc41739b5605cc10e8157000e09bc835908d207e33bc6dc8d631b46015c0ce814300da031c69280dd029236f411b81ab1b7e0b741fd4237843a055c81f8d6302e6368c6dc800719de08dc0ce805720d6423435382db1f8d12761e9806285bb10746e8426f82e6087438b8157000e08ac81f8cef1b7236146b18da3033a08dc0a1806d018e09bc69280dd029236f416e8fc7035636fc83c83fb893e3fa216ec6a71ac63614137800719de067411582db82ea065c066806305b60f4c6dd42db818e01b47df86f48417037408f417382e608746dc8dab000e33bc8358d9302ae40fc13d8717029236f4105888105b642846df85cf2095082e0ab903f000e33bc11b80d30286349406e8063076a358c0ce906b1b2609ec6dd820b082e0b7434685cf1652428216ec05705b20c2c08f82b30e0e186c84d42db80e206ac0ad4181800e33b20b9c21d1b72001c67780710d4e1a640b9816f04f208cc0128171032e050c6d54173800e33bc11b80d300c6)) (q (ReplayFast.packedGroup 6 0xdbc036806708221ddc3798811070e257467b896a9b2b3654357481186de23fc1cd877b091e01441ca88110e7a25cc6ca8d998d5e365e329868e9b2b1cf44b98d938d7a25323bdc8ff073601441b788e300da019c48883930a3e0d7c3bd8d7508211dee034806d0ef61ddc3c887a51eae33ac492893919be2532408c06d00ce177444e8d3d08210e6e408894c87230e4400e839a9b1b0134687c35f0725204647188111222361439e897300d201b435e8d0f19d624e434c8d8d0d5d3646331858c9b1f1c3428a4d8d91c620444888d8500da01a46878ceb1272357439e89730d7a019c2ee88ff06e610443bd87911eae24946c5c53d0abd35f635e86ae9a1f1cf44b986bd102224446c28d5712721a643d586f91a1e362c4b74d0f8e7a25cc35e8d0e9aaf1eac37c873d12e635f41b7837712ba22746ab4d8b8f561be46c4c06d00d6361e68b896a9afb14643d487910e7a35f44b94d858e7a25cc3558517129a340c3d488ff0f220dcc6becf57001624926abc5870caa1a3a408c8110a562532408cd551272124c2338d2f124a1c4c33c853510221ada6aac52708d2124a39ec73d0b7a25726a4c5e119ed34be034806d08be11a42338939124a140e29a85028e7b1cf447f4d178bbe355239ecd170fd61cb444e874d0e7a1a7c6a4489d80da01ac2ee85f31aae25ba39ecd170fd61e9c4a68d030e7a4104697866900da019c6ba850d08220dbc6be86af0d8a231c193889c9aff07a416a4d7d80d201b432e8699092e24e467589109af30c4416b4d738bca144437985d69adb1a1c17f4d179a2e25326b2c4670929345e6b28d6d1a2e35ca6bbc3890931345e3388d169aeb178c4b54d739ae2170c4b74d718d8211342b24d6d9aca23fc35686ab1a061eac38986f9102234b425d806d00d635b44b785e91aad35b6338844d0c6615742fc85330d65359633888e31aca3daa6b4c50f0df217626b3c6610b12161c02983610725359669784bb0986130448889250a56358e23384929ac30afc1694d5b8de61cea697cd2f1ab6357e4888d5d8a3e23fa6adcd2f023220ee41d852311fd34be07b806900ce356c34e8d2f030e358a6a8c687025e0bfa697c7192016356c34e806900d6354449c806d0f4a34bc2804d5b9ab60434699cd331075356e6a8893901ee19a4034806d00ce144428a87a50e0e33ac0c38d5a9aa319a403680671aa235846af896f0be633c42fa895d0f9a1be447f88610e1635742874d619aa2253429286991ac21abc36288c7065e358e086883a9ac319a4288900b1a93352444e4d5f9aa219a4036806b1abe14443798d569abf16d44ae85f71a3221826aec41106620de46adc83b023224426abc96b1aab17ec2eb4d518bba253429286991a9625bc6a6c6c10d5d352e2f488fe9a9301a403583209a8f1b141a74d43881e23fa69fc56f0b0d34f637987769a731a1c09784cf097134de1c48f5a9a6b043c41d4d3386562272698c791090134be327832386462272696c6711ed534ae141833c9a4f17a42074d258ae215bc0154d238de6144268ec46907b51b2614f86c899d714646754c8199020d1a68cc3291139345e25d8f6a9a27046416a4d0f8d5e33c62ee8cf09a0b0a5c1244d0380d201b428b85250a5624e467589109a03145c3574cff854a18f20a3c147032133f638b85cc99f7138c7c04cf9839a08b267bc06d00d633ba67ac1df049533ce8208f6a99e301b403585f312ba25ac677c5690bb133b636286ae99d7118c2804ce986ba0f341d54ce7809a0222672c52d032d184e13f862d0852184a671c1a701d605aa2b1c4eb0abb158c355855c99c303c40b54cdf88de149429e83da99bb07bc16082d08fc30d7425a87e099b702fc01d840900fd33660b58fc501e60f6a66bc1b10a99329e2ca85990ccd326e0378194974b14bc3574b5f86d20d9c3334b5b86c60e4a5a1c42507592cf629781928fff033c3ff4b29857e0b3a588c2af15df1b0c1a74abd88321ca2517c1ad0169284601783bb0812282e02e89f9a0c601f24f2cf790689275e7ed8fbc937309fc15549b7808202223ccc7990dc926a603d87990ddd2206318862f0d5d202615588058166115a3ffc04b0ffd200e0248088900309f40d8815a8fff096c04547fd83621f9a3fdc0e302691fe60298392837306b40dc47f78b220eb23fac1bb00fa3ffc39047ef8a3e17323f3c28b1e7d1f9621884b507611f8e38186ec8fc310c41d546ff8dfe03f23efc40900f91f7621283aa8fb71d6c1a247d59e9600523e9c42508ad1f4605280a30679097e12f86ae8f97402c28847c5860a0d023e0c35d07251efe01483948f77127c0dd904d02411bfe7ed86fe8f7311f407f47b782ee06ea18dc31b1e21152621985488f6b10cc05a47ad8f0210f23d1c04b01151e867a385808f3f3ec403d479b81a2022a3ccc60503751e562e6871f068d0d8e1b183610ccd1e2e145833e8eff1aec34b41a383463f8a3bec0bb1fe91de625d904a8eeb3d1425c477382223caa3b7c0c51aed1db620c84428ed7019c832420b833a082a3b2c19d215d0d5603383548ec740747d14007800e3c8a02ec05500b91606335858080ff019c03f422780d6089a0b1c06902c501ee033807a87d701b41f5412180ae0482091c0570245047e02b811e87d301b41f4407d80ce01f2242c66d0909120e33684828903) (q (ReplayFast.packedGroup 6 0x39f42e789509113007c0548135103e222426d81391e3a1af443e4139827237ea7b7c5f504c9398637c87509ba3099405580a10565348e0f48266955f348c2ea46d98db23cac77d8dd1155e207c15c86691cc2170c4214e618a2e398440d8f439cbe20fa78ccff90d693986356806f00e60a941324e5f86523712557cdd10db202a40558341155d38fe03a885919be217271dc66305a92abe6fd86ab155d38e671c85e70bc225e271cc9610bbe25926e8cf2b015602a419b8e391ba2207a71cc6d90a2e1ab43348f2b1df604740378073057219d471c8827064e0b8c3a287410e9a144c3ae8ef7068a0a3411d8265103538e605480ab066e37460378dfb02723742438c8711c711b6636c8141027612ec795811d1e3238ec708881e9c773bec36c813b02823de400f80a90db204d425d8f3f1df6047473088788db302a400f81351e7e3cac0558f430db220cc1a08dfa9c2319d47b74dfb80de38ec438cdfb1c7e05f470846d98152007c09a8f431ac63cac77d80ab00de01c436c833710e2207c0ae8e3890e30474438815d1c7701bc0388e3890e319d415c8669105a209c2318519064e0b8c3a2874d1a3e144c77b85cb107d1b66054801f026a3d0c6b18f2b1df6047471d86c50abe14cc438867505723e1c36c880c9c7338e472f4e0d8e3a4092438c669103e21d4195851d02ba118c70684fd09861c4c43885151ae222142f488729cc319d415c8f6e9c773cac77d887d023a3982706c06f00e2383471d4f7982ba01bc0388e5d1c0e05fc71b4e618cea0ae473088369edf0b8c7b581d70fe53d6e17583529cc30cac0ae831f0db21d3a706ce6102fe38327a1c0a901560d047a14f458e3a0c7a441c5e511053d0e7a1807502e604e4357834f0bba0454054801f026a3cfc7a281390cd23cac77d8f5b103e21d4195851d02ba118c28a871309fa14cc2af887c9eb719a408e82b90cea3bd441688270a320c9c36c850c9e8f14cc7fd4f4582723cac77a88329e8704e479580ad01563bd441b86c10c2a210c76d85fb107d3cfe03a807108de0f9a1aac02f00ba418c1aa4f2f80de01c429681929e5701bc038810d031d3bee77d8823021a3bec411806f00e2063a78ec67f0d253c6615b82d09df73c6477d8f1d0d8a226278ec0a901560d0478e4f23815602841574d319a6214326c7cd8f08fd3c7678c834f1df53c6e33f84db0d7e1a4a78cc0a9027202ac037807106220cdc78c8dfb1c7338e40bf8e089bf705dc0bc8dfa9e3301bc0388e111cbe05f471f4efb815202ac19b8ef580de37466e88e2b02f23a126e8c0711cd9373614081d30401372e13d8f989b8f01340454dc58bca0884288900b063907660ec81db0ccd1bee035826d0df5370e08882d69b7f033c128808a9b7b19dc35a4dbb88660ec26dcc5bb0b6a30326dac5a90b5e168c6044db38d0615cc2cf4807900e1fa26d8c39d005536be29684c908ce3dba2c0c5690b0136ae3348efd065a2d4a6d4c32d052e3c5a581cb0309f90b9e26386cf0dcd0b7e16f864b05cd369601783ff00f9368e27c83e88dab1b5439c4d9b8b9e0faa6ccc27d0555365e13e833e8f7300f43dc4d9580e60a0c05a4d938a5206526c4c47d0989361e078833a9b0b015c7f44d7580a600aa6afc5731abb1a143334d4b814e029430a4d43834e03ac09a42b5819e022a156c2b5014a0ab269ac5370c0e1aca699cefd1e0e1ada697c27d068134661a988010ac9340e2768f5099e313b44b9c52d0abd25be18a834e92d70c5481c495d8d7e25361898696927314ac35749118a5633b247fc52b0921227635d8690902311bc1f7473d81ca05aa1cdc5fb0d690c8e39e89731b260c8c4088713113a0e6c4a68d031ae223fa408c3230e261c2c408806d00ce22744a68d030aca10dc6a148ff9a9625ba41dc6591ee90c8e1918d7511fd0c8e40889110a2a1d4c1914811902220ea191c91100d201ac3228322922334cc408c95d10221f344888cf112dd244640887cd1b1120464ae85dd129a14b444e8811127201a403680670e161c4c67589111a5e124447f836f0a3610424aec94d0a5a1cf44b986bd113a3662471c491118f19842c3489d8e7a25cc276894c90230434408486188d21242408c94d10221cf44b9889d1abd204629486990e7a25cc408896f0d761abc2ee85f50be633c4430895d0df23464335850e902314a434c8d95129a20442ee873d12e601b4033806b12d6345c37c889d122219b428788ff1a32104443083790bee257244ec4df1aa92046036806b0eee1bcc6c3477b864e0c821cdc73d12e6364c4a688e30e7a25cc0328d85073621843bd832d118e0c4c206c5650abe0d4c400834e8737238c6c2839b081a25742fb86af1a6a19742488910881b238c6c2806d00ce365c35785dd0bea23fc4b7896b06ea10323bdc8e31b0a0e6c39e8973113a257433585ef0ef624446ae83771b36363c408477b892234bc3d580810ef5366e39e831512e5227639e89730d1e238c6c2839b0cae194c6cd86af0922227448886f90cda35742874d858a5636144884d9b8be223fa6cbc73d1b2e25ca69acd850e7a25cc35e8d351272355e34c86ae9a6b01a40368d5719d5249635d86ae90233d5c349867f12491dee2f7806700d633d21cdc39b11fe1dec40885231a6933de2f9863c881b10e467b8d3d0819204647f877b1aea) (ReplayFast.packedGroup 6 0x156a46bc4e909be23841bc88d6a1573c3412450a989961242853c7370491429613d8204a14711f4080509f8396080a84ec6650601426e3fd8154a13303440465095886a424e0d8854a93a314644e8509186f21602846d08d212217a42f38c3ca123423466485ed189142362ef85e30bc230fa4e8c5210a3e2742844c52b0925421e06b855ca10b1a1c34283ae8b8316dc2d585c1198d420e2e185ad181d420606982b2a0ff17142e18c0aa0f316842db85b5181d36d66058db51809141e07985068fcf03343f35077878a110a838c0cd136d419e0e681eea0cb06ac39e41838a3a060a831c66706c641862ba802aa0af0d743ee50558d8618e2829c35707f20fa2827c6bb209b0c54348504b855617d4159503f8a5a40f636090168c2306b419f460f8c1e02cc308503b84f60802819c01d075540c628c846308fd40be3598f071ed5407601b901ca05b14240b65029833a031c6c250238f1e11fa2acc5590aae1aba810c47b0725407e0bf80bb00f91c563818714a03b05fc3fa47e3806e02ec3f1501b848201fa36bc6d7088140661108ef6a02f17d43575015833a06fa809c00904ed40462b685888efb01a43be47e382fe1f8a6a2c52f1a89403e29386ae8fc701f43f180fea01b17cc2c3437f806a01741bf85d10dc140261528352861b1a04186881ea00b17dc357500188c211fa7fbcf7d1feb0d147f9c71f10253fc629486ae9fdb17dc0f48d91059d3fa62fb858e9fcb14a40cb4fe3803a008c0148ef909293f8620b83f907d20df43b387709fbb3d241d64fd988660eb27e7c2871f9d3f5e05380a50c313f4e1af8dc88a0f141c19d4fd183aa07fa7e5c36d0ccd18ee2848f528c6f18dc354863a9f8f03340314fbd8a1e1be42e947ab8df21eaa7dcc6870ccd3d1623583949e8714b42b04ef5860e3e123e3c7c70ba537f61988dfc9c6f15b42c34d0f8b12161c0298d0e9bfb17c403c850f0dee104a4b8c2c302160b52474c385071a00aa472c5ef065a077c149824c910713846aa4877809a023a43ace971d3e173c75348738b5a25d2425c84b01f63e8c188887512e216c42d9898310e623a243ac5c310960c442e285ad12ea2394439c4ef1e71212e07d8fa3062202b405580a9109619f41a088730b8625fc30a85fb1db521ce05580ad00ea01cc7698eb112f218542e78eda909703ec7d18311103e212c4c185bd1a462592425c5c30622207c07d85b91a4625a241fc67d103f1afc34841858d7e139c34940fb81f6226407d80ab06222134054806f1e5e208c4488079068238aa07dc311030a1b1407d881f09da1a4c43280ad015602a433e88630c320d043018eda903f0c4479780ab015201cc425883f0442207a425c3110d8a082c05680a900e2212c279815d0a9e39cc43982210a6a24a2439c07300e23992425c3110d8a212c110807500e224fc29283e70cae3c02425c0ab015201cc40fc3411d6103ee0c28f2f01f60c444358849121201e440f822112fd207e03780731c39205e39f874e8fe316243eac663059d1c461208e1c830b03ec0c2895a87c703dc240423f8cfa1a4210fc66505a1082e2698f1c830b1afc7de40fb862204e403a807110963cac11f881f10fa38dc43a852101f621e42928cdf07da0f9c43b853308be19cc25f87f10e22128a07dc8750a42220c40b83290cd201bc032807300e205742e685110e2e1e94675887300f20f8c7018dfd030e061410f80fb01f21f541054e37866e21e40ae806f00e238dc703423f9dea0c444258f2b1e860cdc7dc8fc7047e2444499423f8cd201bc03980710a3a057415c83291cca381c11f8f449f8f212c7958f431f720ae419486690bba3f1c28e815d1e893f1e7a1833712661ab43548311015602841a984e10aca18bc1574fb9866e20cc188807500e620a47dc883e9e87212c7958f430cd23f1c7e58e3f11e3148c4784fcb857214843348e5e9f8f25443628fbd862202ac0548341069d3d0e4168829057219a428f8f429f7308841f28eb4880b1014386847e9f67147c6794f798be61aba71fc2b91cbd240e2f889029c7b17e435a4e3780f221ca3f8c3290cd21fc428a8efd1105212e4258f791f7a38fc40d4df99c7a38dc0bc8df89c7f215419585210cd2214c7d985130fd6148419586751f723dac0ae84bf1c7e215a7dfcfb310a53de6425831100de01c419b88591f7e3f1c7bc80ab015201c40ae83411cd93f1e19b8859057219a4297881b10a60cac0ae8fb31e8b3d142e64fbf8a3a206c7decf2f10b93de67bc881a9f7319a4706ce0d0b993ece2f188649f5b148c28e88f49a4701bc03985f71a453e9626e84909f4701bc03982a51edd2cf6037807116793de608c81949e7f17944514f1b8a5613246b14cf399e6143277dc0ad015201d40388f3f0a9a0fb277ac0ab015201d41a08172920717944814dfb87ca13ea19bc07500e2149c19b46d987ca176219bc46907cd04e619b80ab01523cac36c83410271222608e82e28273007c054813502723c6c77a884882730c5c09c8848866f1b647958efb003e02a409a80ab066e22246fd8139062a21226fdcdfb10920cac15c80751ef21c7418f815d128e337c4ad4f7980e2204c7bc894702ba39b27bcc07500e211bc1ad85331ef937ee05680ab09b63c7435586bd0d763cfc30a8dfb106e05744994dfb80ea01cc0388e671cee))))) (q (q (q (ReplayFast.packedGroup 6 0x32ea8f8c4391a4d47be23b83eea3db17a428f8f16a3d708448f4c2191bc13ece33484bf1f653d860f4858c8f471b042968f61021a0b543d1819698a7314c26184bf17d5314e5ef84c118a5479e5b384c117094796231851922fd478e341859ea3c3350c0c851df8cae12428eec6210dad476e1ae83aea3b315a42e945a58b4a334a71ec671101638f28e4c3792391475e2758d70a3ab13446b8517fa2fe14421f1c78f07c5474e6ad8248a3a32a0c3c151cf8cfa2c0e35e84e90d1d1ace33c853508ca2c0c35951cd814e153a8e5d1cb0a32146c61151cb98ba147c61751c986ee2f528e3c46308ca3152618cc5f0a3e30c28e2c52f0925470e2b585d4a3831b0c8dfcf5f06a546f625d8efca2ab146c8aa51bb8d06199c830c57320c146e689f802aa0c71a0c83151b78c9e13f2403c671100d45c61969170a36b1cdc3ad51b388e2357a8d8c5ef0bc22a828d7d045087946b639286e8987b19ac61e464d8c9a424288dc5fb22351c16382868d0a7546ae33c84650a6a46a658186b6a34f146c8784f8189de3e028d2c5331ff9468e35d8f9d8d023e728d0c4d70d29467e8378a8320a5467608784e70925466e2b485d49537180c54d5199885a151a3d5c7ab0ba5442e0148478987b30f42864a95a2162a528cbc1df1471465625c91938862152a8c8c0a70a99463e08682d49e133c247b5518d8162115a8c5c4711e29462614d8a34a30f03dc16a5185862240e28c1c4710ccd46061848f84a2ff1e9427e517d822e07b416a517b89de25728bcc5fb1ad145de1878694a2eb0e342c551738a3e30da8b8c2931fed45be3548352a2db10b41f8516b86e63d5a8b4c1570321459e2b6858aa1bf19cc86f516587fe1892892c5f32021315e2f9858e983f449462b4a6d983e17c42f18a6c983f307c2f28a56889f118c2275163803600a41c94c579836146c62b4d5d8ada3572546ca8d0bc6179452e4a8d986a17c4546516185260d128afcadb09862b22627cc4f22c2457a627cc4f18ce13045ec5161897e130c5f2515f980612f4642515d885a454a679c66919e5456e06782ae993701c464d5159832e03340a651578166029c15740ff81fe3edc0dd51558a221e94227515386be0fc23a3c7470bc617942ef8a64995b32b42f28a84953f2a7c2f285df154545468a885e30bca299a8a8caa10be2312a8a7c52f021e139424c514d8be624927facff50d69452e2cf914988660eaa8a3c6790d69191e2fd85d30c8e1ad28a2c4ef1e6d2a7e66a85eb15411d1e3a38c490be22a7a531c35f07e91d1e2f485eb14c5128e25187470f5128162fc8634932328142f78990a28709ec31a5141993e146c61c513f8d0a15d4333513d8a6a321289dcc9f0a3a280a89cc52708d212446aa835f00a20e5289bc5f31c6d44d63418666a26717842f2898ea263280c2918c38a25f1394249512d9862148c4ff510f85263c5a7dac603221e3ed46de50558bea4152825c633209618da895c5ef0a2544a62318c7b88c231ea2bdc57b1e21449e2318d8ea24b146428f8c28a24741b487b5121889a158a34bc4ef0d2d447e00d8b589f97147c1968fcaa23b147c28750bd8bf242f2836d06d0c79446e7fa8d68a0e741cc31e51198d0a0c02005c4db0015363e3368d8ea22f1a1c09784b8a22b012c0475113886e42f614686369f970de42f1866d0a2a143485e870b0e7e104411e909086d70dac7e55111897e31f2885c5e12215443e2b586030ba538f671e8632a21b11343194c3d8e7e424254aca950bde17b45314a95952a17c461e510b8bca178c52f51099e1a092a883c0790a2a1c2c20849e1a20e27842918c1aa20f147c29089d2a20b012c044510393d2148c6115101851a098a87fc5e30bc2310287ec423085e18e287dc36521f310ac1f850f7885e186287ac6710cee331a7dec5690bc23ef2879c15d138d43c633c85351ff90cfe058833ea1df09e41194dc9804a009c11980b31b91439605780b121c943b60d4833ca1d7035403150e982ae064a873c471005533be2f08cee9ad319ec35a47c39eca33aa326c70d0f85176632686410c8617643d585008c9b14446b487a50c99076e0ed81cd0b11439611980291b91438e2618bfea1c3130c60050df897e33ca86ec70d0905436e06b82b2a1b317ec3018cb8a1af11cc33349b58b7a26d286ac53518fd434e2f08baaa1a31b042b050cfa136054a403c8071ed5176e2b586030bb5433668b85fb0df2203c35a4c8199023bf2865c1eb0b1943262ff8dbca0ab0a9482a50c780a609a2862c14f07b2052a861c66b217943061408232a17f414435a50bd8bc215a46b450bb8ce233ca6fec5231bf934ce33d8d32935302ec4d447bb833e1eea851c03d214541de0629076a17310bc1f8501d817640727f0c3571fc142de06081ba8ef304743bc50918bc242423f3c06f0fcd060e1958182a03700e480d4db98b4636e23efc0bf0fbd140e23285029a771b0469d4a11817e28423b6c0c90ed91dae017876a9f4b14ac7d25053882e414a85ac1ab2059407e01b901e8b031b0c80443178bc216020c2c31703093f3e0d68fce8f1706c43c54f338d7a3cca6a9c0690d3201b47a98d52a1671a640b880271f8a02c46e481a902e5141e0d5850684171af410550b1821a3bd27e3c0411f8d19363268500a15f00a41f850ad8862129c67448e189ba) (ReplayFast.packedGroup 6 0x25ba949c67f252547662f091d8a33b14bc8ce519b8bc2466a80dc6c51e851f9e0d887e6817b02f480d4cf18d7a33c292fc52524bd47be29491eea4e317dc93848618a4e2182781c6811e05068e03481a2a53306743e25297877600d402e5295808a3dfa895c66b22554a4e269868ea5230a6c78b516b8a3e45aa947c11525154a360288392a51713848445073a0e618ca871d0e318c54a269448cd50bd2312a944c5df0bc63132943c26904ce0a741195285815e02c430a528382620c02940d21f245d445e09791170cca35b293fc0cd011549f62b783870b0d483e907858ea24f14648934b7196e2180c5b9527b831e350c0a552798cc6195417f52779f9a1b8293ac4630905457e299855e856b2f6428f8bca83b7457c57b416782ce0ad40f481daa42b0e3c90a527388d211b419d52718ae2078c2c4526f8c1a08ca936c2c7067544f689e8c9ea4d7400c0b941db8be6099c0ed9268a3071a1c8c1526984ce09a414f8232a47307b491c526783963e2292cc1970326041c92c5265857e357a931c221048949862d88b70a3cf479c25f84c316d1497e29e8810a4bb043c441525b870e11ac24b4b7f8be217945bf50d78d06435a92cc07100553a46633851f18711c4675687111d210ad60868167056a065a925c0752495495e08681969f731a6490f8fb8a4ab109c2a6524f821a06528fec0a101560aaa8f7c16923dd09e613c822e9f7311bc7dc5063a3c60eaa6f7c0b3249d2026110831c856b49540f688090a5a14bc35386ab0be60ad462791fd0be644dc2b686830726359c333802324610ad62f9880924aa07b4296852f0a521a9c35581671ace0ad431e91fd0142028c06a913724623d54831833b09e2063c1668deea4ab202429686ab0be640448fe518d814646328fec2b51fae18d274acfd7056938ae75e8e2b04823a5281cc0530b0d3ea62d88bfc901314a47d481671f86202481c810d058647f2404cfa91f864954294852f0a5a202435581670be60b340c7833b1eaa44dc4dc86329f8702bc7e1525582ce3ea492b82ab0146495292bc167015e49560868529031e361c16a4d998fa23662404c0d7101126e67eb89b8a4a717cc2c4524f814e0aaa3efc03b0fbd3ea636181670be6492492786af0d863ea2847c1cd04613ea60c981971f52423a928c2211e1d493e29486c302ce461408683110586063c1a7924d83520cea925c35f005549261889204a48f2c742618b2ea48b07dc63047c581ba04820c6c2a504d1059e0b386c3031a17cc29781190d5e197c8be82d503d2022c3cd80cf0c7906360b3818d03d2012c3e24d8d8cbe46123e2c6c300de022c05280a3014e033c8e087c506a106360b38d8d031a35e2920c63508964882141c283046536362f986c31f8e1abc32d81810b1a36340b983491f2b3e54137523d8b9e089a7ddc029004a1a6419d8fbb01623e9e7d38172a38f14bc08c84970cc211ac2368f150b19462e8e3922f231548de1969160a39b028c8e644f78e9a347c27b831ea46b04bc7c48d6d245b0a1c100522185161862904c43107593c2610c8df082cf48240258f0902ce44dc3cd9237011548260b385f30b1a198c8c75203864e0d1a8fdc3272049471e15f8fb8a1fb0ca481250698442092a784cf090cc607a48c74f6196863f6431b46b38a521aca784c5f302ce3d82359c47702d21acc8b683e698f7471c63d46b38a5247dc1f783f102d23d22337d1c718f63172243d0fd20050ad631e92210c69059e2f982b52022059c36081e9244a41a20b3c2b50be64044026806f241248b411a9225056a15b42f99011009a01bc25d923d0a5e0e1c24684871b8e028c05380cf0c6e18f42fc86a322a606440ab81670056489c0b486671aba19bc3418f09228247ec5ce86b3175147ee8fd83290d6a480c40582210e9a48d2916c2b50be64044026806f245a4826920838703ca482291ccf15244e48e2920c04d0f8148b615a856d0be6013403784bb247a0e1c2439241244a371c06786370c7a17e435192270cce19bc7848a9082cf00940e7833b20c6059c9165241a4820ad2921c685243e199a920c5f3247f07a4808523d856a13c4341856d1b1a013403790b1067205cc1ae84a52477489c33350698c7a41b48345239820e0b4291bc0cf1fae18da91ad025160948ce2f8824ca4630d74913522d88d247da908c30101de199a15ac04d24220ad4916522f8d0e435a916d211244a18dc0268fd7011548ae2c486630ade15c416a9229820e00aa913c2c1058600aa85dc6692175487e162921ea44b01343cd5223835e054a0b3c54508d2059a910c42908ad487e163802aa43b109c22b521183d2484290dc289040148663a48172a42f19c478441678a8a14a41f381670a9a10d42138636a05f19c48175211a4220e1c7b983aea0a30c9c35b9051064148561c3810f2425480e90191faa42725c416a82c10055484602685f3241f0e4c2b78588a41b046416b4ec582ce06426f7cec5043237ba905c165031d48262978ef9005604242494d4d8a5a3532903c1e904d13e263438f88a40b043416b5203864e42fc190520197622e242618b6ca3ff0c5416b51fba3f62d126bec52d1af947ae07380e90ccd37968f58e99042637928fec33b031d47ee3598b3aa3f3420c60685b1182947de29483da9eb30ae40fb8f58a3eb0a6c7fb51f383ee)) (q (ReplayFast.packedGroup 6 0x240c7df4e238b7a23126e0c403118a16d4468498b8806226c2da88a692cb100c7d18d23125f1e5c2e189648f2f16f4201c4030f2e256a3d5c467259113ee1f285e30f5613ea3cbc0ad0046007c00b80210f2e3f741d988ef862a23823cbc0ad004619f445583ab09b61e5a455c4ef10e719f43cbc3150d29100e05680230806262c1d591cf0765100e201887310d62424039897f00de01c4797884900f222ac1108e0302ba251c4848f2f109201e447786c1015a01d4037802300e601c419b852524be0fb448e83ab125e14cc2268679115608847118e2107f21e5c25d856491df147c28d932090e7100c484897f0d823e8c2fa887311de31ee34c89838a4a1aba477c8d5128e146c1f28dc1115521ce20185f5121221cc4bf86c10142008c00b80710c6611343ee88ef00c6497c2df894712d20f9489b835912720e4a201c8731c4a21ac4bf84031e5e2124455832b0d8a260c99e80ad015618542fd90a11cfa1abc2e2852b0a4a23bc48e8909128e0e943368c7b02ba455273ec9830bee16e44b44e25915625fc7978849130602b4055806f00e601c411085fb0c2a39ac71281791d0538d67829146880702ac054833d0805370619385f91a4625a43358fbc88072354455832712fe260c99e80ad015601d403780710c2a17ec6e08ee71c6a39f499f880b0a26100c484533f8bf601c41cd86b90cf213e4497925f128d3d967b2850090e702b40118975002e008400f8fdd10e6169c360844d12d217cc839533d8bbe25fa6d4c5eb1b514cee03780731edd4ce62ac863c9d17084c10c82171d154cde11088aaa66b02ac999c0a9067913f623284fca663225c110893ea65f0c2c1a7487390e6260a996c52507cd4c86990891ca65707bc95c532981560284825532782f206ea992c023002e0e521cbc48d072d4c8e43389790442229a990c337128d4c7e237835aa63b1964167531b8bea249298cc5e30a46144a4d2c5231349432e2fb838f21954c5e1339315819e0222989c6ad0c654c46268853d0ab54c3e7ff901ea61b1b3c3935297818a4a5a985c4510c794c263068634a60f3f1c0a653058cf60cac78c4a5f94be429431a5101864e3bdc1a2821b22014c0e1938f16a603129c17652ffa3d600aa931c32924c51efe00d87bea5fb012404752fb85820b3a91fc5f7247d4a062fb8588a4ff4a04015500f8d32403a07fc0dd033a03fa020c04124fd4be6025879aa5ef3e9c1af81729a73119c69c52f59e3614ac26492e580a212423cbd00108c21e5a7fcc2b9063937ee2328dfa9cbb10d49724e0f9ff2397470752f38a5e125a854c46721513fe60bf8e0e901f05fc0bb8e00850b0a1411945d38bbe203c37c85d30c8e19047fc480f901e143c31f86b4a5e310941d846dd8dba3bda977c66d0a42144a976c7dd003a018a707ce0f02ee381a72ec17d1cb94bae97585b10b7a170c66252eba5d633342d68cc6a5d7169c2dc8cd2a5d316fc66652e7859a0d4a019c03300b94b961458614a5c7038409052e181c2058a96fc42d0a123f4a96ec4e10abd0876859821ca59f04549675139a2720f9a82bc3cb20ad4b6e017805ca5b3028c0588458a59f4b3c78d86c50a5613840aa855f029a124c18581af25af03bc09a51538846454a96ac5f514aa01e45ea52d180324b42969c06b00d2380a968c02707294b3e362852b09c23e442b246c78d8e1bc2966c5f70b0d4b2e35e8564850303240dd41d383a60a040ff529381a609ec159442b88560d941d951a18d62457615f8305009e0b42862c27f1a523c9a6abc36d07ce0fbc8ae858a85cb015c02c82e494c317d41314a5f8512081252cc12f02a510fe20b843e93171af494948e18cfe4682429d227131600aa3d1c52b089a1b0447044d790a6296426b87a314ce16f42e185c714be29945229125226e07940f68a37870a23a450ed2271317040c16847a389ae296433e8f370d221aa435d8a650b72171452f8a45079a38da26bc4d714ca170c18a8a6689af296426b831514ce16f42e38a5f148a44942f982c90622287452e8a3709d6113469d86c10f4641b4146898b05560cbc84385331fed296653085b10b6616b45338a4514ca295e18a86978d761a5a26bd0c514ce0c2434092cd14ca2ca426b85ad14c1135e34284d714b24b2c53292cd14ce16f42e38a5f148a44dc2f9836f0712295c95085170a32297452d86c11aad4b36184889ca5971a1415f88530b8616e42e28a6714be291418481e50d221aa43518e371aba3e1407488e889af1a148628a6706121a5434884d70d7629142e28a64a18b16c42e18a61218a2992933c307057e499c91a50c5860e214c2de85c714be291489b9125070a3c54093810321894b2608a84e509290db633083ef07ce0db48b652c78d3214a44924347865e0d1a962c1191aa94b0e0869158a5830cd41a552bf860a3e1295ec51d25770cac28952b9860a2ca295bc2a5256b1b0c1a85235860e48d2959cf6509f94a8625f92a11a594ac627c8e629a83332c2f68c4a807f032c6a0401586ae00fc00a52778062037c0bb80c102c649dc02e47c5834a127c3e252af81be066c0b14a0b877e100450552ad833e42da955c47d06f944be297810f225d4aa62fc902ea54f0e2480652a585720b82951c5f50d860a9431a52a18fd61e3c800529f8be64a761c48e36a537166c90d496f8d7e) (ReplayFast.packedGroup 6 0xc7223fc4bf08c20de428f847e9193041c0c8411b83ce046c16a48c58cda4792460c6630caa0bf245ec6ab032d22e60648abc916b0d5c6cd48b19b6a36e483c8c14915b02940ff48a78592215a451c1d30e96099a44fd2b921491ed613f87b491374344360931290b310bc13f88588f170d0c3c5489781e203cc44ac5970b3a199a42fc19f10bd224e34281fb0b3d224620b843c911b030402e488584ea48f243fc87d0ac91b7619386dc90fb1ab431e48798162028c1ea903300c521be2958496876710cc1d94867835a04d2432c3070e95218e20b83eb86ae0faa06cc06101b1217e20c8f2c90b3034c05a485786c635d242ac0a700c5214606586230885213688f80628dab09d411386d50c1120e61e78f929067383c6fc482d8956129433341338266209e34384b890372e1c5bc8dfb17090d5605c83548f2f0fe421f85cf0f062a0c1f5443f87f210fa388c0c5078a110c2dad09700b908362da8213041a376a2dace8d042e3782282c5051baa08446e945058426086470b44f7835614147e2444f841a084c6ee4403889e3a2c201844f1d163762227c215042e08346ef44038422375a19ec32f064e2682177c32d065e26220b0c0d31f25057e0af881b02c2223419684030b6a19a479f82930f2e3c5a0b0c0a10156206c0af82350556100c38884f710ae17cc2da84f301520ca40b088cd1192179489b85c706de0cf43cb88ad10aa20cc69d838908c6363c183883882c3057c11a84030b6a19a4149879712064c0a0afc4f702be348c426415f89ee057c17785e31a46135a0afc4f7103605840af82ef9a4621920b0c3271a4621420afc81b015602a419e85b50e22100c2e387970cd2144480587a50a26202c40d885709ee19c469a844f02ba057c4138f2f1181057e20185b50e2213dc42b881b0b8e1e5c0ae815f105a0584334851310161d6c03a80652606480c86f8f8704220a3c81484f91caa3b4c75482ef027120b633485130fd61d6c42a9303240634b48788299098a4c340dd444f889e20b442ac8c9115a4a7c45a482d80ea01c43bd86b50b9e39da227c44f19d622c43bd88238b9e1ad240dc7110b6a100c3348fa301f642a485881151256208c432881b109a215426b815d08c620a62f1915490471c447d184f701f642c48548115105a24ac42b85b5080619a442c85e51052227c411913711220dbc1f2910690b31c447d184f701f642c48548115105a24ac07b88570b6a100c334891512da118c89b89030a2a0dbc86e482984421c447d180fb21620c2c2da807500e601c475a8e6507ca057441448578b62100a421c467226920e625d80ad0152152c88b890a906f0f2c2c34833911a19a471f886e8f2f13cc42b8b3d11e113de3cb84f68b9719a478b44f78e2216d427984030cd201bc0388961106e2314419887f0cea13dc28b924f11e113de44d82b9064e371442f933b051a3c5c1a286dd1fee172c27b875a9067226c2798307057e42c441c88f102ba20ca41bc01700422592419c0ab01520cf46a891ab12451c46201892f0b6a348c6e091471e56210a2dac5b5066e3b9c2da8337080616f42e385b1126e237494f893a8b6b01bc03985b50e22348c2fa8e232676099c73e828d03ba215c4a588331f5a0c9c44b88230a5220da42bc517105a20de0868c9a9067100c334850d0e7e4c0c44988a32122226a388c0a10156215c419892b05561c42419c10d1e5e2484499471190ae240c201807500e220b441b886710b21c44431883290b301d4038886310b1219e03888bd116a22c492f8d9311711c4641b882d1206100c03a80710e22218e2928f4707d91c4647a80790e2121761838d608e23225c41684030cd2143c0408511201601bc03993311dee092c43c81dd0e2120de41b81dd0b6a20b448184030cd2215c288900b00de01cc43188c112a222641108ef710fa1c461838710906f21744168903080619a4287808111f2254444c883700f241a242bc5b506221b0c1a9884b216224ac41692b903ba42a407b89030806005c010828d03de221444a886710b22154487898b10ad22568588893112e243c4c58894910b42c449f8915121e262c4944867880619a492845b58806250c20186690b6a348c47e8e390b86246448288d1114e22144bc88670a3e0c9c15c8dc49c73348c0378073060e42c46e0890510864c8c43380791c3937062e1840291fb16d469187470806212c85492b9216203dc48788fd1256262c2e18918931719a423084bf1a6214847df492b9f5a208c194881a921f0afc34c846f1aba499a47ec4030b8624aa2dac0170042243c47e85b512cb212c4b2932a8b6b147c4c585b51c72100c334807500e214941f686712349262e6e08327131516d62da84029b2719cc7d949558a5a475a4a5c5ed0bc62582490c06f00e2364a485c90b097e24822dac9550b6a252a990c461097e12028a3c8672646380c482490f880624642da890e9ec73bf47b18ef6a1534afc4254e2388063e8c7114e0380ea01bc039807100f2388470183e502ba228a49cc6c112713eb61978331065622344b2884c91e33eb4419851b105120b6416852111e120b64168fbf8a3e20a27dec4dd1ae1231e1c488c71f4923f620189050b6a23f2773c4031287170c4a14e83871242a2431c4030b7a16c442f912510c539f620185bd11f9389626e90889207))) (q (q (ReplayFast.packedGroup 6 0x2ac1d28e59016602bc2cd83d512560f4c2ce8597073e489c7d3847722ba153c0a78563062a393a928c1cb008a3f7c1cf924f82be214a926c4290c2924ae1e9892aa0ab1a148134f6fa0e240347b786b092570f3c0e58045253618dc6e5874b04f644dc2ce839f0d62409c49590552665470e0898494a04f0afc8134e5ba13e04dc77a44778d3211da72ccef9259111de333847588ee11d272bc52d0321393e72b8e4f1cb2470c72d447588ea00aa500ca010b86280a0bec03702f948f61cf8fa7112d48be14d8e8e912f0e7c44b802aa4230c441a54ebb80d601b475d51e5865e1e528f1c563265a153a8e8cf3710b2427a73ccf471cf1470e31091b69b4f106c6d351b98a4a1af46c54f3d89123cf28dbceff1981089e0e38273044d30de86c8cbc8eeb1dd461b51b188ee03d28d2cf3b23c5466624f8f46a31706a46704f079dfa3c1c6b4517fa4123cea8bac4c3149522b64568062a2bb010c97f51558a46147c4df4a698982130c5345103a206148428f89da9623011466e4a27a5760cc4513479f815e028c0d68b111f8505f606f817d0f3d3f967f2818ea2a7063c0cb85292499451e7c283389fcb3f941ac513f8d5a1aa42b24f2b8bee3cac93888e889ef141c83284f7092544d632c86630b3d447e8d88a970bca332a88bc5e90a2144261bb8404a20f19ac2f392ba93cb27947ac50e78852116a86fc21520b1437613680c70da5434e2d889c88a871d6c3f641338a8604ca795c5871a4a07ac2c749878a42057423192b32049240e0ae851d130d0a1e48182871e5523fe23388fea1a314447fe900b0c963eb23bac523140111be237877493672e2429089b2a14b17241135095a1a62eba3bac3db08de20446718774a0f303b44334d918cc6196432f866503b241ac142859e87cf36441f344a3a0f2133c27284e709c212ec84a907909c2139426784e70b8e128a84ec5bd17cd128e65f82ed075610c468e84bb190a44f461c867908ca128a84acc0317ca2ffc5e5867108ca14d4251c4a31bf541e626784e507560bb42188d1d09c22fc426784e507560bb42188d1d09ce13842e38c9e82270414089802a9f47066c7d15069833649da69ac0351a69048e0ce81229d5317949314dfb8a3637ea01fc41b007d1ace01286b290c70fe443149c389ca3aa24b9c6c512e5258636189c290b30c3c4b0484d81a6213203ac07510b140ce05c92da94c30a94530500982ee4aba7eac30b258106362fa818c9a3b149c68e4faf80ce4b4a3bcc46725e90d660d38fae85bb034467342298cb6194c35286a30c660f4c2cf905b0d32400c0b98fcf089a0e942a282dd06b2428483582370b9e0f4416d877904513efe33690de880b19b42024fb7858e48427d9c5f524d130f62f68c3c8c8f177c32346b380321aca7d6c327063d3b162948ec4858b0b1489f49058a1224127bfc04f1efd3e8e05d93269e8f06849714f3f883a0fe482991d10edd3cb60d48d949e57195c84e4dd98d7e3762786c35d1fa9375608a88fc899b13346ea4ee78cfe13343474ba58bea2e92766c6c3055217cc9854ea982260e2c24a4d318cda34c2747c67920b23fcc35b47fba5ae1fec2494d198d8a14b468c8d4689230e0c2484e8b89c23dc273ec51d02ba45fa732c52d0ac939560cf86d288bb1ad422e862497770cbc9484a9b886a41ca1a6c6c3069917fe54c85fb0bfe0a5c5dd4a9995362a6271fce3f19a6180c66a4e3f8bf617fc6684e398bc217bc51f4e23860e214c0888f84849b0cc403c85231e1a0932369c06b0da50e5e02883969c2f132429e8cdf22a61572707c56d226937e635d8db49bc709f46efc2af014634ba6edc309165137661898dd7859e19643494dd588ce358c248805106ba0e526e9c10d02a9347e15c8d1e9b8b07748244dc1a4ce4ae2363c03b06fa1b1c03e4db98c06470a6dac4db1e392306460859e9b6306bc2a64da39ebe4ad26cdc51f1ff9209e4139256933f06740dd48278a5214b484a46298c5618a43574131904e04c46d849879f0e202c3a687a7236e0c7a4c2c99f130e0c9c4c2499f865a0ca44cf4d9182d605c40d583da916b107c45a4d7596be0eaa6b0c41d0a7534d61df8cffa55a3f244464cfd85023edc3dc4cc5883a368a64dc193009206420cac04f00960652074c0e921cd2e1e2a084250ab92e16360831120110c762ea8e6106392de615f8abda4ca46e24e1c5f5201d262e69292cc83070cac67e818292f307a4909496d81ca05b247cc1e90d5a23e46c882d4916311dc23a8f148b83489c7d386668b7717c42f68a7e8b5f30bc2f88a86885f10bc7e945a5916217042d285bb0b5e33122d2c5c1199a15dc2e085a492cb0cac679444f889e378c10b8e8e92c313bc340869492a31b0c2fa8cfe92974c7434a4943a44e0b5249fce3b0b1524ee2b69174926f457495c42d3857e0c1c08882d2925f04bc26a892903f624cc1d3892e92670c1c594492f860e24ac027804502a124ae01581031de924a615f83071f110ba617481fb1fbe4bdc917885692470afc2b6918b2249248695c87d092330cbc19389a2922b14844e1490f8c3e3b32482c1ab2331240e32b866505fd0d36152834c91fb133c6b148f9870e0e3c2479212820f0b0c0838d7e91eb0cc42f8910691e30cc42f880790a46442246ec5f70b19234632a86571a6d233611082b90652) (ReplayFast.packedGroup 6 0x26bc1988a349793146428f8bc89e4b0ca4679457d864e0cac4d7457b8a42147c4de447f8a1a14443c8900b0af62d945bb847f16d115ee2bd82211dee2b44560847f158915ee5e88c1308fe2faa2bcc521138910163398461057215ec2bc857d08093bc66c7864919e53bb69238b24922b19d467948098a322452345c32910110c6e2b483e508c60de428f83271b1e20a4861868b06353bae012910a9dcb0ca41938a3481a3034422c4ec397c647246054ebb86f22d9a744c117245139ee360910c9cb707a42fb87f09c970c446a34e2b8d8633da709c6c506a5302660482d49c170464689866525e5358e08c8d130cca124a66ec6c31ef133261958e7c930f0cac4c341c1857207d417041bd99920b52049c1c1012606f2664c665211130de3608f78981f038427981629813199424b4b878232219254cc4e5151f3dc43328d1293db17e4783457b8af6363a471ce9b042637a2456c19f0375087e08c821f25e5128e08a8882891714ac7de4185830a27b47b682c30cca22b408a8d790622122c24b80530056496c66e448b830a238c08a8f6d0cc622b46bc86ad0916161c0f7801d09450d361a68cc70c2b16fc607434d8b66169c605429d85d6052a0c2cf6d022a35e40f488e309ca19640c2829d254607fa14ec31113da0a741a680a3014e470430a434d822a0c447c28d791eda19640c288e309ca07a42678735069a41e40a5434d869a07fa14ec311053a0a2c1a549ed822a42a2471c11506223e1442581151af23db4332849500a60c441618659030a22b4471802b070e27b40ff4a7580a63372500c329065626224f6c0530b0207ba485c5bd163d238e4e188b190a60e0c72c48ad85823db2271c38909c61a3c35486ab11c52196297849890bf195432b84e31a6d12268f584891efd21562b881cb0b11213653a84bf14d51b2e02180628b5302ac594459d93e614d44f6428785a6018a103c1df0e363aa20ffc1ff0b7a41fc2e38c0883ff07fc9748c1483ff16e483f41d58d9605ca0b5c0ab008e0f3c1ae816b00c6029c0a18149075a07fc1d5416b86ba0f3c023816b03aa081c0fd80630142049c0154207808e0f3c1ae816b03aa0e4c10383ab026e04fc058813501da4b5c24986a71129081e1e7884d02d6075402380ab07520a1a0eac3cf06ba476c1d684b7096202cc09b812f040e458c0ea86a711f905ae1e7835d015605ac426859d23b648241d68f61016602c4103916308ce133c7b984b9068219fc5c387bf20e249c47158a8b152216a4547459d879e05ac426804701562154143c35d072616742cd83ab08ce133c0ff8105050e0754144c15f00550a1e36592f683ff0e4c6b186ad20220e520b5c047079e018c1ae83cf210a011c05080a7243e0eb41d582ff03f6165c7cb892a815701140e580ab00c622b40528f990d0a028477a82bf060e04dc82a8e231f2e2d7a09cc06700da382a055c0ab0286217c84f8139023a072c1008287245a040c057810d02d60b2c91a828907a610ac05991e32436219408a903b23a222c476d81ff1d86187461b41ff9c7e0d2c0ff861f22ba12fc76b48b183d24baa432c0ab03960f3c42f909f028604e408e922d24f204346e6903b008a3dba42fc0450156072c08185ff82be17fa384c15d235517fe1cf802a8ba717ec2e94289828a02aa0ffc5ff15320a4c5cd413d897e3232055d251027a0c4405540f3999232246518dfb187d02ae09e81cb10ca1c2421b82c9008a03cc72d81ff01560a240a48315074a18dc772859d0b2e11dc5d88c85169e330489e922e88f30a4c14d8aa284b719ac3368c6a81e704f40a480f284ab105c1ff843d208a01fa0bec06b00ce01b471040f388f2011407986b11dca1c2402281cb027a0b247ef83a3073e3e9c44a890b1ea622c41d2929b046a04e402b83b502fa063c12d8255060e3aec2a281ff1dd609ac7768e891d921874063885e82fb41c45008e7b1c6605f47254a01817e0324709490b82be11d223cc13d1fbe01140e58709086e12ec45883a525363b94344847903221ab4355852f0c66170c8db48b1874601c491e4479827a072c1e782c90e1210dc25d80451fbe0e8c1cf8fa7112a4a6c07986b120e211e424c8ef90d5a1aac03980ab265242041324479a0e21c2421b84bb07460e940e5929b1dca1a2409e8fdf008a242c91e83070e9618dc50040f38d1204f41e782c91fbe38dc89b81e90d4a1ab402081971de2126477283a5073e2254458847901e628064388a0091633bec4584ef1829204f2774c5f51a753b963848437027a072c1e782c9008a1574792929b112a141c77486ad0d5614b471b863320e21ac49498ee49dd30f3c3848437039601146b8856503224a4c3548e370d6241c4772d0c104c939e626e852b0931396e09e8fdf0272047482a4e499df2125a384c3d30e1131f62de8b94921f16f463e4709808a072c1e7813d060e07fc0558e5902720e9414480b320fa1d2c18a814905923f7c31b859d0b2e48f423b8ee90a9e1c242b1849f236e243c778492ba30649fa384ce790e121c0472480dd21463b9209ec1cb008a0b4415f81ff0156393a09cc1cb008a24ac09b813d1cb60b4407682bf03fe04e442980af074e04d2495c1cb125648b492b81431ca1495e49592519dea427a8aecc6d0b6231d2727c39f244d24ae0e583cf24a241543a5804503fe)) (q (ReplayFast.packedGroup 6 0xb94210833d18050f9e2fc92a2867b302c592833d139e11bc5fc896114aa17bc23486990a560cac67692d5182608847fc875101021be41f3824a88df14740ae846f23562fba237c4c9259e23fa19ec9cf17c611bc5fc85250d32148419586c305720cf4676901725aa47245ea8a55182608842b48ff9063a1d442fc80810dee0924889841288df0cac15c866b0cf6057423190250e9e1d542b48c128843056460182e503fe0c4464d42e582b2300c0ac8c0b03fe1b0419e8b77164a0c9c3358ad10cf60b9425d846f139e42a45fc852506361484210446f8d822c945bb832715a219ec296831b0a7a141c5f1431ba2be3ff2172c15918160cf45bb8b25064e19ac56888eb11da0b944e790a906362fe4210d05517c50cf62f68bd486371484193866b0cf642a48f28f17260a14347fe81b5036e09c421087910e0a472480042e583fe1b040ac8b77164a2b4460985071816178419382b90cd62f8c8518bf90d3240fc52a8bd50a3e397a0bdc53303e105660bd818502b107c629581f0844f132447f41f18992157a0acc33d03fe05ec18d8159044e242c1728bfb189e11fc15c84bb0cea19a4237874510160b8c17085a31efa1ad408e81f117fa14cc2fc8f3b075236cc831446f9e0e4aea172c227121616f417244058d32149467642e5865619a45ed8521097e2f9c1729025179a1c742e685f1170a2932113c4bb0cd226fc4e389a11382271415c89bd0af617b42d189c921022e145004159867a19d40bd831b03fe186c69687eb0fd21d343a1846f12160ae4699832b242e384417090251ff205642028bfb044e11fe2bc8bd8844f071c21081a50cea19a44b290c10bc2089c36a87330ace3fac68f84a10241101669687eb0e9a0cac7fc902502ba055c15c87e90e8619d41708d33242e108470881a50a6611fc202852510220bb41f64405865619d4334880917ae259486084050bc2089c29d86d10e7111fe1958bdb20fa4bbc34c85250bba33b2237cd2d0fd6271c4d092170bf24a8c4df8a01131215ec895433d82f60c6c5658185132e2b0c2908671154e11fc4cb8ac31a322a9c33484bf08de2b1c560846302ba20a4566417b863607fc0bd8f610a8619d419e8669159212ec37d84bb0b7a14ac36089c70abe14cc27b890317e62dbe23491388df714ac360833d163e26842af85330df62c5a564c807047714cc11d49af8a564b722a1c33d1596265c5648543097619c433486c10a56157c56085330df717b42918ffc8a87201c2998ac904771384360852b0abd05ee18d81ff02f63e1c7b084bb067a08ec2de82b917b62dbc25f8be705ca40943a7874d0e82150a172c15724be41f211dc33d163e2c6458489a10a42442c0d1c6c10cd2144c78b8ffb10160a342998d690abe17e4356863482f70c6c19e907f0cea1bec7b587eb0fd21fcc3a6878f0e861c7c403921708422c7415c90251ff2384417282e100d2068407081c704e608ec4d78c8103460d140bb817b20524c845ec49af8cea3dac3f58669135e26cc5b389652256101485290471e8d1bee83f8675067a34b440392170fd61fa43f984210e9a1d0c38f910d057240947fc8e1105ca0b840d081c704e608ec8938c8103460d140db817b0df6259489590752149449e0ab8669135e2d9c0ae852116d6101492f8b68847734b43f9871f100e485c21087eb17b6271c5b792ef19020d142e4823b036e1b4a886c33d163e2c644d092ef221717b458b507f95962a9c4cb8ac30ce2148423fc47f12c9326e2968e131a8e160469781b10352406c0c98c9b0f350c6e0ff831b20fe12ec588c10d062235e42c08b1102a941fe0ff831b20fe242c15c8e11023a43ce08683111af21604588814aa0ff41fc56450c1865244aa83fc31b1f0e242c79782b91c22047408683111af20a747094f878b7a2b2a18dc31b1ec12f965f8853517c90c6e0ff8fcb06363d862de8bfa9e0f17b45e5431b921607fc19c831b1ec241fc7c341a385723bf469981a31e0d41fe29686c10cea19a483f8327144a17d480b869902e62dcc5b584a90ad2118c68f8e3c9ec33d847c3c52d0d8204340c88157204a1d3c38e9041102634b47c384bb22bd0c6e0ff8acb15922a9c18d8fcb8d82141a18dc31b159111fe2f68ac086372b0c55983270cd22b342f0831b0d3240fc50d8ac11f96147c1ef8cdf08fd0c6e2f08ac30cd22b1c18d8ac0a0ab128c6014cef89c241521f3c1dd19de25c41ef83e6a153057428e8e0c86a31b141a850a397c63b0c893453d8a3e2f52237c4bb03b62b14292853d19be0d942375089a2aa2f120d1cc810fd61fcc2108e110e9a1c7c8128ff9068a09d406381a29e5f12ec18889729a332a9c195899687c70f8c40549739e5e34644b9507da1e62fca404c80920fa26fa840c67b0a263ff43a2880b0a660b8417186b503e204742fc91a4a0ff2c641938b66938327044df507d8a4214745eb50558a5a33940c88fc706b20532822c1d9046139269688e48a077146c5e54fbd80a63be27d3c293049930261838c089f3316c46024c09822a3e122bec9c50a462f2a235c497181211b423581e71e510cf619e857d16113dc629781969edf078477c4f6d8a5e04646b188652112014c7a24f61963e0c9c5b74ee584421b72512cee516120cb451245078a5e3a2c08784e10abe141c0c849c1939e12fc4e042ef85de) (q (ReplayFast.packedGroup 6 0x26fa181c12b0ff20c0c946858310b90c0e095873115261fe4181815f17ae315a237c5c708dd2156229844b145d0d26344866918a6171c4e085b1149e2f3c2f2824c860717cc36085711d721954331885506060d249208cf686931b041a4827d146f0aac6f7845320e52816097812b0e621b042f985a9146e18f431985490d0e17cc2c38c5717b22dbc5ed89b90976281251bc5f308960eb478f8d3e8213042497947319b6604ac51b87309b9f057c7b64a378be6057c1838f6f03da07946e78a3720193dbe183858905a6373a7b6c8e91a4a161a7b0c389229d3846708851f0b6230ca783c78f0a2612145364eb98402486c8a14c81871213946404e2b9c2212fc2d88c7e9c2316c46304dcf82be2f640938d249b6704ac39885f31aa338dc1c2912502be2eca0fec6850c1a07f42cf4d33972612fc5c44151a3d6054268fcd2d21761fac8118a6c8ff317cc80687f90b111cc63988d198b8e3ea2659d10504c9326e055815297b717cc3318bda940b1b0c1a48a05242d320693e815f0b0e19842b891c297b3198c5ec4c3b830a13c25fcc15f0b1e16241c78d2497e7057c692885720192f6e2b883032436372c31a4bd98caa21524dfc5c7137d2f5e0938f14979b040c78a4bc99f220bac7154bb383ca388a42ac30110aa0bfa5c2c57102252dbe2b7917e90ab215491647318d1204ac0b385f3226e44945b7862780a615b4342815f10ee49f48a5921f03f6189c0158ef9022642cc3984b6f8d0a04ac2b683a9226e449402985f302be04bc5b7927d08ce133c69c8fb9243e46540d882e896df16a409542e9825e1a146a882e906052a4e89b912510ef014c3e045a9a24a44dc205c053074e0e4a162c32d065e263a13cc87700820f72095c2c5170a04ac0ea84eb089a09e42fc85a90ce216f42d88bb316a20c9c35a88130e3e21fa13cc12b03aa16a41628b85089a39ec31b85dd0bea09e414686691b3216f456485b117662d446618a9320b20c9c78b82210eb63ae439b840b0491288e33489ff0b7a16c45d9930316a126162d88bb292172614485832b0662288a563c029003a07ba2d4cb6f066a2e14162812b03aa0c1422691d7158e158c21a85a8970b04ac214c5bd08512dbe16286c3265d2b262d88c3a93ff16f489644298b6232ca0eac5bd0b8e3e62095c1d5058a04ac185815f13fe10a43168fd5238127fe09582c5061607544ff833515912b360a78153008643aa564c15f084a47024ffc2c502564a8c34289c683ab0b14095830b13fe0cd4563860b12a224dc95c86b103a92b1e361815f237d27fe342812b058a25444e3c2bf060a4ae48d082fc937b0aa431e49978d86057c7af930901692626051919082573024095489b82363dba2b9c15f0b3e19842ba85730226226a4b2d0131f2925862de89fe91ff16f464b482982ba20a244dc3d107961252313cef9248504ae09582c5074a226c31381b102be23fc305896091ff189c0d883a302be23fc0fe81d48c4f0c1c15f86850c4e0bf24b0c60d11ff15342a786c109d6111a44dc12b0c4e0b1409583a51136168c0eac68502be07542cf462783f60e7c313489ba24221e237ec6fd05f921e643c85bd18bd21e62de91108cbb006c0f382d500923eca27bc32d145504ae15f812b022a4172095c8ff025617e44c4921683ab15d443c412b91fe04ac27b86990a8a075227bc2bf0d0a13dc0fd8b5f0c4f057c71144f7857e1a140af859f16be15d471141d58d1213c44c48699132e373a095c8ff025619740ea85330bf20b1429586c102be40bc25d8f6d09ee2dbc8e683f30ffa15940b986270aa91976095853311fe262495481d582560b1436082bf11fe1a140af896103fa271c1768d7503aa1a940b988010c6516a636086ad0aa218ca095c2bf0d0a057c095852b022a1384945885d0932197423687bf10ad04ae47f89890b4623fc0958307058a1b0415f868512c2155c0fe89c70b5226f243cc5731c4516a643c8d7482570b1415f868502be21f444d860b0c1a02d4183812b060216a40a9489b858a1b0447f868512c207f4183889b12c929361ae914894033e4c0a649c78d82029c225904a934f16f44d349bd8d82057c05a84530ac1265e2e38be49313171c2de8be7097e2f6a43cc8790301259643e814f0d96054a44dc15f113604ac229844b0169258689a859f0cb615cc6ba87dd0166029c825490b865e26122abc6c10d5a155c31948ff91fe057c4974903a5ca124a47fc5c71ec121fe3608345051a21fa43ec6c1210e114c43e855e91d7130c5e448118d5a1aac31a47339efe125a0b8c0e502e10b162de868925d61a2416283a503fd0b1634482c525d5141e2f8824c858b170c162850706162d543998c892162281c344815f03fe1b142758447194614d41958902858b1a240ff85c3176e32248588a070a0e057c47582c5194614d44088b5491d7281c63484bf0a4234b43f5878f2642230607b8ef491070a4c82c44478a4a15942af853f088d1cce19981fd0e660d2a408c32f12050b1634c84eb08d2220c43082c50706044a39cc5210a3227d2399c68504fa09fc46046fb82d246c22d1c5f9242d15ee09381508af30cd405a45438bd60a5c981453d857e3bd41838773059d141e2e18cb489430cbc977447188e246ea237c57b211110864e48331149d0cf64c4852314890b960ff815915a2) (ReplayFast.packedGroup 6 0x2f4c29189cc8eaf03ac09581590be649f40ed83a90eae0eaa475c8eb148a178c52848eb8bca17c45e848578fb6276428d89fa8fb7148c28e8c2c8eaf182c6f784250c6d11fe51e8bb5119a2c3a0edc18501d7056491f847f01d6171c2e18be081d711fc0ac815f0b8e215c3ed88eb03ba076c3ab84bb097e03ac2e183a717d903ae29681e51e2a3a240cb81911f8e03ac0a6475786c616a409585c3159e294c5e9851f1b55076e1b1812b10121d5c0ed90e08eaf28942d48669056a144c2e68cf30fd61c6c33a8a4b0eae286a475c7db08fe171c42b85a902b204ac8b3901106de29044df8a2513ba23ac47a49dd944a3bc428f8b65148a2f445608bcf162d26fe1b785a913ba12ec08689be948316a415a8a251482076c77847db88fe171c42b85a905de0d8c2e18a53139a4bbc14987da94972b3c8708efc91eb19a4948836290af170c095847f0b8e2b3c0ac88570cea294c2d488f518023cbc52985a917a6147c7928b2291eb07b40f2815f139a13041988fbf17b62fb242bc47f0b8e05645e9851f22ce0dbc52985a911ea2734520835d10ad290652985a921c23bc41948b2291eb147c6088669066223d477883df07ca12fc8708bf719be2fb24eec9dd0a3e31245328ad717022f3c59549dd9de227064e08327065a28c24e0ca4106522c4a475c51f0a2e12fc25d90110d5223ac6c58bc683b71a240ed90e32402292c14b8ee51dd926fe89f922519c9215e1c9928d009a33922d4c5a91822179452944c38256130a2d4c5df0bd62942261c5c3159d1306290851f13b111fe0ac923f0b52056489281dd226e0dbc3448167025619a423f84c3075226fc8f38a6d0982291c7d38bc4898319a42608a69078627746fe8c16898705642d4847f0d12059c3388f6b0fe61c7c42b85c716ce4584523447f8b5205640958689075211fc62991e7189e130c25f89c088ff05642d4868902ce11fc42bc5c705dd11fe09581590b520ea489b85f308fe1b045ec447f825605642d483a90ce244dc1b7868902ce3dac2e387eb08fe2ef43c79001149217945f543a9a24a079489b805302be15b43418b7f07520ce497b866708e6215a4e0ca490bca2eca2d4c159224a44dc2f9812b0cd21b0c2e389c10b522b0c5e48a4717be2c6484782b90442397c11b8d00938348fc0ac45a98b8e1b0c0ac91370d12059c2f9812b0cd216a425f8c0d1382314c5eb8ac514922c6c29085f90bca4c12606c159224a079489b805302be2f6e1d3831110a516a60ac85f30d8644dc2d48bd98b462f5e82b86328b5316a40ac4bb3897612fc5628a4917662f1a5e7c2211ec52ef623f8cf297670cb428f81a2970b41842cf415982561a242e3815896ff057c1d39226840337341004b758b6231b251fc1fb05f928de025804f032d289e14985ca89af2dfc26b85e3147d28162e185b117790c2e2d8830b199e178c6224761a3ee338a2bdc5f719d90c2e2ef85e918850ba6619851f18c104ce8b98c6482573024099857b0a7a0ba4095815f126642c427581e924ce28142ee830b0b8616c46368761191a364c6224a058af604ac49981ed03ca04cc29e815f1b9e009c71148098b86171c6088b230442294a2bdc12b057e057c183893303ca07b42bd86a51aba0d9c429457b825615b449981ed03ca0c1c1748587101213ac6e783cf020615ea404c5c3025604cc1748a050ada161c1b786851266079415f815f03da11dc85885c710122f849508bec940b24cc18384d5025e326c494430b8d5a1aa4185840c8e63404435686a922ce1594856856085d30ba4099873092f317dc903485d87121fe40f281ed1cb11fe60af858b127e15bc5c24733815e028c1574201840209ec13147318b861a762d88cb88c4f057c78a453d8b8e1a2484185b118190ba609582e90a7a0e140af8bb3126514f6095856d0b160ba40af839f17650ba6095923f02561a140af82e90d4a24cc15f8b5f17650d8e2e18b7485d304ac2b686850266057c808858705d202cc05382af0e6a0afc5d9836306be3e540b942e9825640442b6858705d242c431342e982be0e9c029921f07263ee417490931a710c0e6a590e6826704ac0af813306063cac013853c860704ac2f981330d3a1cc473d8d3b0d82113483683031fae0aaa34ec12b0be635440994303825617cc0998937257e4ae40f281031b9d04ce398812b0be6057c181852b24fa07f40999271022625e224bc52b086a1582099c7310d8204ac2f981330c6617e4181852b0ac2159429984bb205d11be29f856083fb00641c781fd17f104ce39886890256059c21b85f3060649f4295815f026611bc1b785870cc215c4089849688df19a423745058b622f3a0fed27d02be161c330865b0caa1cca099c44b08a617cc93e815f0ada07f405a83ab08ce132409944858a264c642f284d686070c0c09581e9060604ac2f983498b1e1624907866300a235fa181c12b060615bc8068029003a17cc3448167011e1cc43608a931d720d2467b8f910b8e16c42828a4f179e01e44e4434982560c0c2b7900d06de17cc39886c10d12059c54986690692392c6f79073086e11be2e385b1149e2f3c6fe89c886931a240958167140a1cc454985f30606007490781dd051a0d242b7900d06de11bc360827d146e1b0409585f30cd2057c19a92bf1ebe03dc2258e3d0f1e3c1c242869d144e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fa619789a68d670c442c0415990f219c47b587f30e3e03ac0ac8345212a24522d4c10901d6057c2d485cb9e5607a43c7810305a916a607581090bea0e942148363889a1b04839427993fe19a42e681d70df64a941088a2281b3114415480d8842711444de41fd90362e320acc3451365042607583630b9605642f9815f0a5e4a9c1c481fd0cc2042469241598b960d8c2f9815901d6084c22686c11cf634ec8398435203626e2109c5cb06c617cc0ac80eb02be0434708878f22fa461416a81e51b9e084c5468e2b08e604a413c85b1175a0c9c5a442799c5612ec7fd85330b6216a413c8bac84270d8c2e580eb02be1e3c8be85f3021a0b540f28dcf004e1acc0958159213e461419c85b10fd2201c26c81290a663aac79d8213201a0f3c6f847e9900e435464c478f8cc60b04161873d91d2403237dc5bd0b622d422e5c15906c603ac4aa842886c705641b180eb0d8211348eb86ad0ac62a6c73d45058b7a26121b1c36301d6141495383890cc24b221b1c36302b2242c33489e1151a144c3ad85b1175a48dc54545a99e763c84806436381d6141418885f302be1fc40f681e506c6373a282c15908510aae8c581a9049b1cf4168415981d605644aa812b02b20aac7b9852f049a12ec08c8f710a0a010405187fb029914164328dc71ee112161948b0c849b0aac0ac80eb023219c42828f6b0fe61c7c3f48f050fd61d3494f86b5090a17e41268345051a264226bc38b0706489a155c15901d6255426b912501d644dc1c281590556057c60f86b31e29135e0ac80eb12aa135c0ed80ea89af03ac0ac895509ad14f6569851f15b5135e2d48d2d0fd61fcc3a6871f090a48dc29e448582561d5c29e8abb119a2eba155c15905562554075447f859e0b5c08b922687533a2416a42c59d12489c16842ab8a0a03ac09582ab151a0b141d48d33109a0cb451342c5922a09343ab832914750aae09581590a0a03ac0af85cb08fe44dc89283a906de0e341c281e500561acc242812b058a44940af9137070a079474483a90be60aac26b845113da18da26bd12503ca44dc1c2838d0746057c05a8dc70c1a204492c42ab8556033c45e8bd885570aac6e3860d117a2f5a242c6711ed61fcc38f87eb0f1e19a4289848514da135c818923714e5172e282815901d6057c051847f226e172c892447f952a1bec33a8f6b19e61fac126874d0b7a11fa282c15901d604ac0af85050b5217cc1d19137224a265c2e5c3851b8e079478a8e89241516a6095815907e203aa282c0a50146029c1a08da287e31b0c8c2831121e62c441a784d920f10b16162832d064e285a162caa50652286213cc6690a223c1433885cb217a1ad2126c32d064e09e20acc15901d6093494f848b13fd068e34485bd034509360ac851701d6475c4f041a38346307429189e28347148428f89d482b3068c485815903460b14095815f075203ac1d1929f049a17e430685a9016a1b0490b84bb10fa111c2a7424d82b2068c162812b075203ac1d19137070a0fc41b7929f0be639ec5eb854d0d5633641f6850504990b1609583a901d617cc94f8fc31a760b142fc85a9a42e14164268d33151a289a242c78f0a26400453642c58be615b441b8636834705640759125226e0e341c283110345093633490bb1a3e34b4536846308c21fac63c848513d5068e0f2924e82b3056412685050b5226d416290bb0976068c4b042c58b7a0b12126c0eb049a202469d86ad23ad20261268159101203ac4c78115152a23d44c8c4e5102218dc1e58498931f20240758a95122b076c85d480986620cbc2de8a3c849b0564485880902b204ac19c890b1f8603ac48a811509ca35541268fc510e1245614680eb074a21e485d8d2d0fe61c7c1a28e39175523d62fc86690ce23c62404c0eb224214cc54a8ffa8eaf16f458746fb825616f4579415986220562282d133132105660c286c306a605643ab86fb01d605642d48a950a091bee075815903b61bec3abc9a7065216f44c746fb82b216a454a89148b5304ac2de899a8a7b16f45444159830a0564198832b04f316f45164159952a056407586690a261fac13c85051a761ab48de8d708a0b113433485130fd61b0c0af831107463d7c1a781b1237a1572261c3110d860d4a13cc1590cea09e407544218222489a13cccf303b70e9443c4159830a2a54075815904f2130c19881db025619a42108c3d11e208845564421866219a428a870d03ba0c4421044c3825616f456a442182560b5c07b9321074a16f45724279825616f450f424da13209e20edc12b0b7a2b720acc12b0b7a2be2075c0eb0a7a03ac34481db0b62171c07585a9098623ac0ac90d30a0a130c52784210a4619a4289875b049a48dc930424d8cd2130c8698505149e1b042f9831106a61fc414681dd049916a60758d188987057c0ea81e924e24a0462b86630ade35fc028810300550d8e013885285df04a45b741db82ce07520a0ccb304c503ae09586890b8e03ac91f82e481d7171c075812b0d12057c3ab82e50b52076c177852f023226fc4ec925b097648e41648f150986050437d867509c227345128cf285df171c3ab88f50b8e1d5c0ed86690b520bbc261851120160d8c40492911dee2c8a520c52b1ba927760f28ef893b3057c90a9166939b40ec5f849bf8a5e046492d8d63092611b478a48f58b86) (ReplayFast.packedGroup 6 0x45c02f810901d606cc2fb815f247e07a4502858f065e0e3407982788367017c08485c31381045e084868925d616f42e1810900be03ac0958b55064e0cac5db8117140d068e0d189ab0652264a0d1c32b066228c202fc5c300bd04f664084e5022a1ab46bb40f3a4e2041c474898a80bf03cc02f81da822f043418891851af210a41d28045009649ea079c11700be0424075815f027a03cc09981b3074a3bfa09ec4e5137d04960868311230a35e472d82c1058607b46e786a90d5a0d3c1a9819704fa456a08bc05f03b6017c25f83dd01e7042434e805f80be04240fe805f021203ac0d183a50279017e02f8a4100be0424075868901e60e9497540f3821203cc02f852d01d613ac1d2811706162dd40868ce50a5a19c40af86690982147c7fe831b0a661aa42ae922b03d21e6a079c0f300be126c0848689024a4bac092810906162dd450282790a4219a422885cd0e3e14443a18f0523ca0d146b481b7036a084414786030c0e1fb416f832305763612079c0eb09d6042434486c51c960c444b98353024a4bac13e81090256396c6ef405f81d613ac084812b02be1a2409e80f3021a14b467281911a864b0c0a692eb00be10a48c7829f229e44bc77c81e11b8d0a7e09e8109055e0b541b140f3827a03ac08486890cd20a7c9758125022a128c8468e790fb614443d280f30a6603ac27590570ab903ce08485bd01e504f6095867101d613ac0af830b027a043429689bf0322339408b8d4322b20b2491f808a859304241648b751b26130209ec1090cd20c2c25f8125027a09e45ba8f6b0a422d4a2b9c1191c164bcc0f689dc8a7f06c4697450592ee35244b142d5821242346c982d483670c2c679810901d604ac1d281b2822f0e3451b8117127d13062d88c44897f042407583890ff207940f6815f1df23e943ba812b0922132c0d984bb061633ca248c389092a34dc2b7811288a304242d88cce86170424185923f0e8d0b562de8c3e855f16f464441d388ca14d473e41258b8604ac075810907ba074c1d282af247e19c409287470cd21734679871d05aa12fc6388adf171e29bc80c8b3085ab2bac6488b9b14f2406459c41d38b8604240e9829f0a420d8a157c4eb0622392c15783a502b10abe72583111c2609f40af805f08520b448248061073e1dcc157415982a6056443341d383a60e9407541d3821219c416a81d319e50f762e183dc8853057c72743dd81d60e941ee43f183da24ea1eec12b021206cc77f83dd247e1d1c4f08cf287bb170c0edc10903b50d8e2de8c6885ab042484642798b8609e2164c5b119190a9e3628564853f16f450341258982049213cc5b11419068e09581a284530cac85441fd825616f457d41d38b7a074a0edc5bd196904f62d8813d18d9074e63484bf191106ce339867515d5068e2d88afe82b305540718152824b308429189e6821303ac0af810902b204940b2c52f023211ac1c5838305aa484a092c12502b204242fa80eb02ca068c3608e7b092e0d8a0d1c0eb021204940ed416582b2061409580eb021204942268671034614140d986fb064e16f413c8af2824b056408480eb02be074c11481e703c23be489780eb021205640e9822903c2079c0af88b10212074c0af80eb02b207f4305822902ca17d494e862b201e1b240f381e11df20b341648e25074a4b244ff83830056049407a815711fe46ac487416582b2042407581d30452079c0af81e11df217d431e86ab02c908a60af82c5073e0a9c91341fd8bea04ac0af82290c6e18cc14f86ab03fa046c16282d583c23be40b242c5822a0b52153c38b09ca017c1ee41d382b20424075815f03a614bc08c83cb08d5074e08480eb08a205642fa812b03a60a7c3168631074a08a40fe865d0112228c2b98bd70cae4b220fec6650cb23f4489a41d388a217d40a081d31b221974044826903c249bc2b98683102207f432a857283fb0f442cf905723bd0596272849309ca1244089415982b204242fa80eb02ca07f44a881a308523ba481f8e7b053e43dc90c41fd81d611340b2810903b7068c21441b38b7a2b242f185b11985059607583a302b203ac4aa80eb02b2042491f816512a206cc2fa81fd053e40dc0ed810d117a168c31941fd82120594075923f03fa18da0b2c109247e0564075812b07e203ac2268109247e05640ba8235076a04ac19c81b302ca0a7c1d2903707a621e41e88e330ed637c20b2c10901d6113491f816503b611440af80b50c1a04ac19c83d10eae3b220b2c159036604ac19c810903c2079c0ac80eb02be05941cf82c482cb04240f081e701d611340ac82cd1d8a17fc68a816483670424075815f231e0b047d9839f010a489a0b2c165024a06ca0acc0eb02b2114408482a71dd2029c05286370c32068c0fec1db0b45056608480eb02b2068e0af85ca82b304242fa80eb02b20e8c058844902be068c25d84290d823d042ae41a3821203ac0ac83a30892254428286711ed61fcc38f81a3051a416437d41a39dd210a20acc10901d6057c2e585a90ce20424075815f0d66056477484eb0d92448429f8533034603ac08485f51cf617e4774828d089a1ad4405880d10261e9c820871f1a5a1fa463e84bf03f91fa643f90590fd1056621485a902121acc43c812b01d60ce40ac92170bf21d5e146863707a20f4c784415992c20564195832f0ead)) (q (ReplayFast.packedGroup 6 0xe9c0ac402182b23da4361831102b2130c15282a9049a4ae495f8937057e1a1c0568b5b00421a1c95c8a591b82248c3a34021804207bc89b81b6815b1a1c15f84670216074434e81ef015a17cc269845720e509363618311069e09340588d2f0985093626182a501f60aa41508311016a1e7c126829d05ad09361888aef09860a8415482a501f602d40c2824d0d8605640d881a921f64c7c2988f790c520b941c882db09561294088810304f62e140ea442388ba48c2126c4c305520c440ac918d0ab2115c90e8423030a14c4126931e8b3335fc0f48663250109ee13d8fd08ac319ac17c455991021152238c33100f248ca1f1c35d1e990d2e3e082db85b60f241de83c31be50a9e86b847100550566153831107c60c4415381590696384c17592048697056461d810d06220a9c95f82d705a20bac161834b10ce053a153c1590ab21afc15345598ab2056461d86c5054d15662ab8158895312a41c893250f7e04645478fbd0925155e1888dd285b70b6c1dc83c11bed12a62978390854f04341534159830a056217cc1df0a0d0bde22a82b685eb021c1a942df856e0b9216dceef078e37d2151c313263a207a0acc2a3062205643ed83110d863d6a0acc3110546056495c82cf05821b0c3f5835282b30a8c0ac86c3054f0c4433a834e82b30b2c081804f06220a8c361858125ce0d3c15082f70efe054c0ac82df05b6313c1538613244210d42ae42a78efe313c17a86c326260a9a17acc4f02be215216dc2f90efe0b6c0ea81e517e50b7e17c82f50ac2167c32d82df0ee50bde17b85571b750bde15186c325ce1d0c1888581069e0bdc25485570df618cc2f981d4895318bc2ac86990952404a2abc2a30622160436192e7069e1d0c17b82cb009e1fcc2ab856185da45242cc901316bd155e2ab86330ac217cc21881ef00520eaa3f9c62f0ab20bb480942f785520b2c027874b1b961ac417b8335226e2d6c946905b004635ea3a1c4f105461b0c3a1469d809e07443338f7f0ade07ba11ece8d1c3208f474b42a385461a743f6c05f19aa171460947eb96b2083234ec2a30d39074e19581d28fd30c4415b474786224afc15f91a102760c021a0c27d25b20d02151c05f054505660ac874706951f6e594879785ae010c3c9c063014a028c069834124211dce5af8f491ae91d1e0a9879f219d0f8e35f8f5b07c519d616884bd8576052a240c0c1037d1176028805305ad0f8e6ec814505ad0c0e213855e856f19d41e383b91bd50aae645853519490a8e18186fb07c60a8c5f789cf182a2f8c33c85210bbe19b41cd880b25762c92151ce4b0622384c13e87470df60a3415b84810ee6117425e89f10bf60aac0889315184e38bc151807914f51dce1888e131c960adc13e87470ee512063c98481097a1e5a15bce4b0622384c37d8a15192a31d41558461097a0ada3a3ce5d249a15721f1c3030df6392c1888e1309761d1c3ed8bef139e2f8c2fd867908c20aac29083e30d691f6e18185c50e8d11762ef8c55184617ec33c843908b912063c984810b6e2822240c2ab0a4203dc3ed85b70902322c3c685fb1c691f6e23087978b6e322a3c9c5b718d51dd61108a708eaf148428c89fc8e8f12ec37d8e4b0622384c60a8a15192a31d41558461056f148407b84810f261e3437a8081201619e415b8ccd0622384c14682a315461d1c95c81dd1d522d8a3a3caa3160e23345b142a386223fb42fb81e90546339c8b19286856f0ddc3ab8317056e371237dc3111c261b1478184ed1bae0bac37d430386221d1c6018cc109e2313c2fd8ee106063bcc76f47738bf63b823abc56922111d1e35f87439f3a0c4441f896f076202cc8034739999616e466a46fb8622056472542ab85ae0aac04388328d3b0c4479c84ed197a17145ff46759bda0f0476e467386a6378c1a746718a36148c4f946699c2e089a2d1c10f0b45197639c8c590a3a278a318c51d0a36274a315cc630a3e30d2306c07300de3742305c17f0825099e039806f04cd181e7e38de0849b3384126445183d2114227bc3751d751216242832709ed17fe0fb8ca08aeb043467281911a8615d4983411b822a046a2d4c52b022a47842d445cb8a3e29720d9c1e91a463fb41678385071a489a08dc1b31a4607a408d8d7f24b60e3c9134575821a14b40cb84eb0ae916a629684e110ca456450041bd9cf203cc0f081bc8b4714b40cb80851d1613847a288648aeb05342ba8040890b121451d45759a4607a40838d7f0cc60b0447488dc8ae707a41c4811a89f71a64292903c88df087c23744d38ada210a10fc21f167a0e1c09244c184ce43bc13444bf870e489a237d20d023229d410f44519a4617dc2c4866307bb45f491541a39a46041c795411b92e2068c46e866302350a7e05c829e869b149423741d583aa0d32065c0cb1b4d0e2e26991b88227044c1b1cb3d0ae50d863628e6486172cf44df42df8aea224a16ac1a91f890b261b08f3c827301a409c425b8cd2096a15dc2f320f10abe20b8796853f00ec5054279833e35820fec19f1171076e28d84fa802b01b400a41b7857e48d208bc117152106d628f8c3c8367348c47c41a39a46262a092d23908fd045e8ba8a6a82272cf490a41098bea24e2079c38b0706044c77c8e2480bf045c079805f01d70c4472d405f81e6045c02f810901d6170c09281a281e7) (ReplayFast.packedGroup 6 0x48fc5248293130a079615f86850ada468c18482ad1652367c34881e503da357435484770b0e0b248c04971a47e2b144b8867b17d617e45248b1b217e23324b8c00916d225cc5628971149225e433e8beb209e2fb48bc8ff3246d26160958bee92e72fac4b9897980be2fba4b9c00916d20c248d18bed053617ec76382ad0b7248fc5f3497180be2fbc33e923f17ce413c4b7c5b917d925863328f7492a30a4c54248658be61fe2203c0c90376110c21e81bf065e17a420382911e2d11b6196910e85ef14bc6aa91c510ca11b417b493b8b7a30c249ccfd9168618ca209c66d1b3506362f68379212207744a892a314c2063421b85f9043601dc8cd8d3d0825248e336911c922b0c9c287491182ba353a487c33902e5242e20b83f90edd23fe01a805d252e030474041d19dd6074247cc0af01460aca12ec25d05590916149824491eb02cc69448dd81463382402c0a510091f6e8fe807311aa21ac3ed822b845625fa463cbd5139e22e452a47eb972227a46118a710fd60a4c2838d111b32342245cc2930a0d1b4e0f48b288ae31c245ab42738ae222e47d241c7838e09cc36948bd8712471a2c6c5f7098115c62fb857103c6163245cc66121963be20ecc1d103b10fd634383f491633f0c6f7854e91472a8c50a85071899225e2918c408ad715ac55747c78a661f1a449c009074a3702338c4ef00110c0615f8301204d0fd6163928286d70dac1fa464d8c9a120a2e5c5cb14d507660ec824c8c6319c43188c2886033e6c1804619815e02c430c48818a3e2e222d4cf730b5121fe36282c2884341242108d788f5b1c943d6487d851a210a43cc0ff05c51fee3fd84c0909b14d4426448386f2120a433c07911c90be614a82f88acb1b042b2485f8be6231a1a6c6c50699138e42f84e290ab01c444b4853864e4342157c357055d0bbe2b682ee909b11940ed48438622384a41bc0091af241240888428903f0a94774481b84e247721b0c44d06c1159622685252621043e0878cee84ab02fc12a4303860615923fdc0490ff5202623384cf23851b6e05986da900f148c20847fb849a200c05282328753198c2b7857107510d8626883608ff31b0463d47f38a4a0fba3f5cc2300f229c20dbc3110012384c72581b70a7f14fc89047e9934a2c9a3edc2931d5d1e866458ca5199637ec6204797860204ec77a47939a4a11da3bac5f31a751d5e2678d648c5311e45e184790c511d2e6208ca507ca332a122c32d048a1d1e8da92368e8719b4633473d8206044401546fb8a5205a446446a38b7232c22eac72d0a2619b43208c730552175234ec08b1b8e1a72161d185021a0c446bc82c306a60d3c3ff91528d3b012c7054675864e3e2a317d0ff1a8118a614a8a428c2707dc5a0459f96c616e45ab45598ab227f428d89da8ab3148c28e8c2e8aaf0fc472744d3854a17d400481e91d9a25e4673858e8407080c84f92fa89870794692873c897f0a5428342f7832e0bdc0c843a7874e26ec1958b14896f44a424141838a3a060a255ca0f0a46311a11bc2371d85117633587a0867f0cfc66543a7865e0c9c4d642f7809a0bda1bbc51f165d0dce2f685cc853b16ec615415982b2290c0ac829c86970c9c28985cd0eb61c7488042df8a4601e485542b185be0ac21a0c38f097d0cfe5ab8221152d0bde0cb808b01460cea16fc329065a2c5216dc0b3067d0ac6519832714850aa6639877516650a9e34c8ff084f7042c13d8ccc854309fc158429d865e2652144c5fb18e909ee2f385ed1899093698b8262846f08dc1268c6a84c31d5c62e851d13d109361b98377188108de1ba8377184508ae99b886a8447139c249821d8d561a4a0acc331065a26ea085c5e90bce3102004c3110012056408592b9041b02ac494410b8012042c022879282171e5c004c00906220564086824d0aad008619487cb21f9002618881590042082c106865f059e08740048311041a00840ac820b021508760f4858103fd0026188820d0cbe0b3c34c8f530011083610680210622056426a8a58841b00841888e13041a0a9407d82a905420084362831102b20d3c26a815310aa28bc2a0855c841b00841888e1306220564010820b043a08340f486c504ba24441c8834f05ca0d0415b421d8042083418882cf02b2082c0ff8fed1a46108a106c311004206de362867280430c440c080208217197c167908f046e1a8c17a8223043a08ac0bc812b1426265411089ac815b1a64935400982e609dc7ca874b0011008601092b902b2499c0ac8021057e24dc95f92b9236624a408181cb051100860ac8f6900420c4410680ad05a2212c21182f723f102b6056820d0042061422a8159036e013c165810304c23c8c0858d25105a0d2c8fc4261862205640f08fdd16be12ac25b8152836f0c440db420d862208340aa831102b20936256814a841b02b40108159041a15b4126804f059607940f48f23054d0936106818502b2459c1d3928c841b06141728391004211543f441b7859e08341608b588217455c56383ac815b0c4405682d7036e0c4405682d105ae06140108159021607b45bf410b88aa0e4416f40ad804202b4188810b036f427c6f2410b862207fc8b787f0815b0c440ac8103022202b4165810b00e6028407d916f0281042e83082a703963792056c111059e0b04056885300e601bc13080fa815b))) (q (q (ReplayFast.packedGroup 6 0x414c3ef84f309f205d416a8e6288eb029c050835d079e00ac1d68f4d0b2a47aa225c0cd23d109561dc80d71d4202dc21e83ff1c32033c4288e988003035c7508ea50832000470c80cd019e3a6412a8de11cfe035c75083b9016e0f0e02a87850f0234840fe800300b909561dc80d710a23a82000c0d71d423a9420c83b9016e029c03380011c9a015c0d287290dc61e04368843d08120ffc74e8e9f1ea613cc29d80618936127c6748ea2800339fc03380d71d423a9420c83b9014a0f0c24d844b03fa01540008de101a63a640308e9f04aa08d412082391d1a33e474b406180aa378403082ec88970ee406b8ea1016e1b7c3c0843d08120ffc74e8e9f05da0f3c96d8de087873a940cf806701ae3a8420c83b9016e0f0c39487050f0213cc21e83ff08950f0e1dc80d700aa378403088d911be12b42ae43b981ae3a841dc83c31d4511ae720841385d23a7a1dcc3b501ae3a8405380a11b060f1c1dc8de11d3a034c066804706ba33a48568e991c3239fc1d6849b095a12947528623033e393402b846b04e23a9c2ca9243082511ae06b8ea10832019c05b86d70e0a0ffc279844b9ea63a7a209cfa11d3510160bf89d725310dde09f8e4c86db12341ae928c85d305d40bc8e6301ca40b215ad0331bc1035e06a8de101ae086474c41eba03e39020f1c66b0bce14420b4c3151d7904ce35d823e810b021402f8e90810b0214099816905261a7c0f581dd1bb614f41a2875b0e9a078a0f5c085026605a4149862b06ee3aa4040875f20b1078e0998169010a18ac80c8376826707ac09985c303c507ae0f18c1f0d32145c66e893a83c73a444f086bf05850656189883e810b02142e58517183e1a640ca86bf200a30c498d844a810b02142e581959d2227842de8451186102162e58c1f080a02120b4c88116f90216099844b186217dc0428e370b5a0ba2042c0850a7a112c61892710a2e3bec099816911d2171415a41698cf6278434f91ef0a66104a042c44b1862145c4f08efb057e1a04938819502d2078c042879283c7078c0f58792832b1a0423581e3032a0db423b446b88d649c423a8d5688d7006c042c0850b190dde1bb8b26882747d434d869f16fa104c5c4444b8b7204ca202c5cb13c2145c98d83e78cbe25aa1f2c67d0d1d0ea60f4928086a705cc4b28fdf03010926297811908d5001e0038b5c836f0f942e94007836e2efc4ba835303ba001c5078249153a077c6638113075231bc929866d19a60f9c6d44249880a001c2288a0e800f05d425584970eb6092454e800719a6112c8838cc68493125c3ad8737188e06dc5df8327052617c403c82490442334224bc1b7177e0c9c4418ae9153a334c003c0071975112e0db8bbf064e334c574875b023631bc3e492ee86a706dc5df832706a632ec0038cd30536112c3aa811b18de47b4623444b86a6101665d800725d50d4e0db8bbf153a220c149875b0e6e3aa4668400786a617d436081b70e92001a1a9c6c1080a283c1a98c6f0a562d7427d901709a632aa1a9c47b06a617d42258cc7069307a41a4444b8c2a0d4e2028a0f06a631bc290844a86a711341a986c10bea125c29584fb02dd112e2258cc7080a12fc50744d3a166244225fc66b036e2efc19785f51a760a3478b85ed188d112e2028a0f10be31bc290866d0eea0a340db8bbf065e311c0db8bbf1e2e178c668440586a606dc225840502cd112e1a981b703aa101636085f5089a40fc891921886a71b042fa8007800e18d2192cda12605001e36085f5000e112c319400789f61b042fa8325141e14b40b789750d9206c4003432596ba06dc5df828d09f632ac30d8235064a311a0b7d26b0d5d001e0db8bbf16ba0a3436085f50c3608d482f8c4718f632ac1928a0f0a5a35347a18193214205bc7f3844d1f8e001c3b14325a0b21d64782875b0f4e1d34193815d0ef63eb4322864f0c96072498c8ff51e161b520dbc1b716b9068e00481a309a506de0db83250e7e0d4c2698cd286a706dc192861b0eaa17dc39f8a0f080a0cac1a98b01097e1f262f48c468eab19b408d8c6e8e7f06dc22883248d6b22f40b343e78a3e311a192d2eb07ce06146378cd1198e0d4c58082b9036e1b0c2fa873f0e9e203433d875506561adc35a8a0f0b9e0a9c19284f919551d561a98b010cf6208c7fc43e7830a31bc6638cd1036e262c669873f0f920f9c8ec473f836e17d436185690cd60d4c58082b90e7e19ec3aa846319560a9c62384ab0319262e30d92ea85f319ac17c41b7836e32ea25fc67b1c7e3c620dbc1b706a742c495c835303d24bac1a983050b010d4e95c81dd257e0c146238a0f153a4bf403c8d0d097e334c3618507051a0d4a202c51d19761014655466186ae100466291ad00f903d6330866301e9209e3f3882682c71c847e687231fd603847a38163093613cc2a249859a3625840b9497982e602cc801496180120ce2111c11512c2088a4b9c6bd1e0125be4b7805f182925be60084ed062a3d4234ac67f09b61a5246dc56d0cfa452c7cf80b307550b261648be911b6169c5f348db92de00241648be911b61b4c1018ac503ee0ce474d48db80122da41648be914920cb414988db158a279458d48db85922fa42d68bed2346236a4b7c2c917d20c5446dc5b117dd0b261648be711b62fbc4b789718cfa413a46dd09d0593236c4b8800916d2) (ReplayFast.packedGroup 6 0x21c41b4163833a3a840ba82810e423ffc3ef8e190312058c73141cf823a0274076c05b02a502767508099076a13640a2813b1cfe378472683cd1d3a4a5c36f8725039e3a94076809d1cc5073e94b86e70d9a1b9430280c90832267c3b7811782ea03c2076c431120a06ac74f80ed0a8d027694b86df02be067402a80c9000201a404e81fd0e523a9420d8116813b4a5c37386cd0dca18140ce8d81013a101a08bcea70ffa3a6a078c0010812039e4018e18813339fc04c81451bc2039c74e811701e20f045e540f181ce3a7400088031c3210240788ea0822f02640a28de101ce3a740ba81171d42073c5088e18839f05d40c48e63033605140648de10f324a5a091c26b05220acc74c411780021f4a088cd21211503c60008401231a20146858e9e81333a8c07880e71d3a02646f083bf02220b9408a80f11d4624a46274111822a039c07880991d3a3a8c6f083bf010a3604088810300123fb490081171d3636a499a896f1a4a4032078c0e71d3a000409181cf01e23a84365854509e6378494b86df0e4a414c74f842d244615320e7c1230d123a8c0738e9d0002126c78e86bb1e623a841db80991bc20b9c94b41238d1200047528123039e1b2c6f041cf9d46126c0738e9d006a0efc73f82e71119048e751800102460c6435d83af07621a4c00e80b10d02018c867412381ce3a7400082ed1d3e048c6f083bf17ca13cc79f87d31d41048e0738e9d026e0fdc7268ea1093e0edc16440f1a4aa06bc56640e780a204543e040d79f26054a066c49b093e0eac2188ea4813300043654061826e378201fc4090d8d00e61ff843c8003026401c8ea51cfe067c06b8ea108320ee405b803f087a1e1c30281bb00c2390473f8001014605d40bc8254807f035c7508409007e3a72030c0d71d4200e47528e7f08320ee405b803702fe034c74e803f235e01f201fc00101ae3a8405383ff1fa63a7a000c4f3007e018473180011c3202f60bc8e7e800300e4000866509e601841f786ad1cc600fc0ba8e7f02ee390497e82cb05821fea030c001007e05d446e403f9cfe00fc70c80d71d4200e4752841900020ee405b819f1d36033472680d31d3a02f401c8ea5014e0182069c409235e1f7a01fc0d71d4200e47528419000202dc73f803f1d3603360cf82bb093602f629d86d10e4e06ea01fce7f019a02dc726899f0e46348405e403980020ee406b80b7024639fc07380391d3a034c6f088ff0dca18140dd809900723a741dc80d701a6378447f86df0e4a00fc73f80011d42028c0bc82411cc63a7c078816d01db13cc82940d3807e39fc00080a3019a38640e780391d3a035c75080cd1c3200fc00081231cfe039c3ef86e9005a3a6c15d918b239a39346078e62807f05d401c8e9d01ae3a8401f8de11422026201fc17500723a741dc80d71d42034c0668e991c3210243ef86f10d9a00fc75388271d3500e60768de1019a38640008e7f014600e40ba81cf82f23384731403981da37840e7835d0071073e73f80010246039c0768de1019a38640698e99039e26a2073c19d1d360aec7264039819a386400086590cca02846c18039006e3a3472080e7252903b602d80ed215a054a120c17f089508b68348e6281db000409180a301da0afc09a41cf8002029411a824104723a3474b81cf0459048e06b8ea105aa3a741798de1252e1b7c7ed84b51c9a048c74d42f385aa3a7424d8001016e028c0668e191cfe12d4726819d080a390417986ed0dde3fac3028f47133e398c0ba8ce085e7035c75087df02ea05e48328e6285ab0b5474d40bd9bc20ee481980bc85ab035c75082d5096a39348568ea308363a9c24d83b9016e0bcc6f081231cfe1c3c7f586cf0e46131c80a812b0f150b5616a84a71d450b5674d82d505e70004050804706ba487c7d042d59d3600046f082d51c9a0bcc7d042d581ae3a8473f849b077202dc6c0819d02461c3c7f586cd0d9e1c8c83b843d098a06fc14085e90a3e2eea091ce7f033a126c1dc80b702461d9416c800506720d0c0e6cd6b111902f605e8e188003026473f82d51bc200bc00083b901ae3a8444686e10dca1b9c7ff86050d9a3e8c731846b1d3a104c1ff81cc88270ee406b8ea1016e028c80f807d087a390420b841288d70b546f0802f0772223437386cd0dc23ffc06b8ea10002028c20487df1216407c235444b85d2390216ac0010772035c75080b70146033470c8e7f05aa3a74204844b02ea05fc0bc8e411cc60ba44b684759d3e13cc20b87ad20a5112e0668e1901ae3a8416a8e9d081239fc1dc80b70fbe1bbc37886050d9a10f404d828085ab034c74c80010772035c75080a71b060d741e79209075612bc65386230c6e25ba15ac1371c9909564b68e6283d7398c0e6d2df1d3d033e3118ea08133026470c40bd819e379204cc0cf019a3792000cea5000202f474f83650132386406781cc81333a9400080bd1d3e0d9404c8de101a6073674c827121723a9a04cc0bd1d3e026406b8ea108320ee405b8d831cfe073436f86e50dce1ec430286cd08863d4c279853b093618042158ea7194e142c95681791cc507361dc9032817b035c7508419077209543c287831a422a0c7ff80bd1d32033c06982b51c3102f606b8ea11b0609c41368e9b1d4e3a5c2258e1907fe02f474681cd05aa3a7402982191bc211d40f58e7e85ab)) (q (ReplayFast.packedGroup 6 0x110421985fd1d4d00e60198e9f09d60bb2019d297212e242a016c0051c823a7401e8ea11d4611f41db802d1c9a037473f855d033a10c467e81771cc606ac019402d9d3a3a8475183b7000a390423e803d0aba10c40d7802d0a5a0644019c54f09e614247f08e9e805b39fc74e8ea3000a390423e8155005a3d44017c05f13d100b60028e41000205fc4db8e18800b00cc0028e4d005a3a740178ea3026e37841df8038807719644b94033800200cc4018e190dca18140028e4d1cfe3e8c6718e62800b040c08e80051cc606840248de1008639fc0168e9d0066000403183d31d4203c406488031c3200ec0bc87f4809300bc076403980660122002c039005e047400280010aba054c021849c807301c408e8057005a3a740178033000210c40d590b512da02d474f84f304d601b473f8153033a010c03183d31d42105c064919e806b00d4446402d8072123c356805106ba00b41cc86270fe1012681982408073012401c8de08093012475083cb084a014400280011b063c3461b84588093021c70c802d00920ffc04e4099869a23e2024c02f1d460f1481986e70d9a1b9430280b9006610f420c84171d4a3a7c85a80e11cc500e60288001079e018a016c0330002039c0718e4d01ca398c1ae8039079e0f2c6f08ea1017a00b201cc0e31c9a039473181a101b600bc75180cd02423fac39180e0805f012404c8005028a37840438e19005e02e401c8ea10aa639fc752809b1d3e10741ab840101a6398c06b81110ee1035e74f803307d213cc12a896c81a705e4330409b800a012404d4039809205146f080390832105c75293011d3d026e26a82ec81330db474e4087800200cc401404989d6001201cc03301e24a5c84b876e806705d401c8e19031239fc731819b00663a740248ea1019206ec3918d21252e378404381451d45021e00280391c3200cc74e80491d4239fc0c48e63033605d406481bb0e46348494b8de10e4e1b3425d83b70aba02640438f53087a0fe474f409980663a740248ea10072386473f81891cc6066c0ba80c903761c8c69092971bc21c847e684f325c20ad2043c41b1d4e1f9c74d404980663a7401c8e191cfe0624731819b02ea01246f080c1013206ea024c0391c32012400280011b0610941e9808b207e1162019c0391c320124002800101ae00ca030cf911bc100ce000803310723782019c0391c3239fc0c48e63033605d475080c903761c8c690805b00c200cc069406186ba3a841da83c51d461234946403982ea00e474e80611bc239fc04d8e6300e2045c7508087076a0f141ae8ea3024a0e5a043c0b92066021c3728ea50c0a22b208bc0391d3a0144002800101af0f2c82b842504163c340b38458813701dc002852d21d100b60d0802f01720f1c03a903307fe1b7c3738e9f005a1b3497084f31fa610bc20a8ea70c3a110a030c061000a00e474e8001028a15741e787e101ad018601c8e9d000205141eb813701ad00e601c80bb1cfd00e60308ea3007239340a281751bc239fc4cf809982221c8a01cc03900c30264726809b00c2398c1df90330dca1814070cfa31cfd026e73f8071007605d400080e100fa1ba437787250c0a06ec04d819f1d4a3a6c218863b1e5a1ff474f887507d5026601d817501321bbc03e80e18802027687d8e9e813305d4302899f1cfd01d681980b913f1001687d8075000a00e609d8ea2800b00e474e8075026e378401a8099076a00144468e7e800b027470c800100ea04dc6f086e50c0a00140d78ea51cfe4ab40ba8802800b027470c80011006001403a8137007210946f08e9d02ea39fc69a81631d4902760af8075026e00e404c8de11d3a3a7c1ab8005076a0a7c81980b908021b7c1aa837f0e4a08d42bb857f1d1a013c8338e7f1d2e05e411c88b51cc63a6475381a704fe089203ac09d00ea3a8a04ec00507a2026203ac00501320f4c25d8152807302641e5800580ea3a7404c83cf1d4239fc06480051d4a01d474e809d01320ed46f0810d039e3864819808702a61b9c0d786cd05d23a7c20b8038810f032481986e10dca3ffc3028da51f4607aa002cea101320ed40438175000a393409b8de1018a39fc95687231a4240cc0198e1901a73a343ff8de4800b021c0ba8ea1013a3a8c04c83b5034a127c0708de101a63f6c0908e7f000a33fa070c0751d3a0f3c04c4087810e39fa069c49f076a031420c87810f3a110c2e184c6810f027403a8e9d0132021c1e78152810f067c75080c900ea3a7404c83b5000204dc6f08055010e1db430d8ce71c32019c0179033039a1b7c1a1812303f9021e0cf80c90f0a1e1c1e18d210c0a40cc01984811c320a3c74680871d3101d604e8ea31d4202641da80751d4a106473f80d31c9a04dc6f092971a6a1b9c0ba86cd01e21dba069c19f0192106424f81170a7613cc0698e6301c246643dd870f02ea1b34078843c81a70394069816d04ab06a474d40d382ea06240698e18822f032434686d10f0e1c9c21e8117133d01d673f80751c9a06bc2188163896a153203acea1019202641da816301e201d473180e5035642d423a816c80eb058c03a8fa3048338640e7c001100501d6750816301e202640e78de101920ed439187210e4e3fac7ff86cd087a111420d84170c363a9c74f83650c463a6403a81ab11f21ccc73182351e8e336c24d8e190766) (q (ReplayFast.packedGroup 6 0x3a7400880051c823a8c01f8e63006a13cc1ac809a806b43ec74f806d005a3a74008841d033e005475180351bc20f4c75180051c8243ec74f8011005a3a7401f8e6300da10740cf8015006a37841ab80011b06026c02e82790f662a0c1f484250802016a02ec1a70a6643ec6c1849b1a8610943ee83b106ce357c3b0926c80b71f4c22c807d1c3100fe06f817709f21ee438a9008802b000400a849b007e37841e992ec807f09ac008806100b60ed40028e4100020f442128ea30f8a057c726803f0169016e0168e9d0782016c00a849b04d600140088001084a1f7401180b5029600fe87d8e9f034e4ac403a4015812a00b474e80871c9a00546f0805d007e12b41e082c880bb0014720802d1d3a00f41da805d0dca19441e88d891d4500561e980871c9a022c74c826b000a390400a80df1cc601c40d38224802b021c726808b1d320bac7468097012a00b474e8011033e43ec74f80051c8200040398e9704ea071474d8ea7002a06e4302807100de203c0dd4073810e39340458e9904d601cc74d81ad0449022e000826d04e23a6c74b8ea700e606e2043c0051c824a640308de1010e38641e98fc680c33d2c3728095005a422c74e402d800a00b47c8814a805b00b47c88de107923a8c2569056805b00b4008819f000a39040308049806222347e490b6805b0014720817502fe0b7470c4011a1f63a7c0028e411d4a00b47518011082e3a84045809d1bc200c444686df1fb6012474e83cb0fc20d7472680cd25310126752802d21f63a7c008841f1d4e022c75180051c8202746f08031111a1b842e88415000211f41ab837d08020f8470c906900de398c0d5804901690276752802d21f63a7c00884171d42022c75180051c820f4c04e8e9d08fa026c0d784b50fca1f7479b80271fc62f8c0958134813700140a7408b9d4600141da809d077a3a72008c0111d3501ee0ba8ce6806f4c3c837403580aa0efc0608fab00690046016800502aa0014720802d1d46004474e847d1d4a43ec74f8001006e3a9c3f387fd1c3201c420087e301be398a01bc0051c82004474e803d1d4a06c4000808b084e365474b802d21f63a7c13a8037100201c40378e63031e20cc70c881508021df201bce991d2e43ec74f85cf0bf200147208ea31d3a11f41de861f07a625bc408849917bd00460458061005a3a8c1e480c1000a39040188ea50362000404584271b2a22343708fff002238640bf807b006e08f2008c6e10e021b7c39780051c8200c40d88001084e365474b90fb1d3e01bc91282dd0ffa08d40ba8ea7110a004407e408b805a3a8c75290fb1d3e001472080011d42004c70c806f0ffa3a9c04d8de1006200cc1e2888d0e223a7436f8621009a1cbc74c808b1b7e1ffc11a8e971d1a0714442409b805a3a8475280131c3202e4064800100de1ff475381b121f63a7c218809b016a3654135827d1d2e3a6406586210f120abc3508e9d0c120d741e787f681733a8c00283b5076e3a7404ec7e1029d00b60168ea4813743ec00087e70362365443a40939b7e3a5a009c0051c8205fc009402da1f63a7c00090ad1d3a0d5c0498ea101920fe401683b507aa378494b837f0dce1b342dc843e805b00040028093094e42b421883ab06ce026c437802c8137129c21883ab003a001400080631b62052a049c4310aa60f4422b405780ae0154726813f1bc101f6838903f008101d60028e41034e08b473f403f800a055201bc01300c2004c819876b0dca181401b8e99046a014c01f8f0d0b060f2c1ae842520c63c7a01fc0010c5a0a841a180931cfd00de11a8239211e3a5a009c0051c82004c06e8e4d01be398c03b8fe519c5004e009809b007e3a8c0098ea1000a390401b80011d3e0ffc03a8de100fa0ed47c9407d800a390401b8ea11d3e0ffc05f807d0de21b344484075878a01d201fcea1017e00147208037007e378404e8e9f1f62369204ec09b002500fe0098ea1017e0014720804707b239fc09f8e4d007e3a7c1af8037204203fa01fc0bf006e0ffc7d8807c80273a840028e41006e3a7450887df1bc21bb43818013076e00fa009cea11d3a1f7c3768703142237840028e41006e004c01fcea301fa001472080dd06ed004e3ef86ed0e0602fc23e87b9002600fa04dc35f21f102667268087033a001472080991d3a100480e40998936415a043c0051c8203740bf80370dfe4a62024c28b1d3500e667b82eb24a500b6000802d107200b41ae8ea1000a39046f08031018a00e41d580b1082a0f1c2da804880a30ffc1c9804d1c3100e67508de1018a0014720803100020ed41e6805d0dca1b9c0af86050d9a00e40248415083602d4753827f1bc901260af80010886214430e8e990f6a3a9a01cc55d000a39040d781ab1c9a39fc7318177133d00b675080051c823a740168039033201246f09297018a1b94302805108323a940d58e7f0f6e398a028cea11bc24a5c37386cd00663a7c06283bb0886214430d8e9901323d4a024c1991d3a3a840028e4107aa0bb474f806d082e0fe473f813f019240747268e1900ae41c40ba899f1f821c843938a830d9a218c22085fd0c364a147534039805a3a747508e7f009200e46f0404987aa0bb41bb8e9d1d423a7c1fc841700da03240028e410002015c0ce901d1c3201bc8388175133e3f04390872704d62a0c36680b510c6) (ReplayFast.packedGroup 6 0x19c44a6408f969a171458e408b862a4812043cb4f0b8e2c7203ec1150682125203dcb470b7e2c7203ac5b3163901ce02f8b4e80e30c5411140618d760c642f99137079a0d740238ee71525017633e805d209e2d3202ecaab10e613bc58e805d0b6e2d1a02ec87309ce00c426d8b3509de2c740428315047e1aa471b836f1eae1e3478291791695011e46d9010808b15a422e403985364c0a00bc5f30ff2005c27084ed09aa01842f980390caa16242c38071008a017c8e5866f06de077425d8167069205648a8808f00b901160308008807300e46b7801709c201842f980470b0e3d5401c80710726008c2c491631a1e05cc45340398be6011c00b84e100c2343c2c48d6709aa011401c81730cce0b2c0a585f30b0e3d543608349057e4ce43cf8134807317cc0238587002e138403080710726343c2c48d6709aa01141a986671e6a12f200bc5f3002e00e2038d0390b11005e00e8017003607b439e8e3b0b1100e603085f30d8200e42af852b008e1f042c3404780c21b042f9856f0ada24e2022c061007217cc36080450b12315c32d86630caa011c4d78b5a808b01842f986c105d6011431e845300c5018601c912080bb363c3f540398072057c2f986c100e201742f986c1016201cc030923f20e501861f981b102e6017495b806080e701742f986c10c6a48fc30c405d8072473402e88b102be17cc36086350c7a10d43fe855102dd017602e803902be47343fe86c1206901c68e68b991e8100e62f986c107e6057c01c854120e617cc038865b0aa901c6229844d07e617cc2c4873506a6155201cc683226e15b489285f30d8200e41d2840b1e3649f424440618aa21b048028fc280bb00242f98e7a80b7088412240578caa413202ac0090a5613747c78cec80a307dc0004039a26e44942b68353079e3e4401c4041a66a1f6a01fc68122ed00ce35d8f1c806300fc01991a318ca00c45358033007e0c2436985b918bd00ce56d8041248a00cc01f83130093080c0004041807e065401940379c6e21dc80840338082319401f897118c2012462f803114d600dc0194049806229ac0f4804118ca00fc9298655209d01060188a6b0092317c2fb81e920220102024c08517120a6c2f3866b26062cba020c5ad18c100de01f8adb213e491418a8000806300c463280370b86319a01bc03118ca00dc5c485ad032a3182018c03118be01042de8c66808300c462f8037171206542d38c60806300dc5c486c30be600fc1868adb032a491452f8030807f017c6334037852600dc56d8b2f0dba0884631403d810a3c5a01bcb2f006e00f46328297068608d40428309055a36742a1403da34600de0958c66806b17ec33c8ff480672e240428b2f064e00cc63281e31e0a4322019c0330b62319a019cddb17122b6c2fa866b010a00cc1a58b2e806717b460d403186260002016c5e504420ae418e4013874a004c47780108027004c016860f006100b60168013055a455c793889f089d00c60188219042a3772018cde7042e3a4a016c01324e23fa494085f7071a15b4100802d00621144126403184a2100a016c5f724e21302009c15f002600b4018838d070a050c4a14031802600b40a1893e805b004c1e787d50b15004e4778013015607a4494884b0672017c3ed401380260e7478a401f80be001a00ac3110029004e1e78013008a0056013801f1439004e26c812908e6005425c853307a60e840138025074a01140ee88ef005a17cc80690730cc61aac36186c11d060b3402f80851afe004c00391950cee1bec020915102b21fac3368ffc805b07a41d2860f08e6007c01288ef059a124402f80071c7e0c4415686291d9e3b2c721847d0b5a31d200ac3d3074a23bc32a88d1096640342c3855d0d5a17dc1668041032e0c440ee805f000e18a43a185ad1145004e05481ab01ea00aa008c05f1c7d00163b480c30201000673f8011002a3a8406480131c3200cc74e8001006a339c0ba802d0a6643ec74f80051c820d74028847b0a5e34740c883591c9a03fc0188606806b00540098e19005a00d402a8606806b004400a8ea1019243ec74f841d033e01b401a8fc102ea00540098e1900663a740008ce6806b00540098e1900663a74026802d00de000413580351c9a00dc7538271007e3a6201bc35d0a9210cc8a486830b2a28bc25885c0806b09ac00a80111d4203240cf8001006a3a6401e861b007e3a9c01b8feb0e4641ec0df4037800a39040198e9d005a00da01fc015002638640198e9d009a09d4049403d800a390406e80331d3a00540088ea1019243ec74f841d033e11043c287871fd6181494c811f0f8a06fc24d82d91d460d0c67482db1d3500d60028e4100663a740168011002a3a8406490fb1d3e10740cf806d10363a9c01a84410f0a3fac01bd2990936293201ac015019d00ce01680150026386475090fb1d3e00cc303402d8022005475080c921f63a7c20e80051c820ed40168e9d007a0d5c1fc8033087a37843c283d50ece4aac751402d876a00540098e190022067c0028e4100020f3c6f0807b0091005601a83d1002a00b474e90fb1d3e004420e819f00da00dc70c8057007e378402a81111fdd015e0608606806f00d400a802d1d3a43ec74f8011083a067c03680051c8202ec2008057006d00fe01a90fb1d3e3f1c70c813f013100d687d8e9f005a))))) (q (q (q (ReplayFast.packedGroup 6 0x147c8b5851111da17b47958966823f024406180cd0ea61c4c068925d12890346061809100aa01a40368ceb123601bc281892c819b0154469806900d61dea061c95901230154061809106120244068806900da019c716811f1cdd024602e80cd01a222fc19c890f00d201b40338e771c6236dc0c581891c8e3a1c43d806900d61dec38e875101021d3c3a081750cf6216c15c83270122000c033806b01920494042847b10f104962e68e5f0bba24944bb411f83124602068c0d1024a062408f9181062a0ce40358eb0824b047c033806b1c3e04fc19c411f81a20334815811f0a16411433f867d0855034606680d1045e08c405990ae81a3034403580691cd6253c2fd8e6712a6468c19c40d1819a17e4034806d00d622fc02e885b129e1dec2f28e610bad033609280d1019a04e4033806d00d6388471887d11e59049606880cd00ce01b4059813921da38c2066c14d01a23ebc033806b1a0e049409a8339019a1a041b5413581a204d20a6c125029a34ac08f80d100d2019c704414d824a439209fc06700d60c3c70e413580ce01ac70f41258d3214a498d8125117e0214034806b11ee017401889530bd20c9c3bd866d0f950496234919c81a304942fa92c701a2354c35d8ba5025b01a4036806b117e24c402e80310f861dea068c0d10d760496034806d00d622fc4a789531a2e1f3c38e877b00b9048e450877b119504863bd888e81a306240c580d104be47fa061c06900da01ac35e852d018603446be812104be096487d8e69031247fa090c12121f605f2090c12100da019c0688d7d04ae38541298e29041241ac70d412181a235f412b825300d2019c0908e051bfe41ac1048e008243047c2848cf0823f43946e4833a81a3354c7dd86990dd60a0c4bc82328187030c276811f0a5a034418c92cb0f3600745a1411f821a3392068c52d0d7a4b2c18180d081870434296819709d214b496580650f364be400e831508fd0156090805501862572083d0b31aa50156090806d00d625f4083811f12ce005c4c080551236048c3e68d1680ab048408f8967020e015208fc97d1a921f3c38e8124820f1ab435285dd12fa041c423812100da019c035811f12ce15ec00b886913020cc468b829523a5047e2ee897d020e211c6a487cf0e3604b443485f5023d04b6033806b066233d2094c01712cd04964548107108e01a4035832b0641048e09086c500d201b43898ceb18f62512083c1250246048429686c500da019c0c2891b120e25f4094851f0bc61ddc2078411086e0de47a18967036215ec0838f8d1aa50496090806d00ce01ac434897d0bca061448d81290e761f5c0968981052a17ec12381251f6a18940ee8967064610dc398412d82422554004412980d201b403587a50de633ac68b8d49128a26044328966824704841a88d47051a0c14443812310d225f433d806d00d604944b38017219a2602092c5e500ce01ac0ef8d491ab6091a091c185123601b4033806b256e2604483897d2512147c68b85ad0f9a0c8c385923f08220de44b341218126256208fc5b913010476180813b1f09045e193805c820b046427282f681630afc95c830523423e2203ec3330af101be264806f0aba3024264804d044e19a4531890f002e17dc2338f1f1c1e183403e406f809a302411381010cd2298c4878017070e17dc3bc8f1b1ee6119c90484b30ada07648f5860d0055013608a84cf020235949688f731aaa119c604804d1e3601bc058816d020a0b6c02f8871140504160808d6508ce013403780b10f7e4c941ae8395020a1b240ff40b1816204b41f184b880df35546b28f1b02023d3c03781af140101be78d8d552325013608a806f02021d5c96887bf009a0d740154111820240142664105899e119c00e890310121ab4863410188ce4b246ea81010706119c4e186ad091e099c9094101899604040948105079e0532080c15f0706119c4e18f2881ff1b0c5d240fd83023e5c03140f588e60b1c1fa8181112903c66458571194903b66ce8f1681cf25bc14a918881cb0c9c3ca40e38cd6074a070cb3d0491037e0f0826880b7179402d4037a26e0f3401b40cba162032a06ec4dd0379036e1c4827281af147c241408d8d3a0232064c32d0191034e85885a8819f146493a40cd8352361a065c52d0ae903262f58d04818b07b426140c389d20022060c4db1dad02fe35d8ba5062a11ba05ec315043d011e18a8dd6806f17cc89b8047070e00da054cb1f0152302c09582e4815302a44b880bd159630147ac81d7102636f43018c06817b3c0c5fd40a9817a02a45fd40bd97f60b944b780b90cfa16b460240b98d7a413201ac29b006902d62d6896e815304ac7818c0a813b0ce40b4409ba3e62bda04ac63f1fe9021e0ae8f650ef501ee2f186d880eb17cc35a4073870a38da030d237065a429c3ad405d80e60174586819516920c4c1868aab00a3080c028405d80ea01845a3807b169e169c02e8b4880f71a24039406180e6026c515807b05260d0c2428087012a018204dc5f7013307a42288097a4e21fec2cc409589c600c4047c66d1e2d021e03080851ec21fa203ac07502562d3a03dc5f1164d01d6030830900ea45145a383090d0222745a685a1169101d603083090d0222745a6829b068622640d988ef03ca16b45a44061810e01ec04780751692468c03040938d7e) (ReplayFast.packedGroup 6 0xe140af838d243e35742b683cd1e2a03bc0a84023a3d60b4200ec3270069003e15f8307059e007401f81dd2162003c0048c0902562ddc5f1866d118e003c858812b139e30245f1800916ee0cbc0ee81e90152304c0da8bd4803b00740118307057e1e5a011c3070156060401181cb003a0afc00482d1009e040c09d82ff266a1cf41b38b7880470074183811c803b007418382bf05a21a143408687060e00240a281151bca13c401182ad03d21692011c6850d02008a00ec00f0d0e1a14340830701560bec00e84f123f2008e00b81d4803b04540a5400f801200741ae9085001e008c0148307204e4cd439e814a8053008c00e800f06ba421415f8307025e049c0c0877300a60b4a011c01d00460d7484282bf00120c1c0978d5923b61b6c51f400f86ba421415f8009001e05ac3e886fc80470d74011835d210a002436d902680470eb41d581fb125100760338369003a0afc011802906ca02b40b9892b004e0d9c55e83b1014e003c9788307056d02b6033836906ce0074013802300520afc004830701fa24ac55e86db0761019e18380ad01ea42145a187dd01aa060403382bf0b2e3f3c4168acc81eb42145a187dd01aa06040338009266a03d415f9119096204a47bf82ce825300248a340d581aa003a056d085056e003c05383ad075602b4033820d1241019e15f8d6d00ce0bf2056c0a71f2e02b2091ce5b055904860f38dc282230b6c66b41078cd619b456e407180e2045441d40198a6a2b8a00ac019002903264a88ba68187473c64b4091852a0a6c51c40878cfa3e02036c1f700d70c54024406986260654024406789622252032c62f002e4a2202ac11501b9011e2b98f6110ba0cdc4358849128e24241158e02807719b43f7400f8e6a0a1a006c5e51b7100162ef85128007017c0078055007621b4001884f00d2001438c900b21fa222a002c00d00aa000c007884f066201a403388bf000a03dc08a81870a4222ca002c005018500ee02a800f01863c0c45f400f8006003c06183151a06216a007c03b03ba0a4c00780c300d6019402386dd00b9011e061803b03ba011a032c87b008f1af4276804680770034149832f00ce01ac3a38242801f0034197806700d6003c14b80c901021d7c1a2400f8186003c7818952801b0154048882500062064033806b0526003434d8060801f468c061400d81220154412800310320034415866d05260cb478b85e51079003600684e7018500360618091001a210435d8055104a000c40c8293065a0c647c18323103a2794410400d81220154412800310320a4c033806b0bd60182002c31500763dd2001c003000a003c00680311262147402a88bf018601a4036806b09ce01743bd808723561d3c22f86490c9e247c3a090510cfe302429984b9111221ea006c05508f604b2001c0c30d7a003c002806900da01ac00687cd0e2604d400180650a3a33ac2818107065e176486185e311f5041e06186bd0122041c02a88b3025222da032c00500aa01b403588bb126a0cbc861852311e5000e002800f01861af400687cd0e2604d438587cf0e2e1be402a801700ca22ec4a0800311e5019600b8005001e030c35e800d0f9a1c4c09a87cf0e3a1bcc048810700aa0194034806d0a3a33ac28185010c86048c29584df01b604441f282c9024216ac19141239166245c19785df0a21003606186bd000a01a4036806b001a04d468b85db02460c8c00b83e51282137c6758916826b01a4036893d0a3a33ac28184ff122605ec493412380d201b40358d490bb624d41918ceb0cfa3d74486400d818601b40358713001a048c68b85db0a0a25c41914123800a0154465893d12be0cbc28e866b0a2a17b4480400d8f5e1c7402a806900d6048c036806b0bb60032007c091106a003c06186bd000a0244418810700d201b46758503105620bc094c52b0221003e3d7871d001d04963358372823f0c9c57440cd8d7a260a002c005019a25dc27d894e819b001402a80cd023e0486034806b114a1dec467411f80d201ac08f877b09f622fa08fc4fb00b90336002806d00d61d4437c8d490bb60c8c91f896309f62522006d23f06450016036806b000a345c3e787cd0df21c5c38e870b001a003c00180cc801f024402a806900d620843bd8824801b003402a88ae801b01b40358d170f9e1c740348120800b0154061809100d201ac41e88a11196253c3bd87510e3a1bdc40990c90646473c473890100da019c29191f08007177c007800d000601a4036806700d60cbc29188071246349c8618187087200141c040cd80aa024441285230bc6030c083806d00ce01ac68b85fb0f9a22fc38586bd0a4a0e2c6938411200a22dc21b843911ae230c33c855b0ad21f1a061c0c3130201544698091108e0cbc45480cd0e9a03463ad8ae88187256402a88d30186251400b896700d613ec43481df0bde0912061c6c101861ebc38e80cd1151030e04888470a3a01a40368ceb09fe140448d853308ca07c4496409181861cec80580550122234c034806b0ef622a2061c09101a221a4061805511a6019c03580c91302005c472896681a30244454890700aa024446980c3019a402c19380d1125a01bc48d866d0a3e144488b85ed02522602068c0550122234c06687530e2603444a2874f0f22402c193806500d201ac33c90510a6647bc08f891b0cda)) (q (ReplayFast.packedGroup 6 0x33457680c300da3282066c0c32346328c2d68ca08193032406680df8b72169c65440d58b4e2e8a066c0b50122035406683151e6503561898580819b02d406680710a6103362fa91a3124a3d4c48740c9816a02440ca867d239e03248d18cfb0bea14c4492890f20b6400a064c0b50122473c3188c29012202d433591cf0bda03244f98bbb193903260ca85b9174d02d6009805f00d2329433580b51752033489d8c2f0bda143c37a80c9030a3174351818d195d032602f8c2f0026329433589fd150e077c06488f0819b017c05a8ba910fa017c05a8ba90026329404880cd103e1a8a066c05f0026329454381df0cd627f42838c2e81932d141108cae816b017c0098ca50cd627f405a8a8703be22e461740b580be004c65280910d4632bc2f085f50cd601a464f8d3b09160a341308f16812300f402f8091002616fc65240978b7e00f2048c03d0b7e0c540098d03192d023e04880c88027004c2fb81e9012d004e02f8069016a03540478947150e27f465880470bd60a541308c5d0cda14342d68791000e0fc4617850703ba004c8b3836f070a12dc9139186811f035427180b501be45ec04788590199023e06a808f0b5a22ac5d1408f8122035427180df00d2039c52d85eb011d039e04880d500d217a4047c4e3011e16b401891cf18b5037e4e88c190a46277a06ac0b501aa02f442b40d58012003c01e80b50b8a03361568a85174e2544656846d017f0ce46d040bd8b8a00f205ac05f001602ae00b8c9e80d3246405a832b161602ac5a2830d00d206543098aa8815702d419580ab0b7a2cfa05ac919015626c44fa80b50b7a27f205ac30d00d206544cc81f713ed02ae48c80ab00be07a405a832b13620a8c4fe40b596160a8c5a240ab815626341958a2881570ca419889a2813b0a742dd85ef14b502260788a0880cf13ec36085f51a9a121c13b4057808e003a02acbb100ae235403380551485019e0238bb9170626ec17c848b1785015e46a8165020900f602b8067013a00f435e84ed062a1a4c329867d011203345fa4089813a015c01e86bd062a13b4349867d00e22f7404489c90a4236d41648709164102a60ef88b8811300f4033805707ce35f201ec00f00122db404489c5065e00f405580a912de0a6c88d8bfe815325c402b40898156015c04480a9016a02f401c805c817b035404240a980ae19ac33680a9017a00c201ec0bf12de02d405580df01ce0a6c02b923f00e2041c01e40e7864e2a9a06fc0bf12de286c14b832d016a0d0c02b82ad00e20c5404280ec817f015c4b880aa816b23ac055923f00ae19f405485e7209e25ba056c66b0bde11b2055cbfd013b015c2d380a9001602d2044c97112dd019e03385f70152015c35286ad263616e44b74067813a019c05580a90012289402b80ad146a2d945b98b092346077c044822115660c5c40b8ff8815b019c05580a90cd6002451280df148a294405f8a470a3e06d410a80ac817f015c8d18a1b0cf61ab435286a90bba02fc26f833d0635037e3528057015602a433581df0526037c5e888b9015a272c28f80bf17bd037e05580a903be1a9402b866b001228940658b17117206d44d080bf1631032e0ef805a80cf027435280ab001202a43358a250bba032c28780ad0dea035403380df0526291452882152121037e51a8b6516e6077c84840d580e2015a065c0570afa02fc04240ad815602a43358009144a177478b85cd146a2dcc1038b08813b002404e40ab80121ab43528057229a027615680e7001e002404e8056811300245b985690aee1ab402b836f09ee133426f82c9063221845b8884d16d5019e52382930095015e02f800916ee015c1938b2480af015c4b7800916ee003c568829b2236304a02bc00f05ca005c601403f843615aa01bd27103d216642c4856f0e79002e04991a300ce015c52b85f30d76002c01b8fc31b2e00fc52f831511c5019e35d85f30c6a3e740058037002e0c5434b8e94806f00dc18c40578d76015c1d4401b82820a1400d808901bd013e0338c87009e017c00383151cb5019e03385ed1849019e2dc8c8d015616e4646805f000e032c4058c7f00ce410c05640cb80be001c5738f7d0a6631fc0658cf113dd032e2dc8c8d009e17d45738c7f0ff231dc3358229166d02b60278067172e40fc08489ef09423142055c12b2346001a027c04f190e02ac2dc8c8c815702ac53b804f190e17bc3358067172e0cb48d18ae705263fdc78b85330b7e0b24612851f18fe1e8c62840ab991e013e0338b9714ee0cb463f8017191a0a5c2f5804f055a13b40338b97062a01c40658d9d18a227bc2908f1680cf024c00380670b7a321a033cc7f002e3234027c5c3000d012e0278b67009617145c740538d7a0c5411f404f80a6013c5c840538096170c5c7404f89de013c4398b8a809f012c2d68b8e8097013c5c8804b0b622e2a027c04b1716468c0368ab4809725c402f8b90807f0bac0b0858e8007000c7e04035800640a2015c00307f500a66258a6704422cb2011cb290ada00a4966908f0b0e1aa411f86ad0d4a4034095815f0d0a00d40fd839f21f6166c015803f009e0bc40118f1480570e7c025911500562154464404f8d520d3a01fc62904ba3afc7568ec11d8e389c20085cf189500d62b680290b0e1a94594815f0d0a3edc1cf8f1480531a1459483cf0302) (ReplayFast.packedGroup 6 0x10a2003c05f0012027402f800701560614188800912fe4ae449b92bf005a1a1444981ef027604dc4e381810666074465f86c5088d001e02f80ab003a169c00340ab80be0054188800912fe02ac00380350b5a2c1466a80c5257102ae02f83110012008c04ec089197d023e02f8cbe811711a40094027804e031456340898d8a0c4472588430a7e19ca03dc305004501de499892f24cd01be0ab931f002501b66c680fe80c3077495c405187b6004a00ec01d17720024028831111262bf41d2803480a300745dc806115fa4afc07b830500a20aac645801316ae25a40c290b118d628240b8865d02ba39cc27e8545239a1ea4725884310061e44199833502b6310470384b7081239c2030c0510556322c009801d17722d5c0c28c6b0a32261c50482c3021a1aac0c881572355014600e8bb9062232dc00e8bb9001225a4362852509d6103201ac2d900a2001a00eccb7006a2824030801306862d5c193801d199a2ba438f806f1b5e01b4635851904f61732037cb57068632dc01a8a09003a333414d806119160aac7474035996e05d41a1806100de00d45ab406f952e0184009851d16ae03c44418a410eb6096c88f92bc80cf1c74345406196ae01846458cb700ee282403d8067152e1d6c1498e8f0a6601bc2348c6b223e1282037c0670eb61d3438f807714120cbc3f981571f5a191444b911f0b9901865ab8089152e32dc92f815700ce1d6c030874d0aca43f4037408996ae32dc03dc4fb00f501de65b807716ae2ee400e807b80c2019a03bc87f196d01a63618068804b0094724406f801e2bf2036cdaf04b501ae08c8b87151e471417b84a909ae226a033d0590536220c66684fb152d01866668ccb0eb23c143ad872d0736191c33c83df19be322a00ecbb9064e1b04665801d002601a454b911f18820a4c91b805b1dca1c7c0ee8afd00760afc6898c6a803b14b43608bb9064e13cc035815700c217d481f8c4100ca1d2c00e875b068a0a3424380670322050c6d6401d8a36332c5dc83270e5a144c31f8641003a01ea030ca97067e447c149806100ee064a035c4f319962ee4193806b003a3104032874b0a361762035c52d064e192c33d8679063e2bf4645874d0eb6003c8ea806a806b004c4b48a090a3a03c401a867b21ea24bc57e40358026282428e80f100de31ac231815d006a14cc8d440358026282428e80f1177201bc635803502ba096c0368ccd02162eea036d121001e08dc1c883391cea05c4722403582ba1474384832701ee03e477a8afd0cf60ae48fd89870cea1d3c3a685370e821d6c0e082e3006a0d12035cae91999007600e851b1881007665b84f3067e2ee400e806d011613cc19f821b17720c9c2fa806b19160aac04490f11d1e40fc14682651f8e07e2045d0ff199501ae360833f0bea31ec009806f18d6146412d821b19962ee4193800f15fa0ce4035828d04ca3f1c107903f14120194114406b9fea172478b401d99960c9c666827b003a17ec14d8ae919163fd43ad863f00d60012036c96900da19ec33c90f515fa24bc645406d8d82004c03682ab0d6e202c3d387a080db332c5dc832700de1344635825b08c61464620806510520c6c2968a0880d74af428c8a091b5e31aa034c5f5054d014e0348053173601b40298b9b00d201ac4b8804e80d707dc2c882d900d601a2036d1a3156d014e02985b91729014e034800b173616b40278053172501a602f8b9c805b0afc49b92b9060a1ac488c4013811600b4036801300162e9c03480bc811701b4009808b013a2e9a045c06d00262e840368013005a16845d1867d01722e7a036c00900d300b403491cf002613a44ae8ba30d7a3e0c0368ab880d3004c5cf917b0059004e0168069115600f4055801300d200b42e28971194501a603480ab005a0c5402480130bfe2bb2009c02d062a004c1a180690672022c005812303d2023c75e40ab813a16e42df80df007a00b433e8b0319390276009802d013a19644b5409da09e00b602f802c810f0dd4245803c805b004c043802d2282472c048c11909c20bda016c087150e2d14194802d194a077c61785ed0cd6143c37a8081195e088486183170802092a043c02d0026024404e8c5d01c22a643df8086813b2d140488c2f005a32942f6866b0026147c04e8cb1007249245d4409d80d22bc40488b45002630bc0168ca50bda19ac2fa924906962ea2048c013216200b46528c2f012231741bc91cb03ba2d142f6866b00262bc433d82b9193e02743de86f51e0a24545d48009195e15a41cd83fd19620d84894409d805a329418b8cae8123078400980e1010f004c4a38c9f01e6043a016c01308a200b45438b45195e08840558cb10bf60ca42d78c2f052a021c8e585d51ae642ac3ec9164810f2a1c5a28caf044216bc0098047022600240ee8245175100b60558cb1195e17ec5438b45065219b43208c5d005a015c5784069a162004e04880b522f602d403880c9019a02d40488069239e004c061866b013a28e48cb8087011e141c5bd409d810a02b453e40698192004c03480e701aa29fc5d0865d18b20a4c336809d1e2d035606a80e7019a03b429085a718b503b606480ad0b4e2a02073c0710169033605a801313ea26c40668999234616e44fd40cd8192263400989f5016a02448b885a713ee473c1d2859c819302d404880130192))) (q (q (ReplayFast.packedGroup 6 0x1d6c44180f711c902a609b80f1009602a401740b9802e00c402d816b0172005c09d40b9802e056433680ed009a144c3ad888300b9016e0b580dd02ee016c05c85f3002e01040b380850f1e0f7406288c902ae00c43368e0d00b902e600e80cb04b605ac02d867b02ee058428985cd0e8a1d6c38e80b9246e3c5c06a8211254902e609f80e9119a001a02dc0b90cda096c0aa80f10186012c07985f3057e0f7400381dd00b502e60bb8171003a032c0b080b8819703c406180cb009505c60bb8017010a02e20b0c0850a3e005c098812b01b60074065c0cb000d02e605c90b1019102e60b585130eb602e4441816082d705c40b5417f802e03b20b8c5dd0132064a01bc041006d040e0f49101126602d2080c535009d0116022800680e30404038810302bf025c00e410382e2057c08a87570b060e1c1c788fd0d4e040403884670206007c341923a82e3045447e86ad099e04042c482ef17f1040609e83a500e2132c7bd810102e206140ac417182e207740af87ab09ae0b120b8c4cb1ef601c400e801f0ace04040b7846702e20dbc9644171809a11720b0d0b101e9049609b81290cda00e2072c127006219b4231817081bb0394296852f0a2e04ec093805d006219b4092846d01da114406e801c824b17b42f8801d08a203b2072c52d01c9045e228801c81cb045c09d40dd81ba118c2f6852d02ea19ac28b81250e3e05c4001c5390a6e058409d80e520b20a3c14c800282e33c4c00341698b4e007a0b2c1731e2d02e685880b882a304a414d812a829f02d47ac80cc81ef035403c80da8137002407b92bf09d6210c72583111a5e06b40a7405181360142096c08b0136124a087c3b50875042e1da8150807b0eec01e4109878e00f2083c3bf0079040e2d9803c81ff0f1401e40fd8b6e00f207cc4f30a95039e279833a80270fb400940df86b6004a06ec5290025026e2938012811f149400940758d32004a036c563001101ae185806a80d3146c0db4065967a0592005c00b00e90106691804080bf147c326404d831605c42518168808f002405e80e3001e17cc0ad80e10276048c01b867b065e03b491b82930eb61d7439b874102d2049c28984710c8a077417091250135006e004800725461b0c2fa82a5003618f42249221256d006e0d1801d0ad2207c95185f9003601b403483a5002605fc0c081db024d006e36185f504264a8c152801a800f017c003811b008d001e096800700be011c02680f9003a17b433580dd020e0194087808f008e13ec00981d301bd037602f8047003a03fc073810f011e046406e85a281cf001c085829b0bda19ac19785231e2d011e023810f025a039c08180fd0fd9011e07e8107017a042400e804700bd042607e8107000e042c0738297065a0d1438f812d00be0494047851b002616dc01e84dd258903f6032810f01ce04b407e808e8207017c003810b008e0074149856081fb148c003810b065a005c00e81250e36219a032c05f1f96023a02fc05f02d6017c2ee80ff006e064a02fc05f01ce0424336806501be001c085832d0a261d6c441406580ca042202fc10900be019628f812c80bf0424003810b01be017c009866d0072041c27d808e80bf023c02f806502de005c0b64065800e042c02f80e7065a042428c866d0a261d6c44180de80bf037c08485190cda001c085832700be043c29680fd0206019487880f9001e475401c810681fb08d4003810b01fa0194063c2b90cf60c9c28985111ffa4c0c0728745201614e429b80c705c2071c77b405f846a0424032815d000e042c19385190cda03f442984a10a2214e429b875b20161dec18f81c91e2e4374901401d80be007202bc05f00ad015602f805480cb017c032402980be00a2023c05f008d026e02f809a8083017c020419380be18ba0c7c05f08f1063602f859e8317017c2ac418980be0e9a0acc05f02b1060602f866e82ff017c89e417d80be09ea0bdc05f055105e602f828882ef017c158417380be18a20b8c05f220505be02f911e82db017c54f416b80be45420b4c05f2261058e02f884482c3017c4ab415b80be256a0aac05f1239054602f84c6829b017c62a414b80be32520a1c05f1675050602f8c84827f017c58a413b80be2ec209cc05f178504de02f8c22826b017c56c413180be299a097c05f184d04b602f8c4a8257017c5c1412980be3132093c05f1871048e02f8a028243017c50a411d80be2652087c05f1425042e02f8bc08213017c639410780be3352081c05f160903fe02f897e81fb017c4bd40f980be324a07ac05f157d03ce02f8ae081e3017c53840ef80be2a8a076c05f152103a602f8a4281cf017c55040e380be3302070c05f15ed037e02f8b6081b7017c59640d580be28ca066c05f16c5032602f8ab08187017c59940b980be288205ac05f160d02b602f89ba8157017c4d6409d80be29ea01ac05f133900b602f8c74800f017c003803500262d840168a13013a02b4639866d015608a458240ad80be001c65f809d005a284c0048b61006a004c4bf810101b6324c071801c8157017c0038cbf013a2d8401a8013005a284c0ae832b001225fc33688c503a614cc64984d1257224dc95f81e101d204c204ec05f2512017c0d1862e806b001c359805f0d32001c04786c50a4a401439c402d80be001c00490b10622461458280350242) (ReplayFast.packedGroup 6 0x25c65a40099eea000a003c0030d2a010c0a280631e6e029c1d84005862a000e00180070236002c0018007000a005c004813d024e17c4023400b800e05fc002c01102da00140048159009a144c005875b027248dc0774011800e000c00282ad02e6015c05f400b8006001c09e80bc8013000c003813d000a0104297800b061611bc089836302e60ab406981490b0a09bc04f40078022001c00480118326006c0af801d0cd600140018071003e01340c4801121e204bc2458014803f000c032815e8037057c00184e5022a04b2003c01b000611bc038809102322cf4297806b028e065c04680a31312020c93980251a8a039c3df924b000d006e0828002802b000c038814109ca04548d3812c80230044002818902fa013400a801d0cd6000c03890f1029600e40a14015831a000c045817d003a19ac026928f0072038a008c005003a000c09c805501f90026004801102de00140ac804d003a19ac00180710a1e1bdc00a8053015a04ac33c90f100f23ff409d8533010e001c1ef8806802b01340b7801d0cd611b2008c16f000a0564026801d0cd6000c038809d0cf23ff411d80ec801305bc0028159009a0074335800902ca03a2004c66b009a143c0408005001204a409c886702410026026866b000a36a405682f90255001e0458050800b0614001c0070006002418280050046004400f4007800e00160178004800f004400f8003000e001430d800901f6155c1888015059e3c5403986a90ce500462d68004801b02bc7bb4007800a001c91f802e800f007c003801d0b420012003c0eb00050016002800d000e000c004801b257203ec167878f003a05a41cf8420800f001400680110006002400d802101f6009c04280e101da005478a825b00ba0ae472f80068043000c00486c300364afc0ad802721622f3417a801d15de036403e83a302d100460018009000a006c00b801101620222008c0050006002400d80890006001400d801725722b1c49b9067257e3d9c003800d2342000402c81c3001211340368061002200741cc8021013a050c097822106f23aca010c007000a005c00e80030136118402f8461000a005c00e80070ad2096c0018009089a003400d839922da04c401480db1d663ad433c8eb706f60dc420b810f0f0a00ac15e806709e900460018009089a005c00d8155002203cc95c8937004e419c036817b1d6e04dc1cc916d1d660fe475a40118006006c00482d901110016002801102420cac0664011800621fc071400d8622000a002c129000e00b4002801d036a0774001883725d60016016866d02d604a428f8003001a0044077800505be3c3c09081dd249100460b5802d0cda04a428f85cd03ae000c91f81e9003e4ae40a7400d851a001c0b5802d0cda04a428f850f0df2173438e800300120044077800d019a233403d80b4800b0014003400d81de00340034011800e05ac2fb923f03d2007c008803f04c5003600f800d000b0884066400382d6000c010804d000a00b409c81210cda0cbc01880cd094217343ad871d1e2e04a40038035003a17dc0814035842a06d2018c16b000600840268005005a048409c832f0cda063c78b402f8b720072002c02f000a04aa017c00501b60084026816b00060492002c007000a000c0bc804b004200bc197804d02d6030c14d80950071001600380310cda00840c4804d000a0342018c13f000e05ac010866d009a0624002803b1246202c38e86f9006217ec1cd864700d21ae4325867907be14cc18f806f00a500c6010804d02d600e2010d0b1000605ac010803101860334336829b006a05dc78b851f01b500d60018021006e0332018c13f00430374001816b006204e402580f50cda00d401b80e90042055c0868190806f16e408b40358096147c0954031800605ac01880b501e619b401c851f026900c60188085064e000c0868e5702ae47ec3a6875b068a054428f811f005900c619c800301ba05ac018810d02d600d4228825a806b0c9c8b48e0c806305cc15683248007011401b801d04b6000c061813f006201340c480ab006a0de406d403582d61454386850f0dee144c405875b018600d406488c1019e016c02e40358bea3c5c1a38d6900ba0a342fc86c100b618e406784370c16036a018c04500060174858808e8007000c8588003001e011401b825b0bea05ac02681890a261d6c01880ad20b20a3469d81228063011401b825b00ea000c0c4816b009a074c01a8155006201dc0a6403583a6057428a870d0e0e003c01b801d046a118c4608183019e035c0c38d3101760dec03f86ed0e56042a001c045006e01d4001818904b605ac00e8235013200d40798229005d00d623180a9006a33242999121012d02a602682b9045219ec05681631e2215a4063409981c208a40914003808a01d401b825b011e04ec042816b02ea0c9c289875b00060392047d03f12aa261203ac04500b601d401840378bea00da03ac075008a016c0934075800e011402d813b008a01d400e816b064e00ec38f90df036901d62fa809880b701d4360808f202d01160b5805b009a056405c801d04b602a4062812b01d20de40ef8044818b02e412d805b02b201340b585130eb6031408e8883015503160b5805b02b2013405c825b0a261d6c00e80a9018a04c406590df01a9032e0b58379008903162e6871b0a26)) (q (ReplayFast.packedGroup 4 0x1400b4011800625840028de90022004c76881070181004e0018961000a37a40088f1f1daa03fc060400d8b22003400289611bd2004c008d1db25e200447684013801a25840058591040a000400c80030b2210cc6fc8616801b000c47080030b22002c006877f002610cc30b4013800600344ae800b0b22081400080070036000c2c8800d0856257400580151a8618447368ed31db213e406f80130cae087200ac015001a002c2c882050002164c7298ee3093e3b8200dc1110033164c76d401580061644003800d0efe006a006c4ef0005002e001800b12c245ec19c400b800602cc0528007001600146f4800d1dae136c00a845b1daa00f46748ed0802b000c4b883b0801b000c00280af097600540a980332135002e001869709de451476b8019001602bc003800d1db2006c24f8e511a864b5c21580de8037013c2d68c8280331a54001401581660294003800508b637a407f8ed4802300f476a400b800602cc057800701f20044005800f1db2006434a801480330124005c003001602cc0528007228a04cc002845b0672005e6f481091da900560fb81008023000c34a80af0166001c07c80191db2003e19c800b8126000a004c859001d001e6818002800b00140018d03000e002432c8663209e1a4435482d70e6a02842118587017a) (q (ReplayFast.packedGroup 2 0xc540018009001e000c002800109de252a000c003000a1a5c0018011001a004c005820500020164002800715ea07cc0fa917b000e32e45d6829b1d7a436c86288f911ea0acc156824f1daa3b6c2a680b71d0a08d4758841b21b2395476c4013800a2384001401180064514002c01112c2000c099800708aa) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31762 : (runProg 6 (evenMask 217) (s31762,get4 s31762 0) p31762).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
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
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h31 h48 h52 h63 h64 h76 h80 h84 h90 h93 h94 h99 h102 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s31762 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3877,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5039 u48 48),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1931,(R Z5690 u48 48),Z1931,Z1931⟩,⟨(R u63 Z2834 63),Z6919,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z271,(R Z4355 u117 117),Z271,Z271⟩,⟨(R u71 Z1167 71),Z5287,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2159,(R (R Z5798 u48 48) u117 117),Z2159,Z2159⟩,⟨(R u121 Z3048 121),(R Z7418 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z4539 u102 102) u117 117),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1391,Z5501,Z1391,Z1391⟩,⟨(R Z2320 u61 61),(R Z6044 u80 80),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3413⟩,⟨⟨Z664,Z4723,Z664,Z664⟩,⟨Z1736,(R Z5605 u102 102),Z1736,Z1736⟩,⟨Z2585,(R Z6409 u28 28),Z2585,Z2585⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4067 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1032,Z5220,Z1032,Z1032⟩,⟨(R u7 Z1997 7),(R Z5714 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2888,Z6976,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4407 u93 93) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1217,(R Z5308 u117 117),Z1217,Z1217⟩,⟨Z2202,Z5823,Z2202,Z2202⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7592 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4596 u48 48),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5527 u93 93),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u62 Z2367 62),Z6120,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3470⟩,⟨⟨(R u7 Z716 7),(R Z4967 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u99 Z1796 99),Z5626,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u52 Z2667 52),(R Z6497 u31 31),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4111,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1088,Z5244,Z1088,Z1088⟩,⟨(R Z2054 u48 48),(R Z5741 u102 102),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u57 Z2935 57),(R Z7097 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4444 u48 48),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5443 u102 102),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2250,(R Z5850 u48 48),Z2250,Z2250⟩,⟨(R u126 Z3304 126),(R Z7691 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u76 Z582 76),Z4639,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5561 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2432,Z6232,Z2432,Z2432⟩,Z3534⟩,⟨⟨(R (R Z784 u12 12) u48 48),Z4993,(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨(R u52 Z1834 52),(R Z5648 u117 117),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2683 52),(R Z6597 u31 31),(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3780⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4235,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1123 u94 94),(R Z5263 u102 102),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2086 57),(R Z5769 u48 48),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2961 121),(R Z7303 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4491,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5471,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u76 Z2281 76),Z5968,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3352,(R Z7765 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z618,(R Z4680 u117 117),Z618,Z618⟩,⟨(R u65 Z1694 65),(R (R Z5582 u93 93) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2504 u80 80),(R (R Z6312 u28 28) u80 80),(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3619⟩,⟨⟨(R u90 Z895 90),(R Z5014 u48 48),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1873,Z5669,Z1873,Z1873⟩,⟨(R u62 Z2777 62),(R Z6808 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3881,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z971 20),Z5045,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1937,Z5695,Z1937,Z1937⟩,⟨Z2848,(R Z6923 u31 31),Z2848,Z2848⟩⟩,⟨⟨(R Z295 u102 102),Z4364,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1174 71),(R Z5292 u48 48),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2171,Z5804,Z2171,Z2171⟩,⟨Z3071,(R (R Z7457 u31 31) u80 80),Z3071,Z3071⟩⟩,⟨⟨Z473,(R Z4548 u102 102),Z473,Z473⟩,⟨(R u90 Z1424 90),(R Z5509 u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2336,Z6057,Z2336,Z2336⟩,Z3424⟩,⟨⟨Z683,Z4925,Z683,Z683⟩,⟨Z1752,(R Z5610 u48 48),Z1752,Z1752⟩,⟨(R (R Z2608 u116 116) u122 122),Z6432,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4080 u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1047,(R Z5227 u93 93),Z1047,Z1047⟩,⟨(R u71 Z2013 71),(R (R Z5725 u48 48) u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2908,Z6986,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z324 71),(R Z4415 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1228,(R Z5423 u93 93),Z1228,Z1228⟩,⟨Z2222,Z5829,Z2222,Z2222⟩,⟨(R u126 Z3201 126),(R Z7599 u31 31),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4608 u117 117),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u62 Z1509 62),(R (R (R Z5538 u93 93) u102 102) u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2384 126),Z6160,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3501⟩,⟨⟨(R u71 Z745 71),(R (R Z4975 u93 93) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u99 Z1808 99),Z5630,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u52 Z2671 52),Z6532,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4116,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1100,Z5249,Z1100,Z1100⟩,⟨Z2062,(R (R Z5747 u102 102) u117 117),Z2062,Z2062⟩,⟨(R u57 Z2940 57),(R Z7140 u31 31),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4452,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u90 Z1316 90),(R Z5447 u48 48),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2269,(R Z5857 u117 117),Z2269,Z2269⟩,⟨Z3318,(R Z7701 u31 31),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z592 76),(R Z4651 u48 48),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1637,(R (R Z5567 u48 48) u93 93),Z1637,Z1637⟩,⟨(R Z2450 u127 127),Z6248,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3579⟩,⟨⟨(R u1 Z828 1),Z4997,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u52 Z1838 52),(R Z5655 u102 102),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2723,Z6672,Z2723,Z2723⟩,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4247,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1128 u94 94),Z5268,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2115 121),Z5776,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7337,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4504,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1369,(R Z5477 u117 117),Z1369,Z1369⟩,⟨Z2285,Z5984,Z2285,Z2285⟩,⟨Z3372,(R Z7787 u31 31),Z3372,Z3372⟩⟩,⟨⟨Z632,Z4688,Z632,Z632⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5589,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u57 Z2512 57),(R Z6340 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3637⟩,⟨⟨(R u90 Z908 90),Z5019,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1893,Z5675,Z1893,Z1893⟩,⟨(R u62 Z2786 62),(R (R Z6839 u28 28) u31 31),(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3885,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u52 (R u20 Z977 20) 52),(R Z5051 u117 117),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨Z1949,(R Z5702 u117 117),Z1949,Z1949⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z6937 u31 31) u80 80),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4380 u93 93) u102 102),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1191,(R Z5296 u48 48),Z1191,Z1191⟩,⟨(R Z2183 u122 122),(R Z5811 u117 117),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7502 u28 28),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4571,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z5517 u93 93) u117 117),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2345,(R Z6065 u31 31),Z2345,Z2345⟩,Z3441⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4933 u117 117),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R Z1759 u102 102),Z5615,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2613,(R Z6456 u28 28),Z2613,Z2613⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4091,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5232 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R (R Z5732 u48 48) u102 102),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z2924,(R Z7003 u31 31),Z2924,Z2924⟩⟩,⟨⟨(R u71 Z331 71),(R Z4428 u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1232,(R Z5429 u93 93),Z1232,Z1232⟩,⟨(R u99 Z2230 99),Z5835,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u63 Z3228 63),(R (R Z7643 u28 28) u31 31),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z535,(R Z4623 u48 48),Z535,Z535⟩,⟨(R u62 Z1520 62),(R Z5548 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2396 u102 102),Z6184,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3519⟩,⟨⟨(R u71 Z751 71),Z4983,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5636 u48 48),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u52 (R u20 Z2675 20) 52),(R Z6560 u28 28),(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4204,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,(R Z5254 u117 117),Z1105,Z1105⟩,⟨Z2075,Z5756,Z2075,Z2075⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7248 u28 28) u31 31),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z364 71),Z4460,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5452,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2273,(R Z5864 u117 117),Z2273,Z2273⟩,⟨Z3323,(R (R Z7733 u28 28) u31 31),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4660 u48 48) u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5572 u93 93),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2482,Z6264,Z2482,Z2482⟩,Z3594⟩,⟨⟨(R u65 Z847 65),(R Z5004 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 Z1849 99),(R (R Z5659 u102 102) u117 117),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨Z2738,Z6708,Z2738,Z2738⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4324,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),Z5275,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2123 121),(R Z5783 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7357 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4516 u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1378,Z5486,Z1378,Z1378⟩,⟨Z2289,Z6008,Z2289,Z2289⟩,⟨Z3380,Z7847,Z3380,Z3380⟩⟩,⟨⟨(R Z650 u93 93),Z4700,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1720,Z5593,Z1720,Z1720⟩,⟨(R u121 Z2542 121),Z6360,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3665⟩,⟨⟨Z917,Z5027,Z917,Z917⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5680 u48 48),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u62 Z2792 62),(R Z6852 u31 31),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4055,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u52 (R u20 Z989 20) 52),Z5209,(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨(R u7 Z1986 7),(R Z5709 u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6961 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4396 u48 48) u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u20 Z1199 20),(R Z5303 u117 117),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R Z2188 u122 122),(R Z5818 u48 48),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7578 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u90 Z485 90),Z4580,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1455,(R Z5522 u93 93),Z1455,Z1455⟩,⟨(R u62 Z2354 62),Z6092,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3451⟩,⟨⟨Z705,Z4958,Z705,Z705⟩,⟨(R Z1763 u102 102),(R Z5621 u117 117),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u99 Z2656 99),Z6484,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4100,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1079,Z5239,Z1079,Z1079⟩,⟨Z2042,(R (R Z5736 u48 48) u102 102),Z2042,Z2042⟩,⟨Z2928,(R Z7059 u31 31),Z2928,Z2928⟩⟩,⟨⟨(R u7 Z335 7),Z4436,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),Z5435,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2238,(R Z5844 u48 48),Z2238,Z2238⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z7655 u31 31),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z575 76),Z4631,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5556 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u63 Z2417 63),(R Z6200 u31 31),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3525⟩,⟨⟨(R Z779 u12 12),Z4988,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u52 Z1830 52),Z5641,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 (R u20 Z2679 20) 52),(R Z6580 u31 31),(R u52 (R u20 Z2679 20) 52),(R u52 (R u20 Z2679 20) 52)⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4224,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1112,(R Z5259 u102 102),Z1112,Z1112⟩,⟨(R Z2079 u102 102),Z5762,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u121 Z2957 121),(R Z7261 u31 31),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z386 u80 80),Z4477,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1341,(R Z5462 u102 102),Z1341,Z1341⟩,⟨(R u76 Z2277 76),Z5886,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3333,(R (R Z7738 u28 28) u31 31),Z3333,Z3333⟩⟩,⟨⟨Z605,(R Z4667 u48 48),Z605,Z605⟩,⟨(R u1 Z1677 1),(R (R Z5577 u93 93) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2497,(R Z6296 u80 80),Z2497,Z2497⟩,Z3614⟩,⟨⟨(R u65 Z854 65),(R Z5009 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1859,(R Z5665 u48 48),Z1859,Z1859⟩,⟨(R Z2744 u61 61),Z6795,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3827⟩⟩,⟨⟨⟨Z267,Z4340,Z267,Z267⟩,⟨(R u71 Z1158 71),Z5282,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2131,(R Z5792 u117 117),Z2131,Z2131⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7365 u31 31),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z447,(R (R Z4528 u48 48) u102 102),Z447,Z447⟩,⟨Z1386,(R Z5495 u117 117),Z1386,Z1386⟩,⟨Z2310,Z6028,Z2310,Z2310⟩,Z3386⟩,⟨⟨Z654,(R Z4712 u117 117),Z654,Z654⟩,⟨Z1729,(R Z5598 u102 102),Z1729,Z1729⟩,⟨(R u52 Z2561 52),Z6392,(R u52 Z2561 52),(R u52 Z2561 52)⟩,Z3672⟩,⟨⟨Z943,(R Z5032 u117 117),Z943,Z943⟩,⟨Z1925,Z5685,Z1925,Z1925⟩,⟨Z2825,(R Z6891 u28 28),Z2825,Z2825⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3878,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5040 u48 48),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1933,(R Z5691 u48 48),Z1933,Z1933⟩,⟨(R u63 Z2836 63),Z6920,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z284,(R Z4356 u117 117),Z284,Z284⟩,⟨(R u71 Z1169 71),(R Z5288 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2161,(R Z5799 u48 48),Z2161,Z2161⟩,⟨(R u121 Z3058 121),(R Z7433 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R (R Z4540 u102 102) u117 117),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1393,(R Z5503 u117 117),Z1393,Z1393⟩,⟨(R Z2321 u61 61),Z6048,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3415⟩,⟨⟨Z675,Z4724,Z675,Z675⟩,⟨Z1740,(R Z5606 u102 102),Z1740,Z1740⟩,⟨Z2596,(R Z6412 u28 28),Z2596,Z2596⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4068 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1038,(R Z5222 u93 93),Z1038,Z1038⟩,⟨(R u71 Z2007 71),(R Z5715 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u52 Z2897 52),Z6977,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4408 u93 93) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1222,Z5310,Z1222,Z1222⟩,⟨(R Z2210 u35 35),Z5825,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u126 Z3195 126),(R Z7593 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z518 u12 12),Z4600,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1472 u61 61),(R Z5529 u93 93),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u62 Z2368 62),Z6124,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3471⟩,⟨⟨(R u7 Z720 7),(R Z4971 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u99 Z1797 99),Z5627,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u52 Z2668 52),(R Z6500 u31 31),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4112,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1097,Z5245,Z1097,Z1097⟩,⟨(R Z2055 u48 48),(R (R Z5743 u102 102) u117 117),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2936 57),Z7127,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4447,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5444,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2256,(R Z5853 u117 117),Z2256,Z2256⟩,⟨(R u126 Z3305 126),(R Z7692 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u76 Z586 76),Z4640,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1606,(R (R Z5562 u93 93) u117 117),Z1606,Z1606⟩,⟨Z2434,(R Z6236 u80 80),Z2434,Z2434⟩,Z3572⟩,⟨⟨Z811,Z4994,Z811,Z811⟩,⟨(R u52 Z1835 52),Z5650,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u52 (R u20 Z2684 20) 52),(R Z6600 u31 31),(R u52 (R u20 Z2684 20) 52),(R u52 (R u20 Z2684 20) 52)⟩,Z3782⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4236,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R Z1124 u94 94),(R (R Z5264 u102 102) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2089 57),(R (R Z5770 u48 48) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2962 121),(R Z7322 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4495,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5474 u48 48),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2282,(R Z5972 u80 80),Z2282,Z2282⟩,⟨Z3353,(R Z7767 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z621,Z4683,Z621,Z621⟩,⟨(R u65 Z1695 65),(R Z5584 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2505 u80 80),(R (R Z6316 u31 31) u80 80),(R Z2505 u80 80),(R Z2505 u80 80)⟩,Z3620⟩,⟨⟨Z897,Z5015,Z897,Z897⟩,⟨Z1876,Z5670,Z1876,Z1876⟩,⟨(R u62 Z2780 62),Z6817,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3882,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 Z973 20),(R Z5047 u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1939,Z5696,Z1939,Z1939⟩,⟨Z2857,Z6926,Z2857,Z2857⟩⟩,⟨⟨(R Z296 u102 102),(R Z4371 u93 93),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1175 71),(R Z5293 u48 48),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2173,Z5805,Z2173,Z2173⟩,⟨(R u52 Z3079 52),Z7490,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4564 u48 48),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u76 Z1426 76),(R Z5513 u93 93),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2339,Z6060,Z2339,Z2339⟩,Z3425⟩,⟨⟨Z687,(R Z4926 u102 102),Z687,Z687⟩,⟨Z1753,Z5612,Z1753,Z1753⟩,⟨(R (R Z2610 u116 116) u122 122),Z6436,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3696⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4083,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1049,(R (R Z5228 u48 48) u93 93),Z1049,Z1049⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5726 u102 102),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z2913,(R (R Z6992 u28 28) u31 31),Z2913,Z2913⟩⟩,⟨⟨(R u71 Z325 71),(R Z4416 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1229 u84 84),(R (R Z5424 u48 48) u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u99 Z2223 99),Z5830,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u126 Z3202 126),(R Z7601 u31 31),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z525 76),Z4612,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u62 Z1510 62),(R (R Z5539 u93 93) u102 102),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2386 126),Z6172,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3503⟩,⟨⟨(R u71 Z746 71),(R Z4976 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5632 u48 48),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u52 Z2672 52),(R (R Z6536 u28 28) u31 31),(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4196,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1101,(R Z5251 u48 48),Z1101,Z1101⟩,⟨Z2064,(R (R Z5748 u102 102) u117 117),Z2064,Z2064⟩,⟨(R u57 Z2941 57),(R Z7141 u31 31),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4455 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u90 Z1322 90),Z5448,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2270,(R Z5858 u117 117),Z2270,Z2270⟩,⟨Z3320,Z7711,Z3320,Z3320⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z4652 u48 48),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R (R Z5568 u48 48) u93 93) u117 117),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R Z2451 u127 127),Z6252,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3589⟩,⟨⟨(R u65 Z840 65),(R Z4998 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 Z1845 99),(R (R Z5656 u48 48) u102 102),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2726,Z6680,Z2726,Z2726⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4248,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,(R Z5270 u48 48),Z1129,Z1129⟩,⟨(R u121 Z2117 121),Z5777,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7342,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4505,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1372,Z5478,Z1372,Z1372⟩,⟨(R u76 Z2286 76),Z5988,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3373,(R Z7791 u31 31),Z3373,Z3373⟩⟩,⟨⟨(R Z646 u93 93),(R Z4695 u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1703 65),Z5590,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2518 57),(R Z6348 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3641⟩,⟨⟨Z909,Z5021,Z909,Z909⟩,⟨Z1894,(R Z5676 u117 117),Z1894,Z1894⟩,⟨(R u62 Z2787 62),(R Z6840 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3886,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u52 (R u20 Z980 20) 52),(R Z5052 u117 117),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨Z1950,(R Z5703 u117 117),Z1950,Z1950⟩,⟨(R Z2874 u117 117),(R Z6942 u80 80),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4384 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u20 Z1193 20),Z5298,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2185 u122 122),(R Z5812 u117 117),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z3120 u122 122),Z7521,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4575 u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u90 Z1433 90),(R Z5518 u93 93),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2346,(R Z6068 u31 31),Z2346,Z2346⟩,Z3443⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4934,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R Z1760 u102 102),(R Z5618 u48 48),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u52 Z2620 52),(R Z6460 u31 31),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4092,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5233 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R Z5733 u48 48) u102 102),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R Z2925 u116 116),(R Z7005 u31 31),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4431,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1233 u84 84),Z5431,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u99 Z2232 99),(R Z5838 u48 48),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7644 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z538,(R Z4624 u48 48),Z538,Z538⟩,⟨Z1584,(R Z5549 u93 93),Z1584,Z1584⟩,⟨Z2401,Z6188,Z2401,Z2401⟩,Z3521⟩,⟨⟨(R Z754 u80 80),(R Z4984 u48 48),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5638,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u52 (R u20 Z2676 20) 52),(R Z6568 u28 28),(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4212 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1106,Z5255,Z1106,Z1106⟩,⟨Z2076,(R Z5757 u117 117),Z2076,Z2076⟩,⟨(R u121 Z2954 121),(R Z7256 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4463,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5457 u48 48) u102 102),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2274,Z5866,Z2274,Z2274⟩,⟨Z3324,(R (R Z7735 u28 28) u31 31),Z3324,Z3324⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z4663 u48 48),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R Z5573 u93 93) u117 117),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2485,Z6272,Z2485,Z2485⟩,Z3595⟩,⟨⟨(R u65 Z849 65),(R (R Z5005 u48 48) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 Z1851 99),(R Z5660 u102 102),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R Z2740 u61 61),Z6718,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4328 u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),Z5277,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2125 121),(R Z5784 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3021 57),(R Z7359 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4523 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1379,(R Z5488 u48 48),Z1379,Z1379⟩,⟨Z2295,Z6012,Z2295,Z2295⟩,Z3382⟩,⟨⟨(R Z651 u93 93),Z4703,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1723,(R Z5594 u117 117),Z1723,Z1723⟩,⟨(R u121 Z2547 121),(R Z6364 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3666⟩,⟨⟨(R u20 Z919 20),(R Z5029 u48 48),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R (R Z1921 u102 102) u117 117),Z5681,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u126 Z2809 126),Z6858,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4056,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,Z5210,Z1023,Z1023⟩,⟨(R u7 Z1987 7),(R (R Z5710 u48 48) u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2878,Z6965,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z315 7),(R Z4400 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u20 Z1200 20),Z5304,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2189,(R (R Z5819 u48 48) u117 117),Z2189,Z2189⟩,⟨(R u62 Z3191 62),(R (R Z7588 u28 28) u31 31),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u90 Z486 90),Z4583,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1464,(R Z5523 u93 93),Z1464,Z1464⟩,⟨(R u62 Z2356 62),Z6104,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3456⟩,⟨⟨(R u7 Z707 7),Z4960,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1764 u102 102),Z5622,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u99 Z2658 99),Z6492,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4103,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1080,(R Z5240 u48 48),Z1080,Z1080⟩,⟨(R Z2051 u48 48),(R Z5738 u102 102),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R Z2929 u116 116),Z7064,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4439,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1251 57),(R Z5436 u48 48),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2242,(R Z5845 u48 48),Z2242,Z2242⟩,⟨(R u126 Z3301 126),Z7674,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u76 Z576 76),Z4632,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5557 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2423 u48 48),Z6212,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3527⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z4989,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1831,(R Z5643 u117 117),Z1831,Z1831⟩,⟨(R u52 Z2680 52),(R Z6584 u31 31),(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3763⟩⟩,⟨⟨⟨Z141,(R Z4227 u48 48),Z141,Z141⟩,⟨Z1114,(R Z5260 u102 102),Z1114,Z1114⟩,⟨Z2081,Z5763,Z2081,Z2081⟩,⟨(R u121 Z2958 121),(R Z7264 u31 31),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z387,Z4480,Z387,Z387⟩,⟨Z1355,(R Z5466 u48 48),Z1355,Z1355⟩,⟨(R u76 Z2278 76),(R Z5918 u31 31),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3339,(R (R Z7740 u28 28) u31 31),Z3339,Z3339⟩⟩,⟨⟨Z606,(R Z4668 u48 48),Z606,Z606⟩,⟨(R u1 Z1678 1),(R Z5578 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2501,(R Z6300 u80 80),Z2501,Z2501⟩,Z3615⟩,⟨⟨(R u65 Z856 65),(R Z5010 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1862,Z5666,Z1862,Z1862⟩,⟨(R Z2745 u61 61),(R Z6796 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3830⟩⟩,⟨⟨⟨Z268,(R Z4343 u48 48),Z268,Z268⟩,⟨(R u71 Z1161 71),Z5283,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,Z5794,Z2136,Z2136⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7366 u31 31),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z458,(R Z4531 u102 102),Z458,Z458⟩,⟨Z1387,Z5496,Z1387,Z1387⟩,⟨(R Z2316 u61 61),Z6032,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3388⟩,⟨⟨Z656,(R Z4713 u117 117),Z656,Z656⟩,⟨Z1732,(R Z5600 u102 102),Z1732,Z1732⟩,⟨(R u52 Z2563 52),Z6400,(R u52 Z2563 52),(R u52 Z2563 52)⟩,Z3674⟩,⟨⟨Z958,Z5033,Z958,Z958⟩,⟨Z1926,(R Z5687 u48 48),Z1926,Z1926⟩,⟨(R u63 Z2827 63),(R Z6892 u31 31),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z5043 u117 117),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1934,Z5693,Z1934,Z1934⟩,⟨Z2837,Z6921,Z2837,Z2837⟩⟩,⟨⟨Z290,Z4360,Z290,Z290⟩,⟨(R u71 Z1171 71),Z5289,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2162,(R Z5800 u48 48),Z2162,Z2162⟩,⟨(R u121 Z3059 121),(R (R (R Z7444 u28 28) u31 31) u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4544 u102 102),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u90 Z1421 90),(R Z5504 u117 117),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2325,Z6052,Z2325,Z2325⟩,Z3417⟩,⟨⟨Z676,(R Z4923 u93 93),Z676,Z676⟩,⟨Z1741,Z5608,Z1741,Z1741⟩,⟨Z2605,(R Z6416 u31 31),Z2605,Z2605⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4071,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1044,(R Z5223 u93 93),Z1044,Z1044⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z5720 u102 102),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R Z2902 u64 64),Z6981,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4411 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1223,(R Z5418 u93 93),Z1223,Z1223⟩,⟨(R u99 Z2217 99),Z5826,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u126 Z3197 126),(R Z7594 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z520 76),Z4603,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5530 u93 93),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u126 Z2377 126),(R Z6136 u31 31),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3472⟩,⟨⟨(R u7 Z723 7),(R (R Z4972 u48 48) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 Z1799 99),(R Z5628 u117 117),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u52 Z2669 52),Z6512,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4113,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1098,(R Z5247 u102 102),Z1098,Z1098⟩,⟨(R Z2056 u48 48),(R Z5744 u102 102),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2937 57),(R Z7137 u31 31),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4448,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1276 121),Z5445,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2264 u12 12) u48 48),Z5854,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨(R u126 Z3306 126),(R Z7693 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z587 76),Z4643,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z5564 u93 93),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R Z2448 u127 127),Z6240,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3574⟩,⟨⟨(R u1 Z817 1),(R Z4995 u48 48),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1836,(R Z5653 u102 102),Z1836,Z1836⟩,⟨(R u52 (R u20 Z2685 20) 52),Z6656,(R u52 (R u20 Z2685 20) 52),(R u52 (R u20 Z2685 20) 52)⟩,Z3801⟩⟩,⟨⟨⟨Z194,(R Z4240 u117 117),Z194,Z194⟩,⟨(R Z1126 u94 94),(R Z5265 u102 102),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2095 57),(R Z5771 u48 48),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2963 121),(R Z7333 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4496,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1365 u28 28),Z5475,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u76 Z2283 76),Z5976,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3355,(R Z7771 u31 31),Z3355,Z3355⟩⟩,⟨⟨Z626,Z4684,Z626,Z626⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5587 u102 102),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R Z2506 u80 80),(R Z6328 u80 80),(R Z2506 u80 80),(R Z2506 u80 80)⟩,Z3633⟩,⟨⟨(R u90 Z899 90),(R Z5017 u117 117),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1879,(R Z5673 u48 48),Z1879,Z1879⟩,⟨(R u62 Z2781 62),(R Z6829 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3883,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u52 (R u20 Z974 20) 52),Z5048,(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z1947,Z5699,Z1947,Z1947⟩,⟨Z2858,Z6928,Z2858,Z2858⟩⟩,⟨⟨(R Z297 u102 102),(R Z4372 u93 93),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1182,(R (R Z5294 u48 48) u117 117),Z1182,Z1182⟩,⟨Z2177,Z5808,Z2177,Z2177⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7491 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4567,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1427,(R (R Z5514 u48 48) u93 93),Z1427,Z1427⟩,⟨Z2342,(R Z6061 u28 28),Z2342,Z2342⟩,Z3427⟩,⟨⟨Z696,Z4929,Z696,Z696⟩,⟨Z1754,(R Z5613 u117 117),Z1754,Z1754⟩,⟨(R Z2611 u122 122),Z6440,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3707⟩⟩,⟨⟨⟨Z35,Z4084,Z35,Z35⟩,⟨(R Z1072 u117 117),(R Z5229 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2018 71),(R Z5729 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2914,(R Z6995 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z326 71),Z4424,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1230 u84 84),(R Z5425 u93 93),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u99 Z2224 99),(R Z5832 u117 117),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u126 Z3207 126),(R Z7633 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z526 76),Z4615,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u62 Z1515 62),(R (R Z5540 u93 93) u102 102),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2390 126),(R Z6176 u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3505⟩,⟨⟨(R u71 Z748 71),(R Z4977 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5633 u48 48),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u52 (R u20 Z2673 20) 52),(R Z6548 u28 28),(R u52 (R u20 Z2673 20) 52),(R u52 (R u20 Z2673 20) 52)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4200 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1102,Z5252,Z1102,Z1102⟩,⟨Z2073,(R Z5750 u102 102),Z2073,Z2073⟩,⟨(R u57 Z2945 57),(R Z7217 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4456 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u90 Z1328 90),(R Z5450 u117 117),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2271,Z5860,Z2271,Z2271⟩,⟨Z3321,Z7724,Z3321,Z3321⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4655 u48 48),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R Z1654 u94 94),(R (R Z5569 u48 48) u93 93),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2452 u127 127),(R Z6256 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3591⟩,⟨⟨(R u65 Z843 65),Z4999,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 Z1846 99),(R Z5657 u102 102),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2729,Z6688,Z2729,Z2729⟩,Z3808⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4319,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5273 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),Z5780,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7353 u28 28) u31 31),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4507,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1373,Z5482,Z1373,Z1373⟩,⟨(R u76 Z2287 76),(R Z5992 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3375,(R Z7793 u31 31),Z3375,Z3375⟩⟩,⟨⟨Z647,(R Z4696 u117 117),Z647,Z647⟩,⟨(R u65 Z1704 65),(R Z5591 u48 48),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2535 121),Z6352,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3661⟩,⟨⟨(R u90 Z910 90),(R Z5022 u48 48),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1895,Z5677,Z1895,Z1895⟩,⟨(R u62 Z2789 62),(R Z6843 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3898,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u52 (R u20 Z983 20) 52),Z5054,(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨Z1977,Z5705,Z1977,Z1977⟩,⟨(R (R Z2875 u117 117) u127 127),Z6953,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4388 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u20 Z1195 20),(R Z5299 u117 117),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R Z2186 u122 122),Z5814,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R Z3121 u116 116) u122 122),(R (R Z7522 u28 28) u31 31),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z4576 u117 117),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5519 u93 93),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2347,Z6080,Z2347,Z2347⟩,Z3445⟩,⟨⟨(R Z703 u94 94),Z4935,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1761 u102 102),Z5619,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u99 Z2651 99),Z6472,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4095 u48 48),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,Z5235,Z1076,Z1076⟩,⟨(R u71 Z2023 71),(R (R (R Z5734 u48 48) u102 102) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2926 u116 116),(R Z7008 u31 31),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4432,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1234 u84 84),Z5433,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u99 Z2233 99),(R Z5840 u48 48),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z7646 u28 28),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z545 u67 67),Z4627,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1585,(R (R Z5552 u48 48) u93 93),Z1585,Z1585⟩,⟨(R u63 Z2413 63),Z6192,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3522⟩,⟨⟨Z761,Z4985,Z761,Z761⟩,⟨Z1818,(R Z5639 u117 117),Z1818,Z1818⟩,⟨(R u52 Z2677 52),(R Z6572 u31 31),(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4216,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,Z5256,Z1108,Z1108⟩,⟨(R Z2077 u102 102),Z5759,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u121 Z2955 121),(R Z7259 u31 31),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4464,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5458 u102 102),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u76 Z2275 76),(R Z5869 u117 117),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3326,(R (R Z7736 u28 28) u31 31),Z3326,Z3326⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z4664 u48 48),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1659,(R Z5574 u93 93),Z1659,Z1659⟩,⟨Z2488,Z6276,Z2488,Z2488⟩,Z3596⟩,⟨⟨(R u65 Z851 65),(R Z5006 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 Z1853 99),(R Z5661 u102 102),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R Z2741 u61 61),Z6720,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4332,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5278 u48 48),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),Z5786,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3022 57),(R Z7362 u31 31),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z436,(R Z4524 u102 102),Z436,Z436⟩,⟨Z1384,(R Z5489 u48 48),Z1384,Z1384⟩,⟨Z2304,Z6016,Z2304,Z2304⟩,Z3384⟩,⟨⟨Z652,Z4704,Z652,Z652⟩,⟨Z1724,Z5595,Z1724,Z1724⟩,⟨(R u121 Z2548 121),(R Z6368 u31 31),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3668⟩,⟨⟨(R u20 Z922 20),Z5030,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R Z1922 u102 102) u117 117),Z5682,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u126 Z2813 126),Z6859,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4063,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1027,(R Z5211 u102 102),Z1027,Z1027⟩,⟨(R u7 Z1992 7),(R Z5711 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u52 Z2884 52),(R Z6972 u28 28),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4403 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1210,Z5305,Z1210,Z1210⟩,⟨Z2193,(R Z5820 u48 48),Z2193,Z2193⟩,⟨(R u62 Z3192 62),(R Z7589 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z493,Z4584,Z493,Z493⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z5525 u48 48) u93 93),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u62 Z2358 62),Z6108,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3458⟩,⟨⟨(R u7 Z710 7),Z4964,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u99 Z1793 99),Z5623,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u99 Z2659 99),(R Z6493 u28 28),(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4107 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1082,Z5241,Z1082,Z1082⟩,⟨(R Z2052 u48 48),(R (R Z5739 u102 102) u117 117),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R Z2930 u116 116),(R (R Z7072 u28 28) u80 80),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4440,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1254 57),(R Z5439 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2244,(R (R Z5847 u48 48) u117 117),Z2244,Z2244⟩,⟨(R u126 Z3302 126),(R (R Z7688 u28 28) u31 31),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4635 u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5559 u48 48) u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2428,Z6216,Z2428,Z2428⟩,Z3528⟩,⟨⟨(R (R Z781 u12 12) u48 48),(R Z4991 u102 102),(R (R Z781 u12 12) u48 48),(R (R Z781 u12 12) u48 48)⟩,⟨(R u52 Z1832 52),Z5644,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 (R u20 Z2681 20) 52),(R Z6588 u31 31),(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩,Z3775⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4228 u48 48),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1115,(R (R Z5261 u48 48) u102 102),Z1115,Z1115⟩,⟨(R Z2082 u102 102),Z5766,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u121 Z2959 121),(R (R Z7297 u28 28) u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4484,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1361,Z5467,Z1361,Z1361⟩,⟨Z2279,Z5956,Z2279,Z2279⟩,⟨Z3341,(R Z7743 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z609,Z4675,Z609,Z609⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5579 u93 93),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R Z2502 u80 80),(R Z6304 u80 80),(R Z2502 u80 80),(R Z2502 u80 80)⟩,Z3616⟩,⟨⟨Z864,Z5012,Z864,Z864⟩,⟨(R Z1870 u116 116),Z5667,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2772,Z6805,Z2772,Z2772⟩,Z3833⟩⟩,⟨⟨⟨Z269,(R Z4344 u48 48),Z269,Z269⟩,⟨(R u71 Z1163 71),(R Z5285 u48 48),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2151,(R Z5796 u48 48),Z2151,Z2151⟩,⟨(R u121 Z3046 121),(R Z7369 u31 31),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4532 u102 102),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1389,Z5497,Z1389,Z1389⟩,⟨(R Z2318 u61 61),Z6036,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3390⟩,⟨⟨Z657,(R Z4715 u117 117),Z657,Z657⟩,⟨Z1734,(R (R Z5601 u48 48) u102 102),Z1734,Z1734⟩,⟨(R u52 Z2572 52),Z6404,(R u52 Z2572 52),(R u52 Z2572 52)⟩,Z3675⟩,⟨⟨Z961,Z5034,Z961,Z961⟩,⟨Z1927,(R Z5688 u48 48),Z1927,Z1927⟩,⟨Z2829,Z6901,Z2829,Z2829⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3880,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z969 u67 67),Z5044,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1935,(R Z5694 u117 117),Z1935,Z1935⟩,⟨(R u63 Z2839 63),(R Z6922 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z294,Z4363,Z294,Z294⟩,⟨(R u71 Z1172 71),Z5290,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2164,Z5802,Z2164,Z2164⟩,⟨(R u121 Z3060 121),(R (R Z7455 u31 31) u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4547 u102 102),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5506,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2334,Z6056,Z2334,Z2334⟩,Z3422⟩,⟨⟨Z677,Z4924,Z677,Z677⟩,⟨Z1746,Z5609,Z1746,Z1746⟩,⟨(R (R Z2607 u116 116) u122 122),Z6428,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4072,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1046,(R Z5225 u93 93),Z1046,Z1046⟩,⟨(R u71 Z2012 71),(R Z5723 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2907,(R Z6982 u28 28),Z2907,Z2907⟩⟩,⟨⟨(R u71 Z322 71),(R Z4412 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1224,(R Z5419 u93 93),Z1224,Z1224⟩,⟨(R u99 Z2220 99),(R Z5828 u117 117),(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u126 Z3198 126),(R Z7596 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4607 u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u62 Z1504 62),(R (R (R Z5535 u48 48) u93 93) u102 102),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2380 126),Z6148,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3475⟩,⟨⟨(R u71 Z742 71),(R Z4973 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u99 Z1805 99),Z5629,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u52 (R u20 Z2670 20) 52),Z6524,(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4115,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1099,Z5248,Z1099,Z1099⟩,⟨Z2061,(R Z5745 u102 102),Z2061,Z2061⟩,⟨(R u57 Z2939 57),(R Z7139 u31 31),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4451,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1277 121),Z5446,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2267 u12 12) u48 48),Z5855,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨(R Z3315 u127 127),(R Z7696 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u76 Z588 76),Z4644,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R Z5566 u48 48) u93 93),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨Z2449,Z6244,Z2449,Z2449⟩,Z3575⟩,⟨⟨(R u1 Z823 1),Z4996,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u52 Z1837 52),(R Z5654 u102 102),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 (R u20 Z2686 20) 52),Z6664,(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4244,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1127 u94 94),(R Z5266 u102 102),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2112 121),(R Z5772 u48 48),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7334 u31 31),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4499 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5476,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u76 Z2284 76),Z5980,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3359,(R Z7786 u31 31),Z3359,Z3359⟩⟩,⟨⟨Z629,Z4687,Z629,Z629⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5588,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u57 Z2509 57),(R Z6332 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3635⟩,⟨⟨(R u90 Z907 90),Z5018,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1885,Z5674,Z1885,Z1885⟩,⟨(R u62 Z2783 62),Z6838,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3884,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z976 20),Z5049,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1948,Z5700,Z1948,Z1948⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z6936 u28 28) u80 80),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4379 u93 93) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u20 Z1187 20),(R Z5295 u48 48),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2180,Z5809,Z2180,Z2180⟩,⟨(R (R Z3118 u116 116) u122 122),Z7500,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u76 Z479 76),Z4568,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u76 Z1430 76),(R Z5515 u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2344,(R Z6064 u28 28),Z2344,Z2344⟩,Z3430⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4931,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1758,Z5614,Z1758,Z1758⟩,⟨(R (R Z2612 u116 116) u122 122),Z6452,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4087,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5231 u93 93) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2019 71),(R Z5730 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2920,(R Z7000 u28 28),Z2920,Z2920⟩⟩,⟨⟨(R u71 Z330 71),(R Z4427 u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1231 u84 84),(R (R Z5427 u93 93) u117 117),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u99 Z2226 99),(R Z5833 u117 117),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7634 u31 31),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u76 Z529 76),Z4616,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u62 Z1516 62),(R (R Z5544 u48 48) u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2393 126),Z6180,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3517⟩,⟨⟨(R u71 Z749 71),Z4979,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R (R Z5634 u48 48) u117 117),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u52 Z2674 52),(R Z6552 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4203,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1103,Z5253,Z1103,Z1103⟩,⟨Z2074,(R Z5754 u48 48),Z2074,Z2074⟩,⟨(R u57 Z2947 57),(R Z7239 u31 31),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4459,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5451,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u76 Z2272 76),(R Z5863 u117 117),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3322,Z7729,Z3322,Z3322⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z4659 u48 48) u117 117),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5570 u48 48) u93 93),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R Z2453 u127 127),(R Z6260 u31 31),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3593⟩,⟨⟨(R u65 Z845 65),Z5000,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 Z1848 99),(R Z5658 u102 102),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2735,Z6692,Z2735,Z2735⟩,Z3809⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4320,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),Z5274,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2121 121),Z5781,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3018,(R Z7356 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z428 65),Z4508,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1375,(R Z5484 u117 117),Z1375,Z1375⟩,⟨(R u76 Z2288 76),(R Z5996 u31 31),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3376,Z7808,Z3376,Z3376⟩⟩,⟨⟨(R Z649 u93 93),Z4699,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1712,Z5592,Z1712,Z1712⟩,⟨(R u121 Z2541 121),Z6356,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3663⟩,⟨⟨(R Z913 u84 84),Z5024,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1897,Z5678,Z1897,Z1897⟩,⟨(R u62 Z2790 62),(R Z6844 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3914,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u52 (R u20 Z986 20) 52),(R Z5208 u93 93),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨(R u7 Z1981 7),(R Z5708 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2876 u127 127),Z6960,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4392 u93 93),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1197,Z5301,Z1197,Z1197⟩,⟨(R Z2187 u122 122),(R Z5817 u48 48),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7568 u28 28),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u90 Z483 90),Z4579,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u76 Z1439 76),(R (R Z5521 u93 93) u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2348,Z6084,Z2348,Z2348⟩,Z3446⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4954,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1762,Z5620,Z1762,Z1762⟩,⟨(R u99 Z2655 99),Z6476,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4096 u48 48),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1077,(R Z5236 u102 102),Z1077,Z1077⟩,⟨Z2030,(R (R Z5735 u48 48) u102 102),Z2030,Z2030⟩,⟨(R Z2927 u116 116),(R Z7058 u28 28),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨Z334,Z4435,Z334,Z334⟩,⟨Z1235,Z5434,Z1235,Z1235⟩,⟨(R u99 Z2235 99),(R Z5841 u48 48),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z7647 u28 28),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z574 76),Z4628,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1600 u93 93),(R Z5554 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u63 Z2415 63),(R Z6196 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3524⟩,⟨⟨Z772,(R Z4987 u117 117),Z772,Z772⟩,⟨Z1829,Z5640,Z1829,Z1829⟩,⟨(R u52 Z2678 52),(R Z6577 u31 31),(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4220,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1109,(R Z5258 u102 102),Z1109,Z1109⟩,⟨(R Z2078 u102 102),(R Z5761 u48 48),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 Z2956 121),(R Z7260 u31 31),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4475,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5461 u102 102),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2276,Z5874,Z2276,Z2276⟩,⟨Z3328,(R (R Z7737 u28 28) u31 31),Z3328,Z3328⟩⟩,⟨⟨Z599,(R Z4665 u48 48),Z599,Z599⟩,⟨(R u1 Z1666 1),(R Z5575 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2491,Z6292,Z2491,Z2491⟩,Z3613⟩,⟨⟨(R u65 Z853 65),(R (R Z5008 u102 102) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1857,Z5664,Z1857,Z1857⟩,⟨(R Z2743 u61 61),Z6793,(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3826⟩⟩,⟨⟨⟨Z247,Z4336,Z247,Z247⟩,⟨(R u7 Z1148 7),Z5280,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),Z5791,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7364 u31 31),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z440,(R (R Z4527 u48 48) u102 102),Z440,Z440⟩,⟨Z1385,(R Z5492 u48 48),Z1385,Z1385⟩,⟨Z2308,Z6020,Z2308,Z2308⟩,Z3385⟩,⟨⟨Z653,(R Z4711 u117 117),Z653,Z653⟩,⟨Z1726,Z5596,Z1726,Z1726⟩,⟨Z2560,Z6380,Z2560,Z2560⟩,Z3671⟩,⟨⟨(R u20 Z926 20),Z5031,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1923 u117 117),Z5684,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z2816 126),Z6874,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4064,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1028,Z5216,Z1028,Z1028⟩,⟨(R u7 Z1993 7),(R (R Z5713 u102 102) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u52 Z2885 52),(R Z6973 u31 31),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4404 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1212,(R Z5307 u117 117),Z1212,Z1212⟩,⟨Z2196,(R Z5821 u48 48),Z2196,Z2196⟩,⟨(R u62 Z3193 62),(R Z7591 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4595 u48 48),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5526 u93 93),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u62 Z2365 62),(R Z6112 u80 80),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3469⟩,⟨⟨(R u7 Z714 7),(R Z4966 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u99 Z1794 99),(R Z5625 u48 48),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R Z2661 u116 116),(R Z6496 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4108 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1086,(R Z5243 u117 117),Z1086,Z1086⟩,⟨Z2053,(R Z5740 u102 102),Z2053,Z2053⟩,⟨(R u57 Z2933 57),(R (R Z7073 u31 31) u80 80),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4443 u48 48),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5441,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2245,(R (R Z5848 u48 48) u117 117),Z2245,Z2245⟩,⟨(R u126 Z3303 126),(R Z7689 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4636 u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1604 u127 127),(R Z5560 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2431,Z6224,Z2431,Z2431⟩,Z3531⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z4992,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1833,Z5645,Z1833,Z1833⟩,⟨(R u52 (R u20 Z2682 20) 52),(R Z6592 u31 31),(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩,Z3778⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4232,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1121,(R Z5262 u102 102),Z1121,Z1121⟩,⟨Z2083,(R Z5768 u48 48),Z2083,Z2083⟩,⟨(R u121 Z2960 121),(R (R Z7298 u31 31) u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4485 u48 48),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5470,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2280,Z5964,Z2280,Z2280⟩,⟨Z3351,(R Z7759 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z615,(R Z4679 u117 117),Z615,Z615⟩,⟨(R u65 Z1692 65),(R (R Z5581 u93 93) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2503 u80 80),(R Z6308 u80 80),(R Z2503 u80 80),(R Z2503 u80 80)⟩,Z3617⟩,⟨⟨(R u20 Z877 20),Z5013,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1871,(R Z5668 u117 117),Z1871,Z1871⟩,⟨(R u62 Z2774 62),Z6807,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3835⟩⟩,⟨⟨⟨Z270,Z4348,Z270,Z270⟩,⟨(R u71 Z1165 71),Z5286,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2157,(R Z5797 u48 48),Z2157,Z2157⟩,⟨(R u121 Z3047 121),(R (R Z7413 u28 28) u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4535 u102 102),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1390,Z5500,Z1390,Z1390⟩,⟨(R Z2319 u61 61),Z6040,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3412⟩,⟨⟨Z663,(R Z4716 u117 117),Z663,Z663⟩,⟨Z1735,(R (R Z5604 u102 102) u117 117),Z1735,Z1735⟩,⟨(R u52 Z2576 52),Z6408,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3677⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5036 u48 48),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1928,(R (R Z5689 u48 48) u117 117),Z1928,Z1928⟩,⟨(R u63 Z2830 63),Z6918,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z3876⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31762 ok31762)
