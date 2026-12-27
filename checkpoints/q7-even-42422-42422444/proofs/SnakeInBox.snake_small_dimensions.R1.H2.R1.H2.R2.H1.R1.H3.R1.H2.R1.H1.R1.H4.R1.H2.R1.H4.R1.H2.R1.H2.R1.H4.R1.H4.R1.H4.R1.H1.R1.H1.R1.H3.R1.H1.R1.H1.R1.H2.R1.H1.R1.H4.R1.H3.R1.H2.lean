import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s16368 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 8191048000041778364428) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1564823) (lf 53332622901328) (lf 125353654517846)) (node (lf 1695903) (lf 1613893) (lf 2023669) (lf 9150611967044938924060)) (node (lf 50031738724379) (lf 5436465223) (lf 3260687) (lf 9150593969139103825978)) (node (lf 12953329823) (lf 48934106488855) (lf 98965375467572) (lf 9150666041026793046100))) (node (node (node (lf 13221666949) (lf 8191210129628363997196) (lf 13221666949) (lf 13221666949)) (lf 855787295844155546) (lf 6778806307) (lf 1026943867054456843)) (node (lf 1812127763) (lf 125908377247941) (lf 991351) (lf 8412697176895033917484)) (node (lf 8043618172539877081226) (lf 16040845519) (lf 3342663) (lf 1080969471202082880)) (node (lf 1482885) (lf 16711885013) (lf 1080966172666970123) (lf 8412724223781565628506))) (node (node (node (lf 1400971) (lf 111061412429856) (lf 1400971) (lf 1400971)) (lf 4362592315) (lf 1621361844068098150) (lf 136348770959462)) (node (lf 10537312403) (lf 14497218758) (lf 2105533) (lf 8855392017465150701620)) (node (lf 103914386137229) (lf 123709085556881) (lf 85771235803164) (lf 8265096220299510841420)) (node (lf 26391299309580) (lf 999920078253867162) (lf 1116998268757737483) (lf 1117018059967348836))) (node (node (node (lf 112711552966797) (lf 14899019870) (lf 112711552966797) (lf 112711552966797)) (lf 140750441922748) (lf 62129789796432) (lf 981870486714236956)) (node (lf 1252017190627065862) (lf 42336231399437) (lf 3195139) (lf 864793388808405050)) (node (lf 10671579287) (lf 981901281160872082) (lf 981879286095626284) (lf 1008922871206690900)) (node (lf 3557187619) (lf 53332690034775) (lf 116557561380948) (lf 16443326538)))) (node (node (node (node (lf 1597579) (lf 7010483400919983849484) (lf 1597579) (lf 1597579)) (lf 1531963) (lf 123710025212113) (lf 136347495612427)) (node (lf 2214731785) (lf 55530505150469) (lf 2023651) (lf 9150422824656682041388)) (node (lf 102815008792731) (lf 7449731147) (lf 3277083) (lf 1080966172667330618)) (node (lf 15100813469) (lf 4353827965996922093590) (lf 864793387331960843) (lf 1080983764853276758))) (node (node (node (lf 581639) (lf 909804097522712588) (lf 581639) (lf 581639)) (lf 12685107381) (lf 57181383442500) (lf 1080987065200279648)) (node (lf 14161191059) (lf 56630687883331) (lf 974935) (lf 9150593961442522431532)) (node (lf 17594132414484) (lf 62128917192781) (lf 3228009) (lf 8855419045659984740416)) (node (lf 15369412781) (lf 2040025) (lf 918839882200645643) (lf 1026940568653824090))) (node (node (node (lf 42334217707533) (lf 122057199960106) (lf 42334217707533) (lf 42334217707533)) (lf 12953575611) (lf 15973761226) (lf 8264952078723155656732)) (node (lf 117108525670547) (lf 50032947060803) (lf 140753864720572) (lf 98962892308532)) (node (lf 8117414157133615939724) (lf 16174948497) (lf 1008892087766876188) (lf 1008918473160179788)) (node (lf 103365704237196) (lf 15101305051) (lf 981896874993221643) (lf 1103466580496564236))) (node (node (lf 7527046286980976582794) (lf 4765294659) (lf 140753663541456) (lf 1080949679992782876)) (node (lf 10671546515) (lf 42336164282380) (lf 3350935) (lf 9150503897146556252218)) (node (lf 14966579351) (lf 48384216547396) (lf 94567328956460) (lf 1117009263874195540)) (node (lf 12148170899) (lf 6376087631) (lf 1026937269984591883) (lf 2007144)))) (node (node (node (node (lf 872488965) (lf 107761535320076) (lf 872488965) (lf 872488965)) (lf 34088820228122) (lf 9445746397716005191888) (lf 1026940568519524363)) (node (lf 5436219409) (lf 15369543875) (lf 1859763) (lf 954857684774584364)) (node (lf 120409073885339) (lf 14027448519) (lf 3260715) (lf 9150503900445091135552)) (node (lf 12953329809) (lf 53332287348821) (lf 102260353220619) (lf 1080987063388209238))) (node (node (node (lf 145136608681990) (lf 10335158298) (lf 145136608681990) (lf 145136608681990)) (lf 12953559213) (lf 15369789637) (lf 125353654534244)) (node (lf 12013756563) (lf 13893165251) (lf 8121139304) (lf 9150666019036560490540)) (node (lf 88521223397525) (lf 14027448525) (lf 3219847) (lf 9150593972437638709312)) (node (lf 1400875) (lf 51683154018330) (lf 1008911876090232843) (lf 1117012562409209946))) (node (node (node (lf 95117487743109) (lf 122058542137406) (lf 95117487743109) (lf 95117487743109)) (lf 105565935583390) (lf 1957999) (lf 9150422815860589019164)) (node (lf 12147925125) (lf 120410282221763) (lf 7919616062) (lf 1008905279423381556)) (node (lf 6375612447) (lf 5839167571) (lf 85771235934236) (lf 9150593979034708475980)) (node (lf 7449600047) (lf 15101305045) (lf 1026932874555457612) (lf 1103475377529241626))) (node (node (lf 253963) (lf 13624713411) (lf 17181843664) (lf 8855419025868775440412)) (node (lf 14563942549) (lf 112713566560397) (lf 3293449) (lf 1008908577555529786)) (node (lf 53328528793629) (lf 119311307415701) (lf 864790088797028363) (lf 1008922871609426004)) (node (lf 1482805) (lf 123160269373646) (lf 1080980466318344203) (lf 1071961172301299720)))) (node (node (node (node (lf 10000375941) (lf 9396092940) (lf 10000375941) (lf 10000375941)) (lf 105015911211163) (lf 9445746397715736690848) (lf 1080983766665396314)) (node (lf 114359947894924) (lf 15369609413) (lf 2007269) (lf 1008900880974135340)) (node (lf 6862900449933387776138) (lf 14966972619) (lf 3277119) (lf 981890277923536960)) (node (lf 3422904355) (lf 15101272277) (lf 1008908580441292858) (lf 1117018059967332438))) (node (node (node (lf 352267) (lf 130852219371546) (lf 352267) (lf 352267)) (lf 12684992669) (lf 62129454243941) (lf 131948912361483)) (node (lf 29139004465171) (lf 14564335813) (lf 136905708437720) (lf 9150503893848021368884)) (node (lf 121506572230797) (lf 15101206733) (lf 918820090991050763) (lf 1080969471202213952)) (node (lf 12550774955) (lf 122610245066907) (lf 105562445234240) (lf 9150612004428334268512))) (node (node (node (lf 112711552868493) (lf 13288407110) (lf 112711552868493) (lf 112711552868493)) (lf 4362584096) (lf 1974385) (lf 9150503880653881835548)) (node (lf 117108525670533) (lf 14698504387) (lf 17248952545) (lf 9150611980239078457396)) (node (lf 10805829787) (lf 14295916739) (lf 1116978478823964700) (lf 1080976068271980620)) (node (lf 11216124826914795126800) (lf 14832803997) (lf 1080976070084001868) (lf 2007088))) (node (node (lf 1302673) (lf 14161600707) (lf 811091) (lf 8855446047466539712540)) (node (lf 14496825492) (lf 990906280989769868) (lf 3244301) (lf 8855419042361449857082)) (node (lf 10625756950164884652048) (lf 9003002017000365523092) (lf 981883684142137396) (lf 8855464092651374805076)) (node (lf 12685058197) (lf 122610177917086) (lf 119852807929867) (lf 6272586616372495335436))))) (node (node (node (node (node (lf 1138821) (lf 8781343810401557757964) (lf 1138821) (lf 1138821)) (lf 2023615) (lf 53332622901280) (lf 6845808651)) (node (lf 113260302041226) (lf 55530505150531) (lf 2007267) (lf 1116978477548748828)) (node (lf 85231410240267290920763402) (lf 7449747535) (lf 3326223) (lf 1026922976467779642)) (node (lf 15100813471) (lf 52232641372183) (lf 1080962875944468532) (lf 1008926169741606998))) (node (node (node (lf 1613957) (lf 7453376395475658784780) (lf 1613957) (lf 1613957)) (lf 846779546229620890) (lf 1876195) (lf 1026943869671735392)) (node (lf 10134659219) (lf 117111747289221) (lf 8121147495) (lf 981879283612598316)) (node (lf 1286173) (lf 1712209) (lf 3162443) (lf 1116998268757917760)) (node (lf 1876149) (lf 16711950553) (lf 1080966174479351866) (lf 1008926170144309338))) (node (node (node (lf 1663115) (lf 7305766425083811184672) (lf 1663115) (lf 1663115)) (lf 4362592303) (lf 16040878251) (lf 1117024657037197323)) (node (lf 12147925139) (lf 14497218756) (lf 2007261) (lf 9150539922645040398388)) (node (lf 6936696433977169445004) (lf 132505178579089) (lf 981870486713761803) (lf 954875278034370636)) (node (lf 3020242956) (lf 999920078253801626) (lf 1116998270033264704) (lf 9150666049822886068324))) (node (node (lf 6346382602072256233604) (lf 1153027620231151776) (lf 62129789796400) (lf 1008892084881113116)) (node (lf 10256777031044682629126) (lf 44535388872717) (lf 3260675) (lf 9150449853951027707962)) (node (lf 12819095707) (lf 1744981) (lf 1008900880973791243) (lf 1026937269984608340)) (node (lf 3557187603) (lf 6510338139) (lf 981901273039798283) (lf 16443375696)))) (node (node (node (node (lf 1597587) (lf 93467883945996) (lf 1597587) (lf 1597587)) (lf 34638576050203) (lf 141302345490641) (lf 136348770959446)) (node (lf 3288473609) (lf 55531042021381) (lf 2023635) (lf 8043645201829859950636)) (node (lf 120407194837147) (lf 6375989319) (lf 3178785) (lf 1116994970223165498)) (node (lf 106113677893777) (lf 4353854988144777674774) (lf 918836583665713163) (lf 1117012562409111638))) (node (node (node (lf 1188959098322862084) (lf 8781559983183671934988) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 12685107373) (lf 6980149346) (lf 1117015860944044039)) (node (lf 10403111059) (lf 56630687948871) (lf 7986798679) (lf 1026915279886385196)) (node (lf 17594132414476) (lf 53331750395921) (lf 3285391) (lf 9150566950839874437184)) (node (lf 15369347205) (lf 1794139) (lf 954868679756480523) (lf 8855464095949909688410))) (node (node (node (lf 42334217805837) (lf 13556596784) (lf 42334217805837) (lf 42334217805837)) (lf 106115691405471) (lf 15973761194) (lf 9150395794262824747036)) (node (lf 10537312389) (lf 12175202411205714526218) (lf 7449862207) (lf 1080962874132316212)) (node (lf 8117414155484147122316) (lf 132506252353681) (lf 1026906483658555403) (lf 1117004865827684428)) (node (lf 4228259887) (lf 14832853205) (lf 981896878281670732) (lf 16442818572))) (node (node (lf 7527046286980775231620) (lf 5033730115) (lf 17181843694) (lf 1116978477548617756)) (node (lf 10805764245) (lf 43985633050636) (lf 3178761) (lf 954865381355978810)) (node (lf 14966841503) (lf 48384216547348) (lf 1116987273641295883) (lf 8265123246295321624660)) (node (lf 1532083) (lf 6376054863) (lf 1026937272601968724) (lf 16443621486)))) (node (node (node (node (lf 4630585349) (lf 111060070252556) (lf 4630585349) (lf 4630585349)) (lf 32438948806682) (lf 8302034753247350751392) (lf 1026940571136852058)) (node (lf 10805715085) (lf 117111747289283) (lf 1728691) (lf 8265096202707324796972)) (node (lf 120407194820755) (lf 14966989007) (lf 3178801) (lf 954868679890862144)) (node (lf 15100813457) (lf 66526426882133) (lf 102263910219834) (lf 1117015860944044118))) (node (node (node (lf 1138699) (lf 111061009776666) (lf 1138699) (lf 1138699)) (lf 12953559197) (lf 134155788370116) (lf 1080989264223535204)) (node (lf 14161240211) (lf 13826056386) (lf 8121139288) (lf 9150422829054728552500)) (node (lf 88521223397517) (lf 15101206735) (lf 774704900767711243) (lf 1026926275002662976)) (node (lf 32438613270563) (lf 50033282596890) (lf 1026926274868150283) (lf 9150666044325327929434))) (node (node (node (lf 112709673787525) (lf 12751536190) (lf 112709673787525) (lf 112709673787525)) (lf 1581121) (lf 7584211047) (lf 864776896133988380)) (node (lf 14295408773) (lf 13758980291) (lf 17249018097) (lf 9150593965840568942644)) (node (lf 2080595991) (lf 6107603027) (lf 1080949679992307723) (lf 1026932872072429644)) (node (lf 35737416622125) (lf 15101305037) (lf 112157031759883) (lf 16442933274))) (node (node (lf 385035) (lf 14161584323) (lf 974947) (lf 9150566931048665137180)) (node (lf 10738647188) (lf 114912724033677) (lf 3326217) (lf 1026922976333447226)) (node (lf 35736342732817) (lf 9003002018649834406084) (lf 954862086377865268) (lf 8855446078252865290324)) (node (lf 434226) (lf 123160269373598) (lf 1080980468130512980) (lf 7010438364923710062604)))) (node (node (node (node (lf 1155205) (lf 130851279847436) (lf 1155205) (lf 1155205)) (lf 102816351084699) (lf 9445746396616225063072) (lf 1117012562409111559)) (node (lf 1543675923) (lf 15369674949) (lf 2007253) (lf 1080958476085805100)) (node (lf 8043492070650799079562) (lf 16040714443) (lf 3350935) (lf 1008911876090413120)) (node (lf 1482925) (lf 15101272277) (lf 1026922978950807610) (lf 131948912361558))) (node (node (node (lf 614411) (lf 93469226123296) (lf 614411) (lf 614411)) (lf 1564735) (lf 66527500755045) (lf 131950724382822)) (node (lf 46732801122323) (lf 118761216065732) (lf 140754200461528) (lf 954862082821095476)) (node (lf 88521223348365) (lf 16174948557) (lf 954848888546885643) (lf 1116998268758048832)) (node (lf 102266125508746) (lf 122610245001371) (lf 1080969471201902603) (lf 1080987063388258400))) (node (node (node (lf 95118293049477) (lf 114362765934666) (lf 95118293049477) (lf 95118293049477)) (lf 35738289045536) (lf 62129856913457) (lf 8265096193911231774748)) (node (lf 117110136348821) (lf 8043708269824413548682) (lf 17248952513) (lf 1080962874132447284)) (node (lf 10805829783) (lf 14295916691) (lf 837764092583575563) (lf 1117004865827815500)) (node (lf 11216124835161333678096) (lf 14832738461) (lf 1117004865827602443) (lf 16443228222))) (node (node (lf 1695889) (lf 15235342531) (lf 811059) (lf 9150593952646429409308)) (node (lf 1269787) (lf 990904631520952460) (lf 3162383) (lf 9150566947541339553850)) (node (lf 10805829789) (lf 9003002018649834291348) (lf 1008905281906409524) (lf 9150611997831264501844)) (node (lf 1098981675319574676) (lf 1843297) (lf 119856096297046) (lf 84671790792716))))) (node (node (node (node (node (lf 1204357) (lf 6272613637970259607564) (lf 1204357) (lf 1204357)) (lf 2023575) (lf 53332622835744) (lf 131950724382806)) (node (lf 1140957193) (lf 55531042021443) (lf 2007251) (lf 9150666010240467468316)) (node (lf 85232590957989897410068490) (lf 5302214727) (lf 3162391) (lf 8855464078357723643962)) (node (lf 10805813393) (lf 4353854988144777773126) (lf 1116991671687872523) (lf 1026940568519524438))) (node (node (node (lf 73735) (lf 7969903243938975268876) (lf 73735) (lf 73735)) (lf 855786745484361882) (lf 15369789635) (lf 123152148201483)) (node (lf 10403094675) (lf 8412670172895966150788) (lf 8121147479) (lf 9150566939844758159404)) (node (lf 18143888236565) (lf 53331750412365) (lf 3342667) (lf 8265123235300205346880)) (node (lf 1876101) (lf 1843417) (lf 1116994970222805003) (lf 8855446081551400173658))) (node (node (node (lf 1155085) (lf 111062083518506) (lf 1155085) (lf 1155085)) (lf 4362592287) (lf 16040681643) (lf 1117024658312331376)) (node (lf 14295408787) (lf 1663051) (lf 2007229) (lf 1008905279020646452)) (node (lf 8117288054694580748428) (lf 16175079633) (lf 981870490002604060) (lf 8855392030659290234956)) (node (lf 3221594124) (lf 990912328639266970) (lf 954875276826345483) (lf 1117024657037197414))) (node (node (lf 7526974222789667537028) (lf 140750441922720) (lf 62129789599792) (lf 1026906483659030556)) (node (lf 1237139) (lf 43985633099844) (lf 3318163) (lf 7822338323837052616762)) (node (lf 14966579355) (lf 46734814781461) (lf 1008900883859898412) (lf 116555078352980)) (node (lf 1482931) (lf 6510338135) (lf 981901276328181844) (lf 16443441240)))) (node (node (node (node (lf 106662426919044) (lf 7453250294686092181516) (lf 106662426919044) (lf 106662426919044)) (lf 34088820293674) (lf 123710025113761) (lf 1008926169741606923)) (node (lf 3288604689) (lf 13758931139) (lf 2023603) (lf 9150449846254446313516)) (node (lf 102814874558611) (lf 7449731143) (lf 3211553) (lf 9150666026733141884986)) (node (lf 123705863938193) (lf 4353854987594686316566) (lf 954865381221548043) (lf 1026943867054456918))) (node (node (node (lf 1188959098322862084) (lf 7010483408616565243930) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 12685107357) (lf 6778798148) (lf 1117015860944044043)) (node (lf 12013723795) (lf 12027664488512300269574) (lf 2040055) (lf 9150611975841031946284)) (node (lf 15944663597068) (lf 12396716465226540220432) (lf 3252619) (lf 8412724209487914467392)) (node (lf 15369412741) (lf 51683154083914) (lf 105558888153099) (lf 9150612001129799385178))) (node (node (node (lf 80999653353768227677749252) (lf 852016) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 12953575583) (lf 15973564586) (lf 8043618171436002656284)) (node (lf 12147990677) (lf 12175256455500754599946) (lf 7919747166) (lf 1116991671688151092)) (node (lf 8117414157133615890572) (lf 8855446076609906966672) (lf 1026906486276390940) (lf 9150566957436944203852)) (node (lf 7449485359) (lf 14832853197) (lf 1008918473160097803) (lf 16442884116))) (node (node (lf 139275) (lf 5033746499) (lf 16175186128) (lf 8265123215508996046876)) (node (lf 14563860629) (lf 114912724082885) (lf 3211529) (lf 8265096210403906191418)) (node (lf 1318945) (lf 46734747664404) (lf 1116987274916986924) (lf 9150566961834990714964)) (node (lf 1466515) (lf 6376054815) (lf 116555078336523) (lf 13288128520)))) (node (node (node (node (lf 1409392645) (lf 114358605185036) (lf 1409392645) (lf 1409392645)) (lf 105016045559979) (lf 9445746397716005191840) (lf 119853613269003)) (node (lf 14026940557) (lf 125908377182403) (lf 1108019663920054450) (lf 8855392013067104190508)) (node (lf 120409073901723) (lf 16040730831) (lf 3244337) (lf 8265096213702441074752)) (node (lf 15101075617) (lf 66526963769431) (lf 981886979388424203) (lf 125351171489878))) (node (node (node (lf 106507) (lf 114359544709146) (lf 106507) (lf 106507)) (lf 12685058221) (lf 61029942616135) (lf 1117018059967332359)) (node (lf 7748434236364146507923) (lf 14027382981) (lf 140754200477940) (lf 864790090273521716)) (node (lf 86322065875085) (lf 16174948559) (lf 837755296490422283) (lf 8855464081656258527296)) (node (lf 10994466657705893576714) (lf 423388398255423514) (lf 1026926277485690944) (lf 1026943867188707424))) (node (node (node (lf 95118293082253) (lf 111063828348996) (lf 95118293082253) (lf 95118293082253)) (lf 35738356162593) (lf 16175194319) (lf 8265006121918684200988)) (node (lf 14295670933) (lf 14698520779) (lf 17249018081) (lf 1026919677932896308)) (node (lf 4228112411) (lf 6107619411) (lf 1116978477548142599) (lf 8855464088253328293964)) (node (lf 35737416605713) (lf 15101304989) (lf 112159515000908) (lf 1103492969715548186))) (node (node (lf 81605370723245044590002182) (lf 15235326147) (lf 974931) (lf 8412724189696705167388)) (node (lf 14496743572) (lf 990906280989769924) (lf 3178765) (lf 102261427191866)) (node (lf 53328528777233) (lf 9003002018649834406036) (lf 98961818288139) (lf 9150593983432754987092)) (node (lf 3557179412) (lf 1008928926708908190) (lf 1117009263874179083) (lf 7453160222693544607756)))) (node (node (node (node (lf 13221601413) (lf 7305766414088694906892) (lf 13221601413) (lf 13221601413)) (lf 855787295844221098) (lf 1859683) (lf 1117012562409111563)) (node (lf 1812111379) (lf 14295801989) (lf 2007221) (lf 1116987273641639980)) (node (lf 8043618172539944263818) (lf 14966972615) (lf 3162439) (lf 1026926274868330560)) (node (lf 1417349) (lf 16711885013) (lf 102261426962443) (lf 136347495743574))) (node (node (node (lf 1155211) (lf 7010528447911373914144) (lf 1155211) (lf 1155211)) (lf 35738356244527) (lf 66528037642343) (lf 136347495743495)) (node (lf 29139004465157) (lf 13960265924) (lf 2105589) (lf 8265096207105371308084)) (node (lf 103914654638229) (lf 14027432081) (lf 954848892238331932) (lf 9150666030031676768320)) (node (lf 1417261) (lf 120410684874907) (lf 1080969473014235200) (lf 1117015860944093280))) (node (node (node (lf 112710479093893) (lf 122060286967896) (lf 112710479093893) (lf 112710479093893)) (lf 4362469408) (lf 62129856716849) (lf 8855392004271011168284)) (node (lf 7822230220957683957892) (lf 44535388921925) (lf 17248821441) (lf 1116991671688282164)) (node (lf 12819112095) (lf 14698569923) (lf 864785690750451723) (lf 9150666036628746534988)) (node (lf 1466419) (lf 8265136760400524181660) (lf 1117004867103031372) (lf 16443277380))) (node (node (lf 1302667) (lf 14161633475) (lf 679987) (lf 1026906483793362972)) (node (lf 50029859676187) (lf 990906280989720716) (lf 3211535) (lf 8412724206189379584058)) (node (lf 106113677910173) (lf 52232775721031) (lf 1026919680415924276) (lf 1080980466318491732)) (node (lf 1564851) (lf 53332690018337) (lf 123151745466379) (lf 7010456379322219577356))))) (node (node (node (node (node (lf 1204363) (lf 87970325725196) (lf 1204363) (lf 1204363)) (lf 135252682358934) (lf 53332220182560) (lf 136347495612423)) (node (lf 2214731789) (lf 55531042086981) (lf 2007219) (lf 9150395803058917769260)) (node (lf 87421711769747) (lf 6375989323) (lf 3277079) (lf 9150611983537613340730)) (node (lf 12953329821) (lf 4353854988144777773078) (lf 1116991672963498036) (lf 119853613269078))) (node (node (node (lf 188423) (lf 8191264172823892541452) (lf 188423) (lf 188423)) (lf 12953559227) (lf 1859779) (lf 1080987063388209163)) (node (lf 12013707411) (lf 1630279) (lf 974951) (lf 8412724198492798189612)) (node (lf 18143888187405) (lf 62127843434573) (lf 3178833) (lf 981890278728876096)) (node (lf 12148121733) (lf 16711950553) (lf 1116994971498381370) (lf 9150593986731289870426))) (node (node (node (lf 42333143965709) (lf 114360618450986) (lf 42333143965709) (lf 42333143965709)) (lf 11732417495893935505438) (lf 15235375275) (lf 9150359765465805717532)) (node (lf 99516339626131) (lf 50033081294923) (lf 1810621) (lf 1026919677798563892)) (node (lf 8117414157133615939732) (lf 15101206673) (lf 1008892084880637963) (lf 9150539935839179931724)) (node (lf 11611234445) (lf 999919527894007962) (lf 112159514869836) (lf 2007048))) (node (node (lf 7527046280383705464964) (lf 140750441906336) (lf 141303419363537) (lf 85768752775196)) (node (lf 1302679) (lf 43985633099788) (lf 3326211) (lf 8265060181606887161914)) (node (lf 12819095703) (lf 48933972254741) (lf 94564845453323) (lf 1080980466318360660)) (node (lf 12550840499) (lf 6376087639) (lf 1008922874092453972) (lf 16443490398)))) (node (node (node (node (lf 1089541) (lf 104463000387596) (lf 1089541) (lf 1089541)) (lf 34088820293658) (lf 141302345490593) (lf 1008926172627337306)) (node (lf 5436088337) (lf 14295802051) (lf 1859795) (lf 9150503889449974857772)) (node (lf 120407060603027) (lf 14027448523) (lf 3195179) (lf 918839882871832640)) (node (lf 123708011454621) (lf 1777753) (lf 954865384912748602) (lf 123152148201558))) (node (node (node (lf 145136138895364) (lf 7674611231267590848538) (lf 145136138895364) (lf 145136138895364)) (lf 12953559221) (lf 6980149316) (lf 1117015862219309152)) (node (lf 14161207443) (lf 12027736546106338197510) (lf 2039929) (lf 1116987273641771052)) (node (lf 17594132365324) (lf 12396716473473078771728) (lf 3187075) (lf 1008911876493148224)) (node (lf 125356406571140) (lf 51683154083866) (lf 981890277923356683) (lf 1080983764853375066))) (node (node (node (lf 81000833945388945089052676) (lf 111063425695806) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 12819325087) (lf 15168258218) (lf 8264979100320919928860)) (node (lf 14295474325) (lf 13893214411) (lf 7919747134) (lf 9150566944242804670516)) (node (lf 4228128799) (lf 1728595) (lf 85768752300043) (lf 8412724216084984234060)) (node (lf 4228243499) (lf 14832853149) (lf 1008918476045942860) (lf 16442900502))) (node (node (lf 90119) (lf 13356277955) (lf 140753663541456) (lf 981870487519576092)) (node (lf 14563942551) (lf 114912724082829) (lf 3227913) (lf 9150539925943575281722)) (node (lf 35736342749213) (lf 48384216432660) (lf 837768490630152203) (lf 8412724220483030745172)) (node (lf 12550824083) (lf 123710025195727) (lf 116557561512020) (lf 851976)))) (node (node (node (node (lf 4630683653) (lf 122055186694156) (lf 4630683653) (lf 4630683653)) (lf 105015911276715) (lf 9445746397716005126304) (lf 119856096395354)) (node (lf 14027071633) (lf 14295867589) (lf 2040053) (lf 9150539918246993887276)) (node (lf 120409073868947) (lf 13893198023) (lf 3309873) (lf 9150539929242110165056)) (node (lf 8265006124671624773776) (lf 66526963769429) (lf 981886982677020730) (lf 1080989262411497558))) (node (node (node (lf 221195) (lf 122056126218266) (lf 221195) (lf 221195)) (lf 12685058205) (lf 531485236149411938) (lf 1117018061242564708)) (node (lf 1220629) (lf 14564335815) (lf 1153058410315284696) (lf 9150449850652492824628)) (node (lf 103914386186381) (lf 132506252353743) (lf 864776894657298443) (lf 9150611986836148224064)) (node (lf 10994520702000933650442) (lf 121510733373595) (lf 105559961894923) (lf 8855464099248444571744))) (node (node (node (lf 112710479126669) (lf 114362363281476) (lf 112710479126669) (lf 112710479126669)) (lf 4362584112) (lf 16108085454) (lf 9150449837458353291292)) (node (lf 99516339626117) (lf 14698537163) (lf 17249018049) (lf 8855464075059188760628)) (node (lf 6375858207) (lf 14698586323) (lf 1116978477548142603) (lf 9150611993433217990732)) (node (lf 62126769446957) (lf 14832804045) (lf 1080976068271767563) (lf 16442982432))) (node (node (lf 1187979) (lf 13624729795) (lf 974899) (lf 1008892085283848220)) (node (lf 14496825494) (lf 936861435992506508) (lf 3195149) (lf 1116994970223034426)) (node (lf 53330676293661) (lf 9002984002601856041108) (lf 98965375336500) (lf 1026937270118940756)) (node (lf 434196) (lf 123160269275294) (lf 1117009265149542484) (lf 5903651734897633214476)))) (node (node (node (node (lf 1220741) (lf 7453340366678639755276) (lf 1220741) (lf 1220741)) (lf 855787295844221082) (lf 6913040483) (lf 1117012563684425818)) (node (lf 3422724115) (lf 15369543813) (lf 2023543) (lf 8265123224305089069100)) (node (lf 8043618171440365453450) (lf 16040714439) (lf 3227975) (lf 105559962075200)) (node (lf 1876141) (lf 1777877) (lf 102263910350906) (lf 1117024657037197398))) (node (node (node (lf 1269899) (lf 108862389141536) (lf 1269899) (lf 1269899)) (lf 35738356244511) (lf 66528037642341) (lf 136347495743499)) (node (lf 46732801187861) (lf 14497136836) (lf 2105565) (lf 954862083894837300)) (node (lf 121506840682645) (lf 132506252353741) (lf 85767678558219) (lf 954875276960628812)) (node (lf 3221594154) (lf 999920078253867210) (lf 1116998268757737479) (lf 9150666047623862812768))) (node (node (node (lf 112711552835717) (lf 14496366680) (lf 112711552835717) (lf 112711552835717)) (lf 106115624304800) (lf 62129454063665) (lf 9150539909450900865052)) (node (lf 1237015) (lf 44535388921869) (lf 1157561459784024256) (lf 9150666023434607001652)) (node (lf 14966595743) (lf 14698569875) (lf 94563771711499) (lf 981901273039814740)) (node (lf 3959857203) (lf 1826911) (lf 116554004594699) (lf 16443293766))) (node (node (lf 1695883) (lf 15235375299) (lf 64877763379250) (lf 8855464061865049227292)) (node (lf 32437539397651) (lf 5436465227) (lf 3244303) (lf 1008908577958264890)) (node (lf 123705863954589) (lf 52232775720983) (lf 98962892029963) (lf 1117009263874326612)) (node (lf 1466519) (lf 53332689952801) (lf 123154631229526) (lf 7453178237092054122508))))))
set_option maxRecDepth 524288 in
private def p16368 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x237424b84c909ae16dc01b80390b3a044406d863f079e237424b84c909aa18942b38037006a00e40a081b90ff1240e1ab837291c323741e7893e91bb00dc01c8237045a23722b3c3cf01b618fc24b8567120618e22b3c3cf01b618fc24b80370072132426b85670b6e052c088859d925616721d1c3a31261159e06d863f09aa1894492856700c22382492c0db0c7e135c49485b682830f3c09a8141124924fe06d863f127b125c481492581b618fc24b8903124a0b541e283c3091e24ee2988448927302541a6475981b618fc46a87590b6d24de4868614926b11ec216490389a61322472c09500cd180e05f88e481b7036c30185ed12160f44481862481b7036c30185ed12160e3c47d837492670f8c201493187960d5c1ba46038942180c259492f83ce088a1dac3e7076924b61ab8378925709041084929806a00e4477492789b611aa492c5d311b218e247bc4a111ed248626c84c8922313641a2841a8c070e4c3014213845e07ea06dc2130c2a02dc01b803b006a23441d9812d0bda11f406d854e842724844888625016e084a491c1b910f9084e1e48037006a04b42a782130b3a246c088888b07be0f02490c0b7069e0d5c2f68603123f0e4c1b5491d8846112248dc23b123308b408881eb043d084e01b8039042608440ef823b048215fc2db823709ba063c13149178476087a48ac3cd05aa0efa489c3cf02220f02488c9031215243e2608468921b0f8c1d848fb806e00ec1a7835711f5242e25084b29213136c133490789b6132223ac36b08ea12ca06dc0db03ea15fa482c4250019240e1ca860292030c8c20348ff86ae0efa47ec22b099123ee1d98614831b1294259417f831a05fc04148f98736104247bc38f096523d617385d291e7033c1ba48f18ace23be0eb81c091db02fc09648eb85020ba2474c3930965237e01b803b07920f4446f48e78372112a472c22f0afd238e0dc821c91c323642e948df8bda234430a48dd8b3a15fc46dc1df0425236601d803511af0ca417348d5806e00d4469c177025523461a983b2919f00f40498082919b0f341e248bb812e22ea463c26d118d14660af80970a31232e009808b005523261ea814c918f0abc462c5150055230e0b080ab023110661d28413883212fc20948c18232047405983be917f0c4c1fb427b87b2132213cc27b04f21252280c039039e082c28048bd884610ca45cc251045a22e245dc40d032d22e60f582228497092c041487f82d621e2437c2690559143622a808289ef059c454417982f2013c27b850c8a630c8422b452f863a0aca296c423089d14a61eb83748a1713ec285426f84de0aca018c08b00610c4618882b28a4b0d14238432d867611c213ac4fb065902b605681fb035d09ce13a8273092912ee26984ba8207073c08141db8396076a016c035005900be012802e820b00dc08242af80520aba165c03b05950ab601482ac81c7009c07140e1804e0382027c035009d0b9619482e4859b00ec16645238a5a14a227dc52f09f5139e297852289c314c4270400189ce0002271c4e30001138627080008a1308a443f42db80860b6a035c03d00d5019e01e8066837701040dd437589360dd2032c03d00c9018e01e806280d300f4034437b89360dea1bbc49b06ed0dce24d837286f3126c1bc41fb893a07ea25ac497096906de01f886e823700fc08d4119807e046208fc03f023d0516213800c828705142638142820700e40aa820b020614240db451182be0fda284c5110a11099625f84c704c1097e13284c104bd146e28d8524916f0cec17a48b580160a92295c1df08fd14860ad80828a1f039405a45018a1e06da03ac50100e9146618980828a2b1474275402b804a00aa196c5270659140e281807489f713ec03a44ef89de1452018c0250061076e12a81da89fb14ac28c44f9800201d427e84e0809b146c290402d804a0214026802d09de13e2459c35507c20eba458c24104ad14462958510915f077c0fa48ad89520f94268489b84ce024c44d48ab83be083a454c3150105229e0ef81f2836b06d4287c07509fa143a277c52d09dd13de29884f6913f227c0ec48a5831e099a274c52100ea13a428144ff89fe01d228fc52d0a3d228e021830f0105145e03a85010a0e0382272c4e50a2d226e01e813b113514162978504913b00ac03a889d09d5228629585088a3b14bc28e44fd8a6213f2285c50b02f1047601f811c824300fc0558120913f01d4289889d8a5e13ea44dc01900c5226625384ce912f00fc0904895863a0fe2449c4a10961224624d829707ae0dca447c05705f922360808128911712842684885893a2212444c3950965221e1a8836a910b07940fd44b9892e12e2441c355075d22060bb825890ff126c0f380d503f51d6626b84b7892e12da3aac233099110ce24c8432881709dc20547538ea61d5421c843f0eb51d563ae843b0eb11d4e3ab8755087a1d4a43ec22b0445141e295850690f701fc00648798642020a43bc3d305f121d61f184048977125c25d440b80860c5c16d44098816102426443f3808609c443a43f187e602041f8487585da0c3c16d41ad835a0032439c239099121c61ed84c886670ccc1a3808290df02cc08d47678ece1dcc1c987908ecf0e541cb876690db0d641ad800c90d712cc434c47703e5219e1f0886586aa0eb2431c1d7037d) (q (ReplayFast.packedGroup 6 0x100a53fc3e707c61e4a53ec47d12ed29ee05b8a7494f3124410e4a77816e04b253ac99d096529ce02588d294e30e7c1ba491781f6245a537c49703d629b6256849494d707ac1124a6986a60d443c5488f87b6223a49ac93503e5299e1f3878c94cb077410e4a63850e0db2530c09300c5297e14389a294bb0f942664a5b88a211b2093c25d038a049c0fb4a59941e1dba52bc4db06591aee1ca86ba94ab05dc12e466387260e5c3314a43845a04445214a5389a62932528c33f082d293e07d823b0449293625684b494970e4c362406b803601aa524c451130f0c8c236427d84fa261a523c4d308d129161a2846894870f0424284c89483089c0f58249043d28fe02581c2947b012c1744a3b8036019251cc4a3096528de05f89a2946b0724238819d012a0192519c3e5111528c61af81170781268e4d1836c945f0d441b64a2d850e0dba506ca0d0f7128ae05f847494530e444f54a2786a2258a512c3930cc5200e127821c90031ff440184cb1001288e01b803511d9273626d89cc94430f9c1d64a0182ee280250fc4a907ce134225cc4ad09712876062850e94370f9c4cc478587ca1e1250cc16304a1285e05b88ae841b09041064a1587260e5c3c64a13867a020a508c49709aa1322507c3950ec528361c88798941711f40f949ff82f6020a13fc27f13fd282621e8892940f128425983930d9528161038a0382c202ac08d4a0187c2100a4ffc271086527f611d84ce93f702fc4fcc177025d10a620f8439085127de12782068ebf0f8c1f2875e93eb0d4c4bb49f3817e04ba4f8c09104e9277e1a889de93df0d4c4a649ed86a2247a444c4a5111127ae1f2840293d3090438349e7848222b24f2c39106d1278e19f847093c30e4c0c649df817e247a4eec02305f9276e19d829905792766229889893af056404149d5817e07da4e9c17713a3090412c49cf82ee04a24e6c23104c1272e0bb873c939305640cb49a388fa07d2280c39707221b320aac1550a0102b605180ac810f10ec4d14015810e005249bc313126d25ee1e6897a876b0d541da49c789b214920edc08d03b50b3618482cc92b30f444ac49bf879e26fa1ddc1650775084e11b8212938b136c4a14141845e05024e1c4390a9d24fe04a893e9177057c45d40b382ca02ca3acc0cd0eb1270600d81ae937f04441e149bd806e00e446d49bb807600d44dcc28705d126de05b81f6936b12a426649b383ce08a410f4703887e10f438149b1850e18e24d7c3d106e90ee63bf82870eb500b6008802c816702cc1dc49ad86ae0f02237c4db08dd26ae05983bd112d0eee18c83ba9353109c1698448934f0f5411c8920934b007403149a3894612c227ac3db0299139e1eb837882f304cc0324015802a05e2165c4f509ce0b2a4d0c1d704b9267e1e682f882f3049c0bc499d88ee07d24cdc4db13012276008889c93331284266499785aa11221ddc3bb07e926461a9836889c313840154965845a2642277c4ad12c9076627781d8932b129c4c9c4530999180e11c860293230f3c0888146931f0f3c264498d8456087a4c5c665072a19d24c4c27105b50ee61dc889690e308b4438498784fe12521b8c021054a0dc41604615844e18524c2c101075d260e025812e9303089c2644311857e0c44161497f885611cc258497d82ba237a1b2c47906ca10b24bdc2d505f525e620f842892ef0f8c1d64975847201840e4497385220a7c00648b5800a22d24b8c39b126125be26d847092db010c01f83cf078525ae1f383e50c1d25a613684f892cf0ca4200496589ae12d225bc4d7096a010c0208489089d0e9e1d384b692ab0f4c4aa4263832a098a4b1c28706d1258602180410a59257e1ed82f892bb0e542fd495b88a2133a4acc39906e5255e11882c9807a01040e442c7858e0b2427c4955808600f419f82f892a3010c01f83cb12a1254e05b81f492a30d5c1e248c780220c14463494f800e000c24e849b01b925361f183ae929717941cb860e9293061c13149478482222a4a2c4570899250e118826692830074033493f91ca08e4032493787ee01e41a6492582ba020a47dc15f010523d61a983ae91d7237c041803f044523860eb825691bf010404144ed879e052a058c0b1112d138627084ec9123008c00647f9861a10d4157475983ca08dc0fd463f843206ea31cc04b05d5189611d81b10439185612481eb0439180e1ed8061029917b61d284148ba70b7420045b7832a099a2cec35107220daa2bfc41f08fd153e20f842a842703340fd414181aa07ea06dc0db0c7e050426a859d042618920a0c57f0c72167401a81410a9e00dc095816d0426189446f89108b3b036c1d4863e8aff05042a78037007600d4095816d0afe084c31288df08360c8c19c88f4842700dc01a81410a9e04b405b803b042624342f689310c2915fe01a81410a9e00dc096803b01b618fc24b87f90c4a235448688d90b6e18542e983a1079a17b430184c8842705042a78037006a235409685b7016e02fc3ac857f091a084a0a0c8e10c4a0f542ce81410c2a00dc01d803511a217b447d889106e623ac2e948f185020da2470c03b006e050449b48dd891e10ca2cec1410b3a18523fcc0db074e18fa2cec0db0c7e159c1d386248acf00dc01d890c8283036c31f83cf11ba125c26484d70b6e238431c8035007223c406d863f079e) (ReplayFast.packedGroup 6 0x210c416880903660aa407f808500221382105c03d008200fc3fb820b100912d60f284ad149a12e425a8207098203b444247f18fe229ae0018b728fe325a43f889570b851fc64b4864112d2010c020803f089a11443f885a716c629aa5b9c961035d25a61d484b8896b12b403e84b504a213044504305860a25a25b8c299163d22860f58b068fdb010401f81eb10f916f64b085bc820b228408245bd80fe010c02085bd0c82294c4a245bd96e21fb4001843516e610e42de864516ea255c0d7822f16c62b2a5bac5a70b861fc612088988b7b13bc529807d04a201fc22b85bd0b4609043f84b7380fe01f431b859b09de09442da82410fe2294c22b4b71808200fc49781eb10fa000c0d74b6f80860104227492f808200fc114892e969f0024001834512aa0b045a782bc96db0d3c23c8abb168d14b60068117153907be211800b037207bc473852d10fa0c6c08b82da96d7078c05c81f496cf2d9c3614b698db61b5421e86d696cf0a1c35c4b6588f607ca5b1c23b113114560dc8614805f14540174b61871e03e2178c2f10549149629287e896bf10341614b5d80120aca5adc499092e126c5acc77b0f022d5e21c877e8ec7126424d87630f1b10f421f87768ec7126424d86c78ef210ec3be46658d0610e43424525871e02dc24c84970936127429286cd0ed21e6405f866b0cca1e7c21c879c8ccb125c07c860b030a12f419a8469063e0b02292c0b7071e149407c84990ec60e5c24e878d087e28543638189017e19923c6c7910d96062405f86688a4b1d8c1cb84bd0a4a12643c6843b0f1d1d8e24c849b0ec610ec3b24b55869211c25a9c4bd08e12d4624d823904f526fe16a89be960305945804b4f87320a9250ec35703d6045c50e4b4d89360f2c2644b4b87c626625a4c01b11c902a605280a907812d1e1ec8378968b01044544b43893a12524c4c0850055038e05080e29183058c10c88c088630c644c442af84da0c1415743178862289213bc31704ee0aca5a0c2d51199076604581d900552b660c382331211289601181ae94132b9c00680c303f519e61e8834509b223e233bc34515b119561e7893c8c9f131c1ba46498302093412f4087810e195226bc2d9077d021e33b84a7141219e426d84d70cf6021c33a846b0346114432484cf0476229c327822704c1135e5a084d6941319dc50484ef0cf5196e512865a9683089c117864f114e192226bc54909ae19dc1308267047605744ec867908e222a42354b3f830e097a59ec02315e524e617789389677056408c4b39826a046a59bc30504da0ab259ac423089526b61e589ac9667124c10f448d891a122c1e084c7043d2cc60888b2f845a087a596c2c5089123ce1ec88f294e30f640678a7096570e7c4984b2988a22662471c22b11c52c9e47381b914f12c96117890891d70f3c47548b787ae22da56ec3cf15b92bd61148af492070f2c48143a7895a13541d342c780760b1a28bc0270a2d16de26e85b6964708d426448a9812e22a2590c39b135d2c7e01e804305f52c7601f804307892c6e260847096330dbc2b94aa5845a00fc020807d11722a9214ac425052a10ca58bc4910912081a1a5c4a106952c560b5825081df2a6c0774b1384a205740b1814896230f640678a9881df0f6443680ef00192c3e006810d15392c360678189073610540a180b306e91dae116876a9617033c4b84b09836203ec1084b07807e01041114b0589820532579c04315e52c0e1fa83bb160305ac10f4aff898211aa57ec241041d2bee45f83c295bb043c56e4af987ee0f0a57bc02308652bd60f381fa912f058c44b4af384e2003213fc4230896113c22a827f05b52bc653f878b07ca1e9a56bc07915ad0d2e254834a95df108c57440ef93fe0324116810d016a03bc0a34aed8e020f9437b4aeb8e2e09043774ae98376113a063c0c700192b9e0f4800c8ec31c2c120873a8ebf1d7c3b04ae584821342571c107018205ec0a149ff87b221b400680c906e91dae1ea89208ec31d841f3876a814f029c0548494830b06144ff4ae182ba094256fc24113b12b761af83c08db710ec21f86da91d704441e2434b894e1e7219bc337069623aa044c08900552b6e1d2891095b30e941614ad780f60fe2507ca15141d2b564a9837495a70f6456448b7852e22da568c29306f12b3e07d8acd88fa0eba565c4db04c11a461ca83970d212b260fb81f3016e11ec55d8378958f06840064ac583ce084a561c76f13c21e3255acab50f312b0602e84f4957f03ec0a34a278722289a55ec329080d2aee140842c8f130f8c1f287889573254c0a34a9587c62a524cec99d09a1282e50583ae956f0a5c54b4a138662284a55ac0fb11652a8655083c4956702041a64ab189421d9c2594aaf803a052a556c32908c92aae4b9843288c7075c2314aa9872e100a553c0fb13dd1d261c987488e7f0e5439f4067828e052c0498066954b00fc54e4aa3812e223a550c31907ed2a7e0ae8146953b087c1108041153707bc0064a99807e00f40a54a8387b22a0a4dac3e513692a5e1ec80cf073e0dea54ac3e50e312a4e1f389b494cb29940f94a91893221c2541c3a115052a3e0eb812694ab075c52a4a8d87ca1002545c1d708c92976253845314b928861aa8a20951312942584a878262046a542c3e309a12a0e067837a8f0b0f8c3c24a81871e))) (q (q (ReplayFast.packedGroup 6 0x2b2c48480971249175621185cf853210ca2e5c457089115962298564836b00e40da45bd8322099a2dcc88b12160ff412c45b58d3a294c34d44e996ca10aa0b2c02909d1047e0a2844e8233046408f8165077d01a604980688b4713744c0459f829200640a3459b803e006c0a54599918a2cda182c03b0609165e1e880d506ea164e1ac835b158d163e1188b4c8237029408d4583814a056408d40658126006403244e984d20c34274458195560694482457d81ce07ac4fb4193832610622bdc6b10d520ca4347457980860c6447d45778f121e922b9c453152515a62458493040d159621c84608ac312745914551853623741bb454d82d60fda2a4c1b9089d151616a844e8a8312fc17a82fb012a018a29ec15903762bd40528a8684f708b424d827a8a2f2bc426644ff814a2ce2276c4bf1609138600e8af2896b115c18d844e88eb0e541cb871285670c7c159440d88ba27c21ffc14f039613ea1fcc039039e13fa139c2731121085610a823903750fd61ff883a878f27a439b403d845600f2178c7170cae02fc35b42ab87b60bd2134c2690ff10aa61dc87c08137026c28b420b80460a920c6c01d0932126c13882f0827f058c05a40cd822a26ca01ec87d02c60872015c3f5047a020a003c9610056063421d80070ad2001c00181af007a16e4015818d08760aac31d8b2514ae02dc066816d0552260c2ea413d87aa062456d403d807a04fc01582ab031a160443581f308f610b41408677080d00f6155818d027e00f403e80770b020e7c12981f303ee11ec05b842d050219dc09e403d8556010c45b802b000e00f4001803f07b2033c0338143045a062410583c71112164a1e3c8a70b01082e2bd88a70b3104fe4978253027d001e003803d0082072411a8580800f00ac15580070592271c260822b08d611444538b4b0b3106360c6857d04160b2411588a70b35082e00181af031b24bc2cd82ab000e063431d8b25016e03340b6888d0a990636003892f0b6a166c1208a1f0c0104f60cb80f8800f04f4003892f027f25842cf413d800e0aac015822f09b6098411d84a1099e11442354007808600f40038003007e063405b813d0416037409f83cf02920f14116848f078e00ac1fc840d115e163c1c98592881b17ac2b943f9805616f42c18b19087e0a04219857c878f000c00380dd079e25b403f807d15b60fda105c951027f063405b81f70af104f60c6802b000e000c105813d01ba2544309413d8416063405b802b0086010401f8189027e033c09e83c7078a0d3c24982230b4610345b883f8881b22bc25a43f98056101c0b6855109c2222448f85e68417063405b802b0416062409f80cf047a0f1e4a584750bc9082e0c680b700fa01dc003800301ba253c4a885fb0af2082c4ab819709b20f4447e88af0b2d082e2a285cb02da260c2b0418d8a7a0fe4015816d12a2082c1e3840d031a101c276854113d615da2a0c9510a8228ac4f585e08a8327ac2a044ed8af6179c2e785490bde15920c6c3c712a205b4015896d07be101c201818d0bfd103603e807712ae065c11c84ec878f0f1c0158043007e0f241e1840d007e010c1e183df0b8f2ca423645518c52222430244ed807a00fc27644e18bfe2af42e34407880e0e4c1cb85fe880f17841ca85e6878f082c4b0895100860024001803f054a0f1c1e483a516be0f0a1e3c4e112a217cc0b6802b008600fc2a883c707be101c21f8aa90c51101e319862306520e5c203455192a217cc015860f02da15443198abd0c4515461a78962841725440158043007a00fc46683cd069e15444cf8b1f06720a642f9820b0c1f1d9c21f8a148aa30f344aa823c87f314f42a883f912aa01f403b8043007a0cec52b82f907b6065a2fdc043116d0fe630b853d02da0fe430786190c1e100c4b585fa8c33257401543f98aa201fc03e84d907360f441a283f90821185e2e5853d0af205b42f286170a8a18642f785608c33151405f88af0fda165a30bc53d0af20624015894b10d5184e30c843d0c2d17be02589f28aa325842a8453d8a7a00ac4b086130876185a29ec9610a7917ae1c985768a7b00f401f814312a200ac29e8951005617bc2c080bf0bd517be01581f712a215cc4f685768bd717ac21d85ee8557258415542258086010401f8221044a131c24983c48a7b1fc429e45f3805617cc21f85ea855700ac1558633087a18c2155c2ab0055167e01580430082113422884a10b3d160601589610afa10ec2c047f193c2150231dc22f110916e601585b5087616e22cfc4cf0056167c21d859b048216d22cfc59f048216e22ecc399122117461eb82a1163d16f653a802a8b4700ac2c1843d0b0115460158619087e184a270c02b0bb210fc2e844b781fe12445b744b58056166c21f85a2855710ec21f863a855300ac2a8843b0a9908fe0218041007e0f1c247844e847b01fc03e8043007e2be2105c8f1163d06ce1a2890e81ff089c583402b805601fc5ae402b8fe200ac25b84b4805700ac3f886410b86068c117863708721914565823b124e114444c402b8fe224bc03e825304a21fc412984b500562584320863708722d3c322402b8fe2066c2de8253096a15b4320892f0b4e009403e8077006618bc3ac8559032e182c0bb80ff047e08f41058085002200ac27584fb055620fa07fc025007a00cc020803f107a) (ReplayFast.packedGroup 6 0x1bd43b28241093622043338597819e2a5c2cb8a708b7b1cbc1ca871e8b2f03d414e835b03fd0c7e49889ad079602a44618b3b01ed093620283230b8d08061138249159507f62de8205000e07f40a0867d049a17841008597063e0e7c1604201800e17fc10080f301a606ba0fec5bd040a001c33e824d0716165c18f8a5716a60af40fe8203116a09ca33ec5bd040a15f632480070afa22a412f45bd924e08122cbc4db000e020c58d85bc8afb136c58d8260895f046405283c4871709341bdc3350692020a17ac4bf05e90dce3af89988547093c041429387ae0a8c1ba837305260312151c3d706b221b406282a306f50ce6063814c84b712fc23540df854e037c1c54015802a0712102c2050daa096c21f843b0e721e6c102800706721df42cb86db095e1c2433e87af0afa12241f38a1b10ca1c162288b2c895f10ec21f879b10861c143d7433984b610ec21f879b06a20e4c10284af074a0da44b182810ea60ce4161470587ce251a102c25b087610fc3cd88890f7507fe00381ff001a0a3c10282be8e0707ac1248a05148119fe0c480f684b7096c3db8797000e19fc36b85970e6519fe3db870304b6242433f86d50e6a1eac3cb83e7128e1c1400389df0ef215f4245894b16411c0e12d87970e061cce4f087788e071edc33ec3a5000e254212dc43d0f2a242433e87b704b61b56003826f832a0e9407b80e706660b0c16084190a5e0ac4137425b887a1ccc3db8007074a096c3d483e7128e1c0c4a986d513be1ddc2be848b135e252e4a589588afb0e94003857d06660b0c14e828f10da03144d749538b2e27843bb425b8f6e0e9421e800704b60e4c3bb895192e21aae4a5890284b71edc1d2843d000e254436a819b0b2e1aac3bb81d706a20dac05b8af501f21c0c0b6825a92a310f44ef877714f625c24a7c35507ce26124a5c28f0189064e56b819292131edc48487970f6e06241d280f9016e033c4f68778921310f43ca843d03120e9407c80b7019e27b43bb44ab821e20f21a3c48f073e12ac1a380f501ca05123dbc7b7129624243dbc7b7087a1ed2458c1d71161252e21e894991121e52484c8890f2d216e1158b2690af0b642a44855844e16da40ac3230c7110561cd84d907a21052408c3df133918ee16c84488c1f08e403083db029102d607280b48b2f0e6c2cb42e390da0dd216fc60f05c60b7c16e881085c7215417188128c1f205442d82e110ad106e1f0840482c7058c54f40b387b218ec30780cf0736062434c841b082a007417980b3121118ce4c882810c6521fe022814286870a1c21440539682045c48a82d50432047c226887f0686014c4cf493f837229e42a4493d8a6208645a0453185aa14c42264545922a26fc247854491830c841fb4545879a0b542a288c10785135e20884d7001924e60a28494925b030c5634925879a132248fcac7084e226206bc4111225031e06b80c684c7137413148a589ba08cc452432b865613e2488c3c91241243e1e5892c9213051c49f814291ff0a0445e48fb89b229122ecc29b11790dde1e885d88043008455741e983d6248a0dbc357036d05061cf80d50282124c1bb850903d22cf40cd849115d11a661ec837a8aa30e7c2a846918d221a641c9869291f300fc4eb48f1897a131413348dd8f5a0f8c3dc47ff806a00ec3ff48cd80fa24bc12848c5873222de1e8837a913b21b41bc40b5823a02d244cc49508230d7c1ae800c82bf106c0af841091230d1415d488d8a920c6c473487d8ece1efc3cf83910f0121e603d807907ed21be11581b9039120f61af80b4905b010443c40e386fe038a255c427018911fe16b847e881b0c0c206447f87920fbc1e1402f861621bc009802e886313644f143f385f2269417a420d847208340cf8680841b08e433586830956083432f8351046a192c115865103be15fa106c20d047220b411a864b045619440ef84c70732254c1bd420d847219ac43e8355046a192c115865103be083420e847f09561a0a106c4c1098e08c411c882d107a21f41d583f3046a192c115865103be195c22781b104190fce21883f311f121f611c882d0ce625c411c822b0ca208d450b864a90870d5c41fc39b142e26ba41ec82d0982278c11c822b0ca208c432b868515be1a0a41dc297058507b60f6850e905b08e411886570cf608ac32889e70cd520262538a84900b067400646e78482134423b8afc8dcb1b941cb86e68ff312440f68aaa8fef111c24a47f18f7e272c34247a5824a274230bc2411155046608c83c4818b0314069800c8bff025c2ff4347873e185a0c9c3470325163e26d858e8ec70f5c56845838ec62d6a187c01113110586187893880070024001413b879623fa032c13b00c904c6098858282430584090471386322c0a34dc22d161d18ee1ea8b0c815b0014056400380062a9213cc3cf148505e6224831f0105054e049817881c7054c07141818302097a102c20504f1174e1a989910ba60eb2319c401075a0c8c16282aa8bc3249c2f0896e8c630b0c13782c08c5308e449e462386ae29c230cc2331291185e069829d06ed184e14783728c1f0e6c4794605816e2afa300c241143d118622984608bff0c54492425b8482096a2fdc4d907a629422f9c0bf0251021601a8025010a22722f7ca0901a222122f5c04b0389179611683cf0222019a2f0c3150462)) (q (ReplayFast.packedGroup 6 0x12cc2be8ae9119a101c0768b16847f2214260832c819b093c066411f8946271c15e8467099211c41ee811f00fa22fc11f45f7916a0a9459e856c8afb05142be800c8bc3286458a83c08b7b16f45b7411f801a0b6408f45dd894601040a2863b00190cce327888485770ccc15d45d181a6224a08cc41102322b1a2e7c0e501e910de20f84368b8f114c23145bd891e2c72298c1a1082224540dd85308237088c401811a8b6f012c0e044178982105a25dc3a109750de658f83788b27165c2dc43798b260de22cbc1450b2e0104251436f82220f3c1ae82d907890d961b7836506d115f60dd857c80f701ec22b45978886165a2b6c42715d1156638387c30e6e2b7c3e045418d8e1e021b5c2d9141109362478b6f10d9046616c8118845f29a41b540f1845e16dc078414190fa1e043e18a2d0eb903b6076885e81e30684117849d028224bc0cd8ac506e62bd4005824d0492185452080f10a7a0b6406685410ab2064447c8261056212fc160893709ad1566124825e8a7b14f450180f681e303c412f424d89b609342644541851a15020a0c141045e12740cd81a30eb213bc2de8a5709b62b2c264847104760f7425a8323047e0f7c44585f70ada156431b89b10bb9101e20385f70c5e0e4430545bd845e221406181a10b7a0034020859716dd16f60cd84270b7306ec2554597884e128c43d84568afb0b4c227457795420f022a0c5411426226c17b41a78eba069c3e1852d850e1e020d3c78113221eca063c1a7018d139e2178636896b136c12641fd83fa2712259c04305a62822255c4b50895128e225844d008605120fec95703f912863cc83e70f5912363c4879107ce15da1a6c0970699104e4a088e515ae104a0afc3d109b20d1433c889102be225223ac17f0b3d10f630b87a5115d0ffe14082ea835b174406a81ac86570a0c19542a18e7e1d020d6c2a107fe06b427340b3898208b405940c981b20324482443b86f611c206bc96d01ad1096115893e881b00dc3ff43ff86b21d8a182c02906090e5e0e6840c872b02341ff4225844a14b21c9c86d16410dce4968af486e30e9407c434786e20d1c35e4371872e1aea1a3c397149506560ca80f8846308c42db40a381f2028c07b4299873e0dd41cf86130189099e0848082822b045413383c309262c02133c115078907ee50a8a58818f08dc0638ae703f5096e06a8b2a849b096c13284710bfe099a102c37b08d906b61ad81ac8307025451d403d845600f40e48487134e28ea057c0af040d05e600d801f0299037e0c2814c81a7093406f80d3034605e421e86bf02f210f406981a301be2784364417981a6068c10280df140e1b0206fc371068e10f40698007084622f43b28581053203943a180df0ee20e9407b8183066605e206fc0df07ca259a1b8c3470942034c45e8281087a001c2c087f906e20e3c06f839313aa1e3c072867f0ccd0dc647480e513220dbc3c380b7017e12ac333434781a622f41408423033e081400383470d2a160414c80e50e8a2ac41d280f7030606240bc88150cb90d1e0698205000e0d1c485838f0726160407280f7031227543344347840a1d9c435431f87aa13743aa41a5834a0032188c333057908164e38205049b034c003858100160a6c47b8310840b081406980070b02039406088f701e90816069819f01a6108c102890b071e18c40408178840b034c0038581000a126421184a1117a0a040d1837301ca08140058323066a0dec1b882b9014a029c07b816d11760574259824d068e2a742468aff08a20c7a1c5c3970e910d1e34889d10dca0d1c31c866286e7001c493896f071615f20bcc0070c620b0403d817886e30d2415c80f90a4203d218fc373072e0e4c18f83530f050d1e37583950dd90c7e1cb839306da196c05f86c4849b11d438d83930e2908162e784250676276c159846c83ff28ec0e441fd924e25bc2ff89cc81cf01ec040819681a708144e380d281bf0e541cb876481a716e4069849b073e165a069c1fd068e037c39686750b72126c1028007073e178412681eb063e0dc41f880d3087603d407280e703fe0dec14e82c288771d3c09880651246205c02586a681a70e7c24d80f701f2039406981fe86e30e7c3558930863f001c1ef8a6706e21e82126c6fd0482222c1ef8a67063e1e8206fc5b9000e037c067824d071e23cc34c8359053a27fa126c5b901be0d1c1cf862307e21e1442e40df894616e406f843b068e081451c838f131605dc2f0824d000e0f7c3c28371935a04ec4988903022a09dc16c837b06e1128e06f85b9068e07f425180cf12160e3c1ca89310de60fc43c2824110a22b8407c44a381be0d1c48583951316274c37940df8b7210ec251834703fa0e7c38e839501bd16e61a38ac3068e10ec5078a3888770d1c4a487b4868f08140fe85c70876001c485838f0b7a16e43c783930ee219f428486d11332114436a87a310ca0b141a384488dab0d5c1e58ac88cfb1e3c00383df07ce1e8c4d6813b022a09dc1bd82c08b730e3c0f58395072e1d942dc867d0476199c48c8b2f14e21e1c07d834f129919f60bb824d07be0f8c3c38903143a2cf409d45e1867620ea0bcc27702f1037e1f289eb080205b419180f701be0b022e3c1fd0876242c1c785bd0b8e1e3c1c987710936165c37f894707be0f9c18f87a28b8f0e3c21d8395072e) (ReplayFast.packedGroup 6 0x21c1f2866a825304a402583110d0d04c62478489077e1c0a042c08504922cfa042ca41042a13741dd82010a2a0924277825f02da0cf413b819111f20b5c0988085071e034c57882d2842b089c12482608317062c041420592760efa0d0c0d910d906160b588de82f7108c0d0414384760aa2078c8e10c4a06fa061c0c30e8d0176069897e803f007c19d805d0baa0a7200fc04102f606ec078829d003e006c02084ed0286042421d417b830a05ec101c455040903c602088bd12e603c45a48ae306f503c645e804101e2047c19c846c81e3010431f821501e212fc23840f1917a25cc211849901e2080c053438b8b360a7600481ae822b0454112424d924612442a44229853a106a08ac22d079e0b5411489bf022a1214247840904990de6041852102ba15a20abc31508ad0216429884d0fde2164430881903960c2c0ab808481930a6c0648432815f02bc24a4373847609041b5c9190e150a561c883e1066d03162a8829501890d9626d864908750cf600d8a608673110c2228ae8866f0d4c31940b5884e215c05a40c185b224ec01f40b3956e02cc58580c086671dfc05f868286231a5c05f864685ef07ac43788e3124606e402a824f057a0bd6213810d1009026602c809885a7100c3df89950f790b3e1a584d085770b3c15542b38dbe10e436e42b18466061c11742a983d6238a152c6d30a021b0a150c22b01690a7e1c582a0853b04944594291803e06ba098ca0301ee04c407a4141952e29c414e886c819f00440ec40c187322a5c067829d0281019e002810f0182019a12dc2d3051a0aaa02ec3db00ba2772126c8770892113c02b882c844b08b4114848f044900fe1e78add007d08fe19e888e828f04340608146847b21b449c423793520032117c0cb158108a616a88ea844b0f6c16a8997137e04544604217915e1814455421382220f3c489859f082107e61a7852883cf0f3411e805385aa1524212848f00a5057e1cc815e83cb07dc0f980b708f606b655d88c4834f08ec542403d80f200f206fca9901bd068e11b8338807f00fc26b405380a624f42a241a1837212aa0cdc217066d064e16288d682bf240c0af403f807e010c1e141418312104c464413f9406087a064c48f01922d1a06ec0dd01f1047e14f82910d3504763a3804b0d2d046e03c8ab2823309dc159844c82271c0437783910ded03c62cd806681db1a5c34e83910d51030e061875081d328343bd40d1891e1122066c7b90d0205dc39b40c387221d2a054c775050e1d42004c9690011018e1ce84b88013018c00480a904520684259892f05ea0dca031c0a903ce084c054822903360684497800906e612cc21389a90b9601ec18a8063051a0bda05ac1b9023502b621c846281531d6405480ad0336002405a81a1018603b4003857c816b002411f80ac8153035412d81a1049a00240548281035a066c0f285d1023a15f400384e6815b066c05680c301a2164a056c19b0012221426380ad05aa2ba42478b1d0a6102b60d081e5019a123c2448597015a02d2066c19b0b7102b6074813f040d02a61eb837880131d6400480ad019a068457a8229125e127405489110186177422a850d07ee135c25f8b54815300240d0892f015a10440f38229093a03c405484ad14de247c2138117044a093c52684bf0aed02a607880a9015a002457a80b70346066c49785d106e604640d8811282330b64213844e81e300240d0892f015a2bd41e483730186109c16c84d707de172a056c9690ba200240cd8af5016e02a40568af1069613342688451047626cc07d8a03162e03c4224838f058a08bc1d8876c815b174400481a30152079c0cd8af50452046c0d880b7125e02b41408373074a064c07882a3049e0ac415d4113815a050415489c3080d03c60f3822915ea046c29e89b2815b0a943ab8681147e1ab2054c509001325a42e880a90346047c1e483cb001202dc203842b0a9e001c0d081e5093a02b4061891e815b17440cd80a9098e068c08f83c90796002405b84070856153c00381a109120dac57440a9801202dc2e8811f01e2066c0f2849d0346035408981a103f20d9449085bd0822046425780ad01520b5c2a682068227047c004848b163a12bc16c892c8013047c12d81a10346221426380090226069c2478b6f0821069e19988c30342221426381e5163a2d0c1e08119084e05a42978311034d0cce0d08885098e079407883dd040d044e08f819b0342221426381e50916122458e811901ca20f4089842f0b71069e46180e90aed047e4b481a7016e0ccc0cd81a301e2174424e8479034207e41b285f7018617bc2b681bb0816047a1b2c3650ab1069e0cd80f103ca174424e88850342119c0d384790896123c0a2811d81ca143c07981590239112e57481bb0896114422a82db04fa127c4e3851688f3169c2e1860b0c02187a0d3c3330336068c07888850342119c2e88559034e0e3c2e7859288cf1304526433381aa0684126839f066510be1bd8b1a88571e743bf875b144e1ef2203c7990ef616743dc4365854a0aa420f836508550db6296875c86cb0aa43a984390a590a962168479083e0db43bf41a7834e0a944e182a8854b10bc1b28b570a8100260d088b5054a002408c43dd919a10442f0432d888a11b217ac33b065a0a3417a42bd8a1a112a076c1a101e210c411f81f90186)))) (q (q (q (ReplayFast.packedGroup 6 0x722060c10f001a043c2cb80c0807f018411c8037007600fc2698b510caa067c08d85cd121a172208dc11b006e00ec0f4860d11a202ba0f4c03b006a159c4dc85e2823700dc19e8620807f00dc01c811b007e01c4195403f807e07a20ccc3e70bf9046e01f819900c20f3c08d83250b7600dc01c80fd063d05ae0b5802a864b018401b803901fa0c6419281c7105d0c9601b8039065224ac2c541618482162a08dc16102362bea18cc0370072162446d80090ae1066607e81398b6201b601b8039064900fe18c84d3027201b4085810f00aa016c2cb8449089e20b401f4073806e00e4495406d837a0ccc0368071806e00e42b385af00df24ac2ca406d80da01bc0388073006e16c4306819904610cce09c831909a6016c08685970a9104e61dd805b007e0ccc18c819f09a604cc09a8139024203ca09cc061026a04e402d8033021a138406d889d06820ce44e185d6868300dc19ec5e913de184219cc03b006a0ba414385f10bbe15cc2f143338632134c31383330c1a036c2b985fc866716c401b803902220c92195c5b1064b24ac118431f9256168218cc139092e21ca0b1c1630105025603d8094862f187413cc03700760ecc1aa8608812b09e404a84ef0623187401d88670c1109e604a824b806e00ec30683b50bf90256277809483cf0f3c1e5853a812b079c2ab862d062204542ed809511b2190a04ac111079e08cc0198037007600d401c84db133609e424387d10faa1f2418c824b088a0254237431180120c442c241e783ce0bfe004858483cf079c17f856a83cf288c2fa862d007600d42c7864311ae176c01b803903ce236c2d24311937a169217fc0350072070a0bcc239079e05e401f42f79536088a020c041008601fc4a242f58cb21c440bb875085bf1f34264424b8496087a169c281016e22da15ec00900b905361ec8405080205b41c7814d0d3201141ff42a584b2132c4c38404853b199434042958a821e345ac427f887e031213bc8a7046104964558125115d09d64b4888914ba0312139c4c7096906ae4b081aa828f08b40a3426396de0af202ec05d0dbd0936192832a84930a8c15441b5836a25a4369411f93fa047a0dac0d30962129436241998dce2bf449583e9033206d2118c23112d21c02118c0d315121bc2114c3d311f9085e25483e506a20e444f58887151a1334268814f011e0c0c0e8809b070d06ae2118549035607bc107c2d900190176365805d13c21b0202ec5d900ba1b5a0bdc341111d03fe5b480fe82870f4c50840af841e294c3b980090d7a02bc34987710286067c3b740af841e02bc2778714815f179c0bd86ed03d6083c24b84ad042e1dcc0eb80090d7a095c11d877102861dbc21180af04e622f210bca53041f17443ba417b914e002435e4143887213a2098c1db072a144a044c013011104a61a382a4823b01844bd80d7132e1244241848904e503f608881e881af043c1af8b40818b047406280d70d0627543bf40c58262031439d80d70d06085c38580fd0f7a049e0a1888081fb031409483d1042e1c2c0bd80c50c821f0400486dd15920d641ad8804818b035c34180c50efe00244ea86dc818b03f43e08641018903f6098873b0d5e049c0eb81d503a6002436e80d70d0618f406d81f303ee11ec05b842d0502243c3ce87b1118a1ef4433822911660bfc16e80fd04e9049e00486dd0d5e04c439d80d7024e1a0a06bc2170e16035c098873b04621f1435781d7045a002436e81bf04ae06c411d8a6481af083c06b875b04920a041264249841e092406b875b049b08c43e287bd042e1c2c32082630a920bd41264263858a0b92107c0090dba098c107877e84c704c406b823109be2d42124c2490f822a5c1dc424984621f1409880d70f7a1cec0cf86af03ae092459a845104c62ab43ad4263842e1c2c11880d70262137c5484249836204c439d82310f8a067c43186ae84630474118801f01ae1ef412487b107c6098c228844d03e60b1453e426f8baa09fa131c86909990926098873b042e1c2c1b982648463085c385864105ed083e09880d70f7a085c385873b04c608ec48c82310f61035e08e82170e16035c11d822d03d6087c07d82490f62083c1d783e70f39092611d821706d5035e098873b07aa085c385822d04921ec4088825902da25942cf80b71022035a132c25902da26dc4b2426384b205b44db860284931e741f382ce84630a543ce4217914e047210ac9d102da085a094c12904760aa409481310ec104a626c846b08a204a2107c3550f3906de24c831e83230f8c4fa8705099904c60c884bf00d21c2c09887590dba077c0c3823315722cfc07d823b041d0646098861903222294098419184761ef4456879c8263002436e80690e16077c34181f5066602dc1cf89310f62253c3ce41298696133a08ec0090db903fe15986d8810f0eac1f84085833e108c4b0806906ca16e203dc009046229ac1374069844e0924131824904be061c2e8824904be1454132807b148205640b681eb01fe13bc00480fb04a601a42288085036e0a62042c34b010e1332034c4ef0a2a07ac07f824904be099403d806904020024042844902620f7c28c811d062e0b7a03dc08503d603fc100851500f6112424481310e0614644cf809307e501ee0ab807b07e504763ad89950eb9021e043812b023a04a42f986b8810f) (ReplayFast.packedGroup 6 0x10da02ac05500b60aa40f582a3124622340868144810305dc440840503ee07cc1228243017a02e423d847703c2097421684cd01620202090c91715090476048803e81bb166c0d7405787b6015c551814881870a7c06140a38146037200ac01503ed046e00f826e822b09dc0da410b884607bc555410992d2041e2e880c481bf25a42e8871681b708b450840cb845a04442f283cf0b35001600281308137001404d40c1800a085a058c0050499029e002850a812b00140b24081800a0e5a03ac00509f101c600284e280030014000406f800a140a036c00500e9014e00284fa807f001444f403b8f3e1a744d0816d03ae2a3c33588a703ee071437b80b7008a08b4464822d0f3e1a740eb860b00760f6c12b823b134205b40a3822f046e1a6c22884650646096a01dc7930d3a1e7c3a58329151600e622980c4806f012c4fd403582b62d1200ec22d02220dbc2118af7003e0bda005c6b90c96012c34340058ba2002400e803b012a002c25d85bb01b6114c00285af152616b2002c01d001200ec00583a1000a00dc01a8a7712610076002801d007200fc46a8562807300d401c88ef001600fc02988d50009014e5298626807f0e9c0054005800a025429b801d0a66002c52989290aa500ee0028095006e00d429b803f0ae10076029803b003a092a01dc19f003a025401b8039007616bc308806d045601ba036c01d0016135424b84c902860f442e489bb0bc500ee0368071006e00ec01a812b07620b9c0b683df00e70c8c20c4071806e00ec01c88d1076a01cc11a807111b615d2039c00b09aa125c264814307a21712038c22b0b2101b600e80050a8600dc01d83b50a7d014e00e8005006e00ec029890d0a85014e46a801d012a00dc01d890d0b5d00fe47685aa803b025401f801d00a616ec13a85ac80a70254002801d0a6e00fc036800b092e00dc01a84d3169a24942d585a9137616cc0d488ed0ae1007601f88d5003900ce0dc892311c60edc11d895b0899007601f8005006600ec01a801d00a614e403888d70aa501c6002803300a614e40d5854b0016125c01d803509a623f44dc81e680db08d4115806d11aa0072036c095019500fe0058497012a00fc2d884d5079223f42b080ca807f002c0028033007e08ac02981ab00da17343108547006e00ec01a82e9025a0a0414380b7121e02ba036c3c9142100fe005800500e614d411884d5079215842b78037006a23b42c6812d016e0e8a00ec005012a00dc01c8535125614da005c317012a17040028557006e00d409688d5016e18b44b885f511da0bfa002c005001615ac00e80950b8200d401c88ef138e190a005c00b01fa001401f861c8017001400585a4807f001413c401d800a18b418880050016169448c823b012a170400482650b09002e0028009137a1612002c095074e02040388497095a07ac058800b000a00fc13e801c807f00ec01a8813016201c401f8219018200ec09980df109d00fe01b803b1066001424b807103d612b413e800b010202c400ec44706c229ba002c0710162020401f8037007600d4002810d07e220cc3fd8837088a01b441c8835148e123422e8830801701c40f584ad092e00cc00e80ef001608f200ec0a7003a2a0a053c07107b2029c04083f1016208b401d8035029608644098817101e1114265881a814f01c404080a7006e00ec01a88331026042427f40a780e202c40f584ad0102125c019827d088e29bc05381a106c102c6038803f010207ac1168223007600d401c884510161c4c0998849007200ec42280351016006c03680b103321832040c071092e12b404040c180e208b42d880c10b5e04542d4865511b216ea060c5670b6102060f5822d006600dc01d8035079e2cc4088824f10661fec11182d7119e111c2cf889880e302040388037007600d44098833026e04d444280ca810301c401d803501020304409813301bf210412a884a818300dc01d8832810300dc01d8833143200ec427407180e20f7c01f80090196020406040cb8b1226f42b8408180e20eec01b8a5300e616840eb883080e301c401c8081109103062ae855b15ca12a42af407180e208c41f2859080e301c401b8039042102c61fa8846810300fc0dd407182c204e2036c2ef11c900fe01f8035007601c4060840d1432207c03681210fea042c41380df06fe0ea44124071818201b424b807101020c6c1288107019602c44d5844714d901c60388107807e08e40e44071895a03040368445092e01c412880cb016226ac3fb40cb821600fc01b8035100101c608580c1088a00fc11c8037006a01c41ed8b13100208e44d4803f0066056408384f501960032038c10b018201b401f840b05b6002c08e8121112e05e4038811b0b6105e601a8821103a1fcc1c185fd07c617e208ec03f006e00d43fd410b80da0fc2060c03f10dd01b607e806d007e03040858033007600d401c82d5023a257c4068315168a020c43c817882c30f9406f40c185aa1032036c3cf0c5200fc11c8037006a0c6403680c116261ff40f488d902c107a612085a08237090411840df8b5a09042c840c1807e03041de80350076204a060c033007e0f3c31480c10472032c08d81e908920b5c06f41e98472072406d83cf047200ec01a844701be0efc415831d104610d4414411b807600d401c810f101a110c102410f888a)) (q (ReplayFast.packedGroup 6 0x87c24884488027004c05c8253018a1ee446e80cd080a02f4191879914b626d2062c9c7017b004c3e184a1132a031205cc0130f32128425484d100261e6405c822d0022043c1ea80c30f8615cc06240b98026004412980eb0e0d019e140867680c3004c03487368027032c030806703ee004c07b40678412094c00986810c6a1ee40668067048a090c3cc80090db20f9425483ab13d61014266838f017a0c0c12e893116d6024405b806d020a273a033c0130f72220434040618e0e004c3408009087a1b62009c799095201840098707123608b4088863709a20f7c23f817f0425004e25480130e6e090426883ed07d6004c39b824107f612a4091863504b2095c267808d039a029a030c79900261cdc3dc810f1159004e033801300c20ac4112863701ae15f2033c23309ba034c030c01304660f3c31b811f0e0e04441b7818700ce167c006401380c200240094061879e18dc03080db0172031c0d140db81b6061c30180b70211031e06d87070c6e25d40d880fd01f6031c46d86d8818f02e406340fd846605f41e7812d0c6e166c208857681b704440c3860e80271b643ab8131002603f43834013830e04b43dc80db0f8608cc1e7825f047622ac00980fb008a064c1e24131825a1ee43ab80db0f860ca41ab8799017a2a3206dc12309b6036a096c4dd031e250a093c07b0e6d047e3ac88a70db1043e3dc825304760f1c0f58919165e2ad400841098db222bc38340e38466038a07bc681016e02fc4b8877a81d71cdc1208a1f0f31036e10680da8197002436c40b181d202c45298720816302c438e80cb08720422065c0b10e3a016c08440b18baa03a400486b501d6194c065871b016203da065c70f00121ad4075865301d2294c390819f08460ca445381f70dc202dc11681f308ee032c0088a950322053406f40f7914e1b82075c0090d6a03a44ea806301bd03a62e88722800f001c43940e3800e241a06ec0071221036e003898e81a7001c49240cf800e168a061c0071241028e003876a8117001c4384089800e1322042cac9036902061eb8297163e0e7c1494065879a0042018c05510dd004e0a48b09039100464b485d100121b3c009874d00621eb400881f308f610b41408287152e1db201ac28102bd00c60cf80350df6004403281b70e5600c43d98adf0189019601887b3006a004c3a687a715de0b1447f82e4806b00c43d9861f0022031422984a7023e22f2018c11b0021004e009861f002217543d680090d9e07cc23d842d050200b411f802f83d60a8c1338b2e805b0cc415d40118ba200d4339803100ca00d42e880110ce600c4017843d0df61ecc30f802d151e1a940f582a1033a0e4a032c9d50ed900d61d3802c8063002401685d1074e1b3a017c9c700590046008802d0ba20e9c395402d805a294c008802f0ba21caa017c02f0ba21e9a017c5d10ce605dc017876d14521e2a017c5d90ba21eb42e8861b00121b3c3398af1010100b6016802f00621be4008872913a619c2018c011006200bc13a8718806300b40178031006a25a43394035805a00bc018864d048228cc330403192d205dc4e885d10df500be00481b5002200b41188725087a19b2016c1eb0ba200bc33984ad010a00bc016823b13b219ba017c02d0022174401780310e561a2c01a823b13b21c9a018c5d1005a00bc0f580650f4e1a7c2568031005a019411d89d90f4501962e8802d005e01940cf8088806b07ac4c68a03006902263528089047627643514089895a07ac042ca4d098204fc1034065824e1a844e186a2806b12b41034031940a2632017c01112d21cac52a87a6805b17444b487b2804b001c114401189de174400887b30402004e37d8009114e1b3a008c011010a1eb2008c9c30189001e008802d068a0d24003831309861204243816b005605a410340078f8e00b40088459097a00bc3ec87e700261f5c1a48345067600943f283fd00620ad43ee846b0fd2022400384f109ee13940ed87da806312740da849b015e1f943f38499092e1f7c1be80bd0186149452f402586921f640128459097a0adc23587e90fbe001c18584f7000a1f6a009c011005a00bc009815b012e130c2628345066a065c0758a990a41004e24184c5097a09844788167012e0cd40098262805f1f9c3e7802d005e0dfc1c187e5056e1f7a017c7c7005a0044017838f066a03dc07a8349067601943e5830f09d6141407188f90fa500be01687c70fca0adc15c87df005e1f72016cb53002300443f187c700221f643f480d308be00d40de802d0062071c3ed87cb0396033a01ac49709321f0c261849b093a28944e087dd05fa0db2018c4970932160c24e80ff09861314453870d043206e406e89d5053900b624184aa804710e413f4013812e25f2008c0130932131424e87c70fba008c3f48a25056a1f7c15c8031086a1fac008818d021d00463f281bd0f8e1f640458483093612743f0844f038e1f2c008859907021f3c01680350246028a018c7dd056a1f7c3ec84990936036c10582710fc20abc02684f30061036e3ec808b0fba0bb406d88c70fc1004e0ab84c30932131425e8497093612743ec87c70fd6073400987e908b6232c0ec84eb037a1474148826905be1f7c15b87e506ce0a5206dc7dd05e61f2a05ec1fb01d102e61e7806105a20a3417d40b187aa036a02dc453094e) (ReplayFast.packedGroup 6 0xa1c145828503aa23440e183070596013a03bc22d00ee00c4015801d03d608b410f80fb002223d41f3818e80ef07ac02bc1d701e1010e08380310272015c072802b045a129c2298043114a037c26780ad0476004c0f5821f021a160202bc0090282004405180af07c601e456781f2808702bc00883e3132500b603b8a41006201dc04583db008600ac11684df003a004c49a81f703d60a0405b821f00ae00b40b14079802208b40f981dd08ee069c10f40778116010c0188011005603ec03484df003a004c03b81f307c62b3203bc0af06a624d41d98281058a0cec1554043801200440a081b5008601dc04584df154e2902008c111002101de00481b507c6010c02e816712ce00240944043801206d40a0804301f627bc0884043806200ac00e80130012050400883530086059c00481410252258a021c009036a0f8c0a08129066d00ae25b80028023060c008804300ee01f403f8003023222940154011845a060c04480790106066c008819708ea0032008c22d0306066c008840f0b3e051c0064083833e07ec08c4079845a060c044807903f60464102832101a101e60c1819b045a01e42cf869b1536003411180db10f2061203cc17d09be01e4288811880f305f40c1822d0106025c03c822d02ba0cb445c415d865a0882041c0830af20574599801082fb05f40c5419b833607bc102403b807605fa00dc01b055107060048092823304440c18206819f22bc05b80ce817b042c05e410181fa18e407b40b982160a62031c063020e0a0414d8013083e10b4009407381ae042c1ba406589d2059a022c09301fa01cc02e88e1012603f4039805d03ae01140058065038206c411d80b902da09040a181eb043a130426385ec817301cc05c805c80e7271c032404580ca0114218805c808b024c07e804501f601941e980f7023204040a1803915160c8c0f588e1134208ec0b68417043d0116032809301fa011402e89a102da03140398a8a818b00e402e40b98126268407e404580ca03dc2fd833f02da04ac0228877058a080c1da817e80cb03dc0da8177017203144e780b711a6011403283e3126627bc1d7838f03f20502032c1b500ca080c05e82f904122402062c0f7036a024c07e8a7302cd02e607d80b9018a04660328203040d031604980fd01ee06d40bb80c5028604644d0805c823303dc0bb8875064607ac440823b1636087a05cc09301fa03dc0da817701f6059c05c8119036228fa05cc0b9041706d40bf812913d5046607b81b502ee05fc500841b071e04a419182c3051e0464160420981ae04a2008c3c10021081e1e18010840b0f14008420385aa00420fdc2d7002107be16c8010833f0fbc0084111822200420cdc35d0021065e1af801083070f3c008410b8796004206ec4db16a902d611580b4812704ec02e809308a2037400d885a81bb04ec02e81fd0292050c0f7817f028604ec02e81fd0292090450f80110276017406e809308a22bfa049c10b027601740fe8093029104ee0cf81178026041c02dc02300b5042e254817e8127024c26740c5836a274c07b40a9820e29740bf4099936a05fa049c23b04820aa40a14071801203da02ac8a7021100ce0a58177026500962838070803721bc01281b9006602040f5822b04461fb402a8a3b003621e4049813b022e083a049c033037202043f680550036060c0f5822b0446093c27f8471097e0e7c17140338126009411d803312c2042a019c01304560b2408384a7083e10b426884cf01520f7c228880911ce00442488427006628c44024093812608ac164833b0132031201ec19f0025009601e80a3045613640128a35033611c201ec4d9004a06e401e409382ba07f412889c702ba07f40188197012621ba018c22b059200c20f7c1b503db279c0bf41e983ee0b4c49a40138ba2004a01cc5d1007103b62e880ec8017174400541e78ba22bb201dc5d10075076e2e882f483b3174415941cd8ba22d9a089c5d1022502a62e880a8839717443f841c98ba216d20e3c5d10af506ee2e882f0835f174457541ab8ba229fa0d4c5d10b0d068e2e8855483431744315419d8ba2181a0ccc5d10c8906562e885be832717443b4418f8ba21e7a0c6c5d10ded061e2e8879282ff1744366417b8ba21b8a0bcc5d10e6105ae2e8873c82d3174434741678ba21ae20b2c5d10e9505862e8871082bf17443ae415b8ba21d420acc5d10cb1055e2e8867a829b1744342414b8ba2191a0a4c5d10d6d050e2e886b282831744361413f8ba2110209cc5d10d2d04de2e886b0826b174435441338ba21a32098c5d10f7d04b62e886e8824f1744344411f8ba21c3208dc5d10ddd043e2e886568213174432841058ba21a7207ec5d10d0d03de2e8864a81eb174433540eb8ba2197a072c5d10f01036e56e801081af0d5c00840d384722c440a040cf874a0652066c3d3019d032e0c48370818f039407980f5074a2724073837903d9031611581eb037209244018202817b0efc00840b9935a0042030c1cd007d00be11688a102f600b4017401d803a046a009c0610026049a030c0610e0e1e6405c8011017a253c34040bd80c2047c38340b98f321ee403087070196077c060877b07960d5c1cf8ad480c31e6405c835500c102e605c806180c2004205cc79907ce004c39b84a9044e0eb426684d1058a114411d888301f6))) (q (q (ReplayFast.packedGroup 6 0x35c05e400d826a0f940824003801a00440048855000605fc254800f08b206d41f280c5099900460018009001e11640088021028500460e0800380060074034800c8007003400881b70005005611883290259000e0f88003001e0454453810714ba0632008c117001f003c00a801d0021003e0078201001900560068ad9001d00460078009028200340d484db03fa295c238827302ce0c8c071804d0201003e072800f026203040c7400f801e00240068011019a047a008c0cf00b9003e072815f00120174026802b00060534028818e801b003c00682bd00220034007803b02990036006802d0022043c4ea80de801b0044016800d00320072006c011005a00344ea81a30296268403b81d711c2053c0e28243002a00e402480a7064e2a2a006c03d003600b400880eb001e003409c825714aa17ac122801504b900f600d81d7003204e200dc02d03e2006c08d402d80f20024008804507be2654083401f8012011200dc0df002203ac21e81408023002400d801f0022049c45380fc8023016400d801f005a004408d8107068600f2008c011012608e4035806680b3019c00d801f00b200440b3812d02d208e4035c2410429019e00d801f001e04cc0bd8009029222bc05b8011000e032c26f401b8006006c02fc07500f1006e001802d003601640eb8257048206bc096804d134602dc4d0816d03e611f45b08368803700b400188b100350166016805f001201640338149116203f2033c8a700bd0166004805900bf00b402f8003024e05ec0838453015a1754009405f827600b600782bd001e00b200dc0090285003e0048067138e006c0da805f001e07b40a1405f836a03dc0bb820a8037229c4e3801b001e046c03582308037019c4e3805f003602bc075819302ee12a41f284cd1492101200dca370036055a033c0df00be02c41a889c713ca05e202fc05f00120524033800f00eb229c0bd40678012017c06f81bb01621674033817880bf002402f800f00ea0504453811a80eb017c03a8009027a06d4060817e80eb017c03a800f00ce09da03ac003114e01ae060818c80bf01ac0338281001201d402f807793aa006a02fc0f7008a05dc1ef805f080501d600481b513aa055a035c28101d6064c0358067015d01ae0bb83e513d6017e202838f06460b0a02cc8a70125015e4e38230806300c41184051817e28ba00ec8a7003a07da026c281050e0132027c0b7073e01ca026c8bd002500c60bb81088037030407a40198036003643781b9045600c4006805f00a207fa006c031001a07ac4918041003202ac0268059018d01360a980f2803306e40208145095500360f589230082029405a80190019010e0048056806f06644ea81f701ca02dc59088c506b60d641408935034a004a017c02f0086229c08f800100d604dc0af814d0096072c098816b006e201c073834d073e18c2021c043005a053201bc03701c9010e2ec803b93aa0392017c8a700d2047a016c0030057229c08f402180ba03f401088b10291008602e807b015206d200ec109017e046a008c01d03060f541ec80110006008401582310226174a015c18307aa0044010801d059e09040bc85d3072202c2010c3d90022000c08d80df04820b3a00ec00900060f6c0b388a7025900461ea81ab0305000e001800f806200ac00e8000800700440f5822d0006087c11d801f1482003c4708a1f031d003e50f80e88007002407d80110006010c018802b00020074034803b07ce23d2001c00100560322000c22d002600bc0168003001e0044004804f01b22db401081a102b606d40f984e903ee24d423b809f03c20a0414180010d3206ac0c3804d071e13341348384804303645b681ab01b20f641d780fb0b3e00840b68a810d31013e00480110026010c027807500ee10b203ac043001200b40348013039a0a1c03a81608007041c009822d00120044001804306a6129c2bf804f13de0774090404f805e01a4009801f02f2013c0da4003805e004c034800301de109c041807d0369020e4368ad280fb004404c83e308a21124162886502fd015e564805c805b00bc040802c805f0024017807d00ad00be00480130146007c01780830086013c03f4083806202ca017c8a50292004c49a8281005d015e00988a5045a028c00f808300ba015c0a44083914a07dc0f980b708f6020c0b08075035a010a041c93505020a1c462804280fb1244041807d0436113a041c07d058a004407d808311a2010a041c00901f60b141ea801100260ecc510834f159205fa03fc05d020e03fc2e3403b807602c203ec22d07aa00c41c540798012052200fc031003e0f5411680c3026e004408280391525007e0348031003e137c09a801108b207ac1f18031045a041c404823b043e03ec44181c8803f00c409a801f08a226d4082401f8062022c00f832308d2071a00fc01104f6010c1a9803100fa0b14226891d003e01e203ec977026901e60188013026e1594083407580620d8c0088353009e05a45318963016e0e3c076818901f1013e03a823b009d01de20e8473032101d60088353045a07ac027825904ae24d40fb81f302da02340e9828b050a02dc05d836708ee078403b822301f623d44688151060e0c1404d80750712067203bc1b1043221fc0e1404f83d600441168123043e087407d81b100ee004c49a81bf11ea) (ReplayFast.packedGroup 5 0x632014cac90005008e00d80190042008c01b8a1f0319008600d80b1021e253c0bd400f81a6000a002c013000a00040078021031a00a411889b509d210d4083402983ca000a010c8a7001f003c004809301f9003e0048005037a000c05980050002050c00d81490482000c0bf801307b200b2002c009000a006c00c8093001e043c0bd801d83be006c00180b103ea253c027400f800a024c00d801900aa0014049843d000a003c00d8019005604b40c681bd003a26d402b401d800611640c6801d048a090c265830d0052011c0b9825d00420bac2028035046100a60018459005200fc12e816d06ee00c200ec4a90052095c12c84cf02de05cc1868060801f006c0028019003a00240498023087a047c0078012806f049412c40238036006402a401d8036006400180b1021e05ac0bd894f04ea035c0bc81c1107e000a002c02b0026006c0018005004600bc058810f02d60584004814909d200742f5845b152500be0048013005e053400780f6805f01fc5478037005d008e0028013026e002407e800f804613a2002c02b002600140048169001e03f2010c02906020472007c01b0006041449a801d006a288409a82dd0066106a002c00f0056004c001800501ea056400480f7003a07cc49a8a2107ce078c0f082e11416040c0e140058056004c002803b0012008201dc02b001e006c0b082450486000c01d816d06ee076a01dc0130036000c0b2816104ba0754004806502ce0254549801c800b001414082a700060e7c15f400588b2003c01480130076053c31c8a3d0602023c13680050b6e073c1fc80530a3e148c293803d12f2041a01ec301055a04fc1978435136900ee0078013009600a431c8301025618e451f85eb085a02442108154801f00ec015803d0036000c00f80b1021e05842548a1f115a012c268817907be00d400782c505d1007e0098003003e03d450f80090216035c56480f6803f004c0018881003e061c004839b03d205fa00fc013000612a450f84d10216035c1ef8ac9003d00f600d8003026604140a58259095222040b684d1026a0f7c20a403b802600ec09b89d9020d00ee001803d031e287c01d403d8036000c47080b1143e042c06b8ac900f100ee08580d7008500b650f88ad01ae0212015c0810005008649a8166803b042c06b8ac8803701ec00d892708a2136c238800301ba041c25384cf099a08ec1ef81ab001e0604451401b80d2000c04085d900260024083801b000602042ec8013001200440208107083e129c049801d023e14ac1a783550171007608380030bb2016c009401b8a9e076421c802e8023041c0b28187031e0ca40118460801f)) (q (ReplayFast.packedGroup 4 0xa2401a81d508fa07840d582c70759003600f801c8017070400780070046006c00c800f003a001c120802d1526114401c811f11f600c41528230800f000c003839f01aa01ca003c0070126000c1cf89b700e5001e00180d714e2001c00180d7021600ac009800d16420ddc05b816d1592002c097807080170024005400d8026000c06b810b1592002400180d702160074015801301ee00a4005804f13f1001e003801500220084015801b026a071c00680330809004600380150026000c06b8959050200840088136802b000c06b8a70800f0054003801d005e04c456f8106805f000c06b806312b1005600380130036006400180d70462047c4ac8281002310a4083400780360064001810b003a00ac1fd84df0022047c0f38015080a001c018401187f60074009802b13ce0042014c02903690086015802f003b006c010801902f600240a48037003a043a01bc01b006d008600d8021006f000402f40218012004c00d802b02c200dc09981490026000c1e8801b021e00ac0b08a3f03622b2400d80030162124c06b8a1f07ce00845278882806f006c0588179136a114401b8323065211b40b540378036043c099801b02f202c41f2840502e206540ba89b5095213440e8804b05ce0c2403684fd00de146c31c8283059a253c123402d8482) (ReplayFast.packedGroup 3 0x612e400040038752000600085d900050006003800d07ce0d5425480090016000400e80050026287c30083ad075e09140a181f7071a0274008400d8012002c000818d114e05fa005c009001e0074005800707ce0d541d780fb1526114400682410476005409381eb043e130401c846b026d00560038013001e0f9c00e800b06aa0ebc2548005071a028407d8a9308a221940068245048208ec0108011008a050c04381eb0366087a008c02703ee24d40f9801704d6078401280e0801f00740068243048a002c00980070056000c0ce8165020a03d4010800902fe2dac49a85eb03e6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16368 : (runProg 6 (evenMask 217) (s16368,get4 s16368 0) p16368).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h76 h84 h88 h91 h100 h107 h116 h117 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u91 (R u84 (R u76 Z1428 76) 84) 91)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u83 := (R (R (R (R u84 (R Z1021 u68 68) 84) u88 88) u92 92) u116 116)
  have u82 := (R (R (R (R u84 (R Z1022 u68 68) 84) u88 88) u92 92) u116 116)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u67 := (R u83 (R u71 (R u65 Z126 65) 71) 83)
  have u81 := (R u83 (R u82 (R u65 Z840 65) 82) 83)
  have u18 := (R u82 Z864 82)
  have u19 := (R u83 Z917 83)
  have u87 := (R u91 (R u84 (R u83 Z948 83) 84) 91)
  have u115 := (R u91 (R u84 (R u83 Z952 83) 84) 91)
  have good : Claims4 f s16368 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z6929,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u91 (R u83 Z1384 83) 91),(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z4600 u107 107)⟩,⟨(R u71 Z331 71),Z1712,(R u121 Z2949 121),Z5045⟩,⟨Z609,(R u7 Z1984 7),Z3386,Z5570⟩,⟨(R u76 Z790 76),Z2198,(R Z4296 u115 115),Z5786⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7006,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1497 u125 125),(R u57 Z2516 57),Z4651⟩,⟨(R u1 Z398 1),Z1755,(R u63 (R u57 Z3019 57) 63),Z5286⟩,⟨Z651,(R u71 Z2023 71),Z3651,(R Z5622 u107 107)⟩,⟨(R u84 (R u82 Z904 82) 84),(R u76 Z2284 76),Z4411,Z5817⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z7447 u28 28) u92 92),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u63 Z1557 63),(R (R Z2691 u20 20) u36 36),(R Z4704 u115 115)⟩,⟨(R u76 Z467 76),(R (R u100 (R Z1869 u68 68) 100) u116 116),(R u126 Z3203 126),Z5379⟩,⟨Z695,Z2071,(R Z4088 u107 107),Z5710⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z2344 u125 125),Z4463,(R Z5855 u115 115)⟩⟩,⟨⟨⟨Z293,(R (R (R Z7766 u28 28) u92 92) u116 116),Z293,Z293⟩,(R (R Z1654 u88 88) u92 92),(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z5021 u107 107)⟩,⟨(R (R Z514 u12 12) u27 27),Z1931,Z3319,(R Z5512 u107 107)⟩,⟨(R u71 Z742 71),(R Z2131 u107 107),Z4224,(R Z5754 u107 107)⟩,⟨(R u57 Z1244 57),Z2402,(R Z4556 u107 107),(R (R Z6546 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6937,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1447,Z2482,(R Z4615 u107 107)⟩,⟨(R u7 Z339 7),Z1731,(R u121 Z2955 121),Z5233⟩,⟨Z628,(R u7 Z1993 7),Z3446,(R Z5578 u115 115)⟩,⟨(R u76 Z797 76),(R Z2213 u171 171),Z4371,(R Z5793 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z7025 u116 116),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u126 Z1533 126),(R (R (R Z2581 u54 54) u58 58) u178 178),Z4664⟩,⟨(R u65 Z422 65),Z1779,(R u63 (R u57 Z3030 57) 63),Z5296⟩,⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z2044,Z3795,Z5629⟩,⟨(R u82 Z908 82),(R u100 (R u76 Z2288 76) 100),Z4427,(R Z5823 u115 115)⟩⟩,⟨⟨⟨Z263,(R (R Z7649 u28 28) u92 92),Z263,Z263⟩,(R u91 Z1580 91),(R (R (R u117 Z2766 117) u118 118) u125 125),Z4945⟩,⟨Z473,Z1876,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R (R Z5385 u107 107) u115 115)⟩,⟨Z702,(R u100 Z2075 100),Z4096,(R Z5718 u107 107)⟩,⟨(R (R Z1126 u88 88) u118 118),(R u126 Z2377 126),Z4523,Z6038⟩⟩,⟨⟨Z297,(R u1 Z1663 1),(R (R Z2925 u116 116) u118 118),(R Z5026 u107 107)⟩,⟨(R u91 Z531 91),(R (R (R Z1949 u46 46) u54 54) u166 166),Z3328,Z5540⟩,⟨(R u71 Z749 71),(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z4236 u115 115),(R Z5759 u107 107)⟩,⟨(R u121 Z1271 121),(R u63 Z2415 63),Z4567,(R (R (R Z6562 u28 28) u92 92) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z6993 u28 28) u92 92),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R (R Z1471 u30 30) u61 61) u157 157),Z2501,Z4627⟩,⟨(R u7 Z344 7),(R u100 Z1741 100),(R u121 Z2962 121),(R Z5268 u107 107)⟩,⟨Z635,(R u71 Z2010 71),Z3522,Z5606⟩,⟨(R u76 Z801 76),Z2243,(R Z4387 u107 107),(R Z5799 u107 107)⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z7343 u28 28) u88 88) u92 92),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,(R u126 Z1541 126),(R u82 Z2596 82),(R Z4676 u115 115)⟩,⟨(R u65 Z430 65),(R u100 Z1792 100),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z5310⟩,⟨Z679,(R u100 Z2057 100),Z3868,Z5636⟩,⟨Z1023,(R (R (R Z2319 u46 46) u61 61) u173 173),Z4443,(R Z5830 u115 115)⟩⟩,⟨⟨⟨Z285,(R (R Z7738 u28 28) u92 92),Z285,Z285⟩,(R (R Z1603 u87 87) u127 127),Z2825,Z4977⟩,⟨(R u76 Z480 76),Z1902,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z5398 u115 115)⟩,⟨(R u7 Z714 7),(R u57 Z2086 57),(R Z4104 u115 115),Z5736⟩,⟨(R u7 Z1149 7),(R u126 Z2386 126),Z4532,Z6246⟩⟩,⟨⟨(R u7 Z308 7),(R u65 Z1692 65),(R (R (R Z2930 u88 88) u116 116) u118 118),Z5033⟩,⟨(R u76 Z585 76),Z1957,Z3357,(R Z5552 u107 107)⟩,⟨Z762,Z2177,Z4263,(R Z5769 u115 115)⟩,⟨Z1288,(R (R Z2448 u107 107) u127 127),Z4579,(R Z6855 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R (R (R Z6999 u28 28) u92 92) u116 116),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1487,Z2505,Z4640⟩,⟨(R (R Z386 u68 68) u88 88),(R u100 Z1750 100),(R u126 (R u121 Z2996 121) 126),(R Z5278 u107 107)⟩,⟨Z646,(R u71 Z2018 71),Z3610,(R Z5617 u107 107)⟩,⟨(R u1 Z828 1),(R u100 Z2279 100),Z4396,(R Z5805 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z7361 u28 28) u92 92),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u126 Z1546 126),Z2667,(R Z4699 u115 115)⟩,⟨Z446,(R u100 Z1855 100),(R (R Z3121 u92 92) u116 116),Z5371⟩,⟨Z687,(R u100 Z2067 100),Z4079,(R Z5644 u115 115)⟩,⟨(R u117 Z1058 117),Z2334,(R Z4452 u115 115),Z5841⟩⟩,⟨⟨⟨Z289,(R (R (R Z7752 u28 28) u92 92) u116 116),Z289,Z289⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2878,Z5010⟩,⟨Z484,(R u117 Z1914 117),(R u126 Z3304 126),Z5406⟩,⟨(R u71 Z733 71),(R u121 Z2117 121),Z4116,(R Z5744 u115 115)⟩,⟨(R Z1205 u20 20),(R u126 Z2393 126),Z4544,(R (R (R Z6494 u28 28) u88 88) u92 92)⟩⟩,⟨⟨(R u71 Z320 71),(R u65 Z1700 65),(R u57 Z2945 57),Z5039⟩,⟨(R (R u76 (R Z598 u68 68) 76) u92 92),(R Z1974 u118 118),Z3375,Z5563⟩,⟨(R Z780 u12 12),Z2187,Z4284,Z5776⟩,⟨(R u82 Z1331 82),(R (R Z2453 u107 107) u127 127),(R Z4591 u107 107),Z6920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6931,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u91 (R u83 Z1385 83) 91),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R Z4603 u107 107) u115 115)⟩,⟨(R (R u71 (R Z333 u67 67) 71) u87 87),Z1718,(R u121 Z2951 121),(R Z5049 u115 115)⟩,⟨Z620,(R u7 Z1987 7),Z3390,(R Z5572 u115 115)⟩,⟨(R u76 Z791 76),Z2207,Z4304,(R Z5789 u107 107)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z7016,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,(R Z1498 u125 125),(R u121 (R u117 Z2538 117) 121),Z4652⟩,⟨(R u65 Z415 65),Z1756,(R u57 Z3020 57),(R Z5287 u115 115)⟩,⟨Z652,Z2030,Z3661,(R Z5623 u107 107)⟩,⟨(R u84 (R u82 Z905 82) 84),(R u100 Z2285 100),Z4412,(R Z5818 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z7454,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u63 Z1562 63),(R u117 Z2758 117),Z4723⟩,⟨(R u76 Z469 76),(R (R u100 (R Z1870 u68 68) 100) u116 116),(R u126 Z3205 126),Z5380⟩,⟨Z699,Z2072,Z4091,(R Z5712 u115 115)⟩,⟨(R (R (R (R Z1101 u18 18) u30 30) u54 54) u150 150),(R Z2345 u125 125),Z4464,Z5860⟩⟩,⟨⟨Z294,(R Z1655 u92 92),(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z5022 u107 107)⟩,⟨(R Z515 u12 12),Z1937,Z3323,Z5519⟩,⟨(R u71 Z745 71),Z2136,Z4227,(R Z5755 u107 107)⟩,⟨(R u57 Z1245 57),(R u63 Z2404 63),Z4559,(R (R Z6550 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z6972 u28 28) u92 92),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1461,Z2488,(R Z4616 u107 107)⟩,⟨(R u7 Z340 7),Z1732,(R u121 Z2956 121),Z5239⟩,⟨Z629,(R u7 Z1995 7),Z3469,(R Z5579 u115 115)⟩,⟨Z798,(R Z2214 u171 171),Z4379,(R Z5794 u107 107)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z7026,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u126 Z1535 126),(R (R (R (R Z2582 u18 18) u54 54) u58 58) u178 178),Z4665⟩,⟨(R u65 Z424 65),Z1782,(R u57 Z3032 57),(R Z5298 u115 115)⟩,⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z2045,Z3823,Z5630⟩,⟨(R u82 Z909 82),Z2295,Z4431,Z5825⟩⟩,⟨⟨⟨Z267,(R (R (R Z7691 u28 28) u88 88) u92 92),Z267,Z267⟩,Z1582,(R (R (R u117 Z2767 117) u118 118) u125 125),Z4950⟩,⟨(R u76 Z477 76),(R Z1894 u53 53),(R u63 Z3231 63),(R Z5387 u107 107)⟩,⟨Z703,Z2076,Z4099,(R Z5723 u107 107)⟩,⟨(R u7 Z1137 7),(R u126 Z2380 126),Z4524,(R (R Z6062 u28 28) u92 92)⟩⟩,⟨⟨Z298,(R u1 Z1666 1),(R (R (R Z2926 u88 88) u116 116) u118 118),(R Z5027 u107 107)⟩,⟨(R u76 Z573 76),(R (R (R Z1950 u46 46) u54 54) u166 166),Z3351,(R Z5542 u107 107)⟩,⟨(R u71 Z751 71),(R (R (R Z2159 u46 46) u58 58) u170 170),Z4247,Z5761⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u63 Z2418 63),Z4568,(R (R Z6566 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z6995 u28 28) u92 92),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R Z1472 u30 30) u61 61) u157 157),Z2502,Z4628⟩,⟨(R u71 Z362 71),Z1743,(R u121 Z2963 121),Z5270⟩,⟨Z638,(R u71 Z2012 71),Z3545,(R Z5608 u107 107)⟩,⟨(R u76 Z802 76),Z2245,(R Z4388 u107 107),(R Z5800 u107 107)⟩⟩,⟨⟨⟨Z194,(R (R Z7356 u28 28) u92 92),Z194,Z194⟩,(R u126 Z1542 126),(R (R Z2607 u116 116) u118 118),Z4684⟩,⟨(R u65 Z431 65),(R (R (R Z1817 u67 67) u107 107) u115 115),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z5338⟩,⟨Z680,(R u100 Z2061 100),Z4055,(R Z5638 u115 115)⟩,⟨Z1028,(R (R (R Z2320 u46 46) u61 61) u173 173),Z4447,Z5835⟩⟩,⟨⟨⟨Z286,(R (R (R Z7739 u28 28) u92 92) u116 116),Z286,Z286⟩,Z1606,(R u63 Z2830 63),(R Z4982 u107 107)⟩,⟨(R u76 Z481 76),(R u117 Z1903 117),(R u126 Z3301 126),Z5401⟩,⟨(R u7 Z716 7),(R u57 Z2089 57),Z4111,(R Z5738 u115 115)⟩,⟨Z1184,(R u126 Z2388 126),(R Z4535 u115 115),(R (R Z6254 u28 28) u92 92)⟩⟩,⟨⟨(R u7 Z309 7),(R u65 Z1694 65),(R u57 Z2939 57),Z5034⟩,⟨(R (R u76 (R Z593 u68 68) 76) u92 92),Z1963,Z3359,(R Z5553 u107 107)⟩,⟨Z772,Z2183,Z4276,Z5771⟩,⟨(R (R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58) u154 154),(R (R Z2450 u107 107) u127 127),Z4580,Z6908⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z7000 u28 28) u92 92),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,Z1490,Z2506,Z4641⟩,⟨(R u1 Z389 1),(R u100 Z1752 100),(R u126 (R u121 Z2997 121) 126),(R Z5282 u107 107)⟩,⟨Z647,(R u71 Z2019 71),Z3613,(R Z5618 u107 107)⟩,⟨(R u84 (R u82 Z901 82) 84),(R u76 Z2281 76),Z4400,(R (R Z5808 u107 107) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z7424 u28 28) u92 92),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1553,Z2668,(R Z4700 u115 115)⟩,⟨Z450,(R (R u100 Z1865 100) u116 116),(R (R Z3123 u92 92) u116 116),(R Z5373 u107 107)⟩,⟨Z689,(R u100 Z2068 100),Z4083,(R Z5645 u115 115)⟩,⟨(R (R Z1070 u81 81) u87 87),Z2336,Z4459,(R Z5844 u115 115)⟩⟩,⟨⟨⟨Z290,(R (R Z7754 u28 28) u92 92),Z290,Z290⟩,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2885,Z5014⟩,⟨Z485,Z1919,(R u126 Z3305 126),(R Z5409 u115 115)⟩,⟨(R u71 Z736 71),(R u121 Z2119 121),Z4199,(R Z5745 u115 115)⟩,⟨(R Z1207 u20 20),(R u126 Z2394 126),Z4547,(R (R Z6534 u28 28) u92 92)⟩⟩,⟨⟨(R u71 Z322 71),(R u65 Z1701 65),(R u57 Z2946 57),Z5040⟩,⟨Z599,(R Z1975 u118 118),Z3382,Z5564⟩,⟨(R u76 Z785 76),Z2188,Z4288,Z5777⟩,⟨(R Z1337 u92 92),Z2454,(R Z4592 u107 107),(R (R Z6922 u28 28) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6934,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 (R u83 Z1387 83) 91),(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z4612 u107 107)⟩,⟨(R u7 Z335 7),Z1720,(R u121 Z2952 121),Z5054⟩,⟨Z625,(R u7 Z1990 7),Z3422,Z5574⟩,⟨(R u76 Z795 76),(R Z2210 u171 171),Z4307,(R Z5790 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z7023,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1499 u125 125),(R u121 Z2541 121),(R Z4655 u115 115)⟩,⟨(R u65 Z418 65),Z1763,(R u57 Z3021 57),Z5290⟩,⟨Z653,Z2032,Z3670,Z5625⟩,⟨(R u84 (R u82 Z906 82) 84),(R u100 (R u76 Z2286 76) 100),Z4415,Z5820⟩⟩,⟨⟨⟨Z247,(R (R Z7646 u28 28) u92 92),Z247,Z247⟩,(R u63 Z1563 63),(R u117 Z2761 117),Z4724⟩,⟨(R u76 Z470 76),Z1871,(R u126 Z3206 126),(R Z5383 u107 107)⟩,⟨Z700,(R u100 Z2073 100),Z4092,Z5714⟩,⟨(R (R (R (R Z1102 u18 18) u30 30) u54 54) u150 150),(R Z2346 u125 125),Z4515,(R Z5866 u115 115)⟩⟩,⟨⟨Z295,(R (R Z1657 u88 88) u92 92),(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z5023 u107 107)⟩,⟨(R u91 (R u76 Z522 76) 91),(R (R (R Z1945 u46 46) u54 54) u166 166),Z3326,Z5532⟩,⟨(R u71 Z746 71),Z2145,Z4228,(R (R Z5756 u107 107) u115 115)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u63 Z2407 63),Z4560,(R (R Z6554 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z6976,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,(R (R (R Z1469 u30 30) u61 61) u157 157),Z2489,Z4623⟩,⟨(R u7 Z342 7),(R u100 Z1739 100),(R u121 Z2957 121),Z5245⟩,⟨Z631,(R u7 Z1996 7),Z3470,Z5584⟩,⟨Z799,(R Z2215 u171 171),Z4383,(R Z5796 u107 107)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z7298,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u126 Z1536 126),(R (R (R (R Z2585 u18 18) u54 54) u58 58) u178 178),Z4667⟩,⟨(R u65 Z427 65),(R Z1787 u36 36),(R u121 (R u91 Z3048 91) 121),Z5301⟩,⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z2053 u36 36),Z3854,Z5632⟩,⟨(R u82 Z910 82),(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z4435 u107 107),Z5826⟩⟩,⟨⟨⟨Z268,(R (R (R (R Z7695 u28 28) u88 88) u92 92) u116 116),Z268,Z268⟩,(R u91 Z1585 91),(R (R (R u117 Z2769 117) u118 118) u125 125),Z4971⟩,⟨(R u76 Z478 76),(R Z1897 u53 53),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z5388 u107 107)⟩,⟨Z704,Z2080,Z4100,Z5730⟩,⟨(R u7 Z1139 7),(R u126 Z2382 126),Z4527,(R (R Z6130 u28 28) u92 92)⟩⟩,⟨⟨(R u7 Z302 7),(R u1 Z1672 1),(R (R (R Z2927 u88 88) u116 116) u118 118),Z5029⟩,⟨(R u76 Z576 76),Z1951,Z3352,Z5544⟩,⟨Z758,(R (R (R Z2161 u46 46) u58 58) u170 170),Z4248,Z5766⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u63 Z2420 63),(R Z4571 u115 115),(R (R (R Z6841 u28 28) u68 68) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z6996 u28 28) u92 92),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1475,Z2503,(R Z4631 u115 115)⟩,⟨(R u71 Z364 71),Z1746,(R (R u121 Z2964 121) u125 125),Z5274⟩,⟨Z641,(R u71 Z2013 71),Z3547,Z5610⟩,⟨(R u76 Z803 76),Z2248,Z4391,(R (R Z5802 u107 107) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z7357 u28 28) u92 92),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u126 Z1544 126),Z2619,Z4685⟩,⟨Z436,(R u100 Z1845 100),(R (R Z3119 u92 92) u116 116),(R Z5343 u107 107)⟩,⟨Z683,(R u100 Z2062 100),Z4067,Z5640⟩,⟨(R Z1046 u53 53),(R (R Z2321 u61 61) u173 173),Z4448,(R Z5838 u115 115)⟩⟩,⟨⟨⟨Z287,(R (R Z7742 u28 28) u92 92),Z287,Z287⟩,Z1614,(R u117 Z2854 117),Z4984⟩,⟨(R u76 Z482 76),(R u117 Z1905 117),(R u126 Z3302 126),(R Z5403 u115 115)⟩,⟨(R u7 Z719 7),(R u57 Z2095 57),Z4113,Z5740⟩,⟨Z1196,(R u126 Z2390 126),(R Z4536 u115 115),Z6270⟩⟩,⟨⟨(R u7 Z317 7),(R u65 Z1695 65),(R u57 Z2940 57),Z5036⟩,⟨(R (R u76 (R Z596 u68 68) 76) u92 92),(R Z1971 u118 118),Z3372,(R (R Z5554 u107 107) u115 115)⟩,⟨Z773,Z2185,(R Z4279 u107 107),Z5772⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z2451 u127 127),Z4583,Z6911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z7002,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1495 u125 125),Z2507,Z4643⟩,⟨(R u1 Z392 1),(R u100 Z1753 100),(R u126 (R u121 Z2998 121) 126),(R Z5283 u107 107)⟩,⟨Z649,(R u71 Z2021 71),Z3642,(R Z5619 u107 107)⟩,⟨(R u84 (R u82 Z902 82) 84),(R u100 Z2282 100),(R Z4403 u115 115),(R (R Z5809 u107 107) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z7425,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1555,Z2671,(R Z4701 u115 115)⟩,⟨Z457,(R (R u100 (R Z1867 u68 68) 100) u116 116),(R u126 Z3200 126),Z5375⟩,⟨Z690,(R u100 Z2069 100),Z4084,Z5650⟩,⟨Z1076,Z2339,Z4460,(R Z5845 u115 115)⟩⟩,⟨⟨⟨Z291,(R (R Z7763 u28 28) u92 92),Z291,Z291⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2888,Z5018⟩,⟨Z491,Z1925,(R u126 Z3306 126),(R Z5410 u115 115)⟩,⟨(R u71 Z739 71),(R u121 Z2126 121),Z4203,Z5750⟩,⟨Z1235,Z2396,Z4548,(R (R Z6538 u28 28) u92 92)⟩⟩,⟨⟨(R u71 Z324 71),(R u65 Z1703 65),(R u57 Z2947 57),(R Z5042 u115 115)⟩,⟨Z603,(R Z1976 u118 118),Z3384,Z5566⟩,⟨Z787,Z2194,Z4292,(R Z5780 u115 115)⟩,⟨(R u91 (R u83 Z1378 83) 91),Z2461,(R Z4595 u107 107),Z6923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6936 u28 28) u92 92),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R u91 Z1390 91) u92 92),(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z4613 u107 107)⟩,⟨(R u7 Z336 7),Z1729,(R u121 Z2953 121),Z5206⟩,⟨Z626,(R u7 Z1992 7),Z3427,Z5575⟩,⟨(R u76 Z796 76),(R Z2212 u171 171),Z4308,(R (R Z5791 u107 107) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z7024,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u126 Z1530 126),(R u121 (R u117 Z2550 117) 121),Z4663⟩,⟨(R u65 Z421 65),Z1765,(R u63 (R u57 Z3029 57) 63),Z5292⟩,⟨Z663,Z2033,Z3689,(R Z5627 u115 115)⟩,⟨(R u82 Z907 82),(R u76 Z2287 76),Z4416,Z5821⟩⟩,⟨⟨⟨Z262,(R (R Z7647 u28 28) u92 92),Z262,Z262⟩,(R Z1574 u27 27),(R u117 Z2764 117),Z4935⟩,⟨Z472,Z1873,(R u126 Z3209 126),(R Z5384 u107 107)⟩,⟨Z701,(R u100 Z2074 100),Z4095,Z5715⟩,⟨(R u82 Z1108 82),(R Z2347 u125 125),(R Z4520 u107 107),(R (R (R Z5990 u28 28) u68 68) u92 92)⟩⟩,⟨⟨Z296,(R (R Z1658 u88 88) u92 92),Z2912,(R (R Z5024 u107 107) u115 115)⟩,⟨(R u91 (R u76 Z525 76) 91),(R (R (R Z1948 u46 46) u54 54) u166 166),Z3327,Z5535⟩,⟨(R u71 Z748 71),Z2151,(R Z4235 u115 115),(R Z5758 u107 107)⟩,⟨(R u121 Z1268 121),(R u63 Z2413 63),Z4564,(R (R Z6558 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z6992 u28 28) u92 92),Z35,Z35⟩,(R (R (R Z1470 u30 30) u61 61) u157 157),Z2490,Z4624⟩,⟨(R u7 Z343 7),(R u100 Z1740 100),(R u121 Z2961 121),Z5266⟩,⟨Z632,(R u71 Z2007 71),Z3519,(R Z5599 u107 107)⟩,⟨Z800,Z2242,Z4384,(R (R Z5797 u107 107) u115 115)⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z7338,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,(R u126 Z1539 126),(R (R (R (R Z2586 u18 18) u54 54) u58 58) u178 178),Z4668⟩,⟨(R u65 Z428 65),(R Z1788 u36 36),Z3071,(R Z5305 u115 115)⟩,⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z2055 u36 36),Z3866,(R Z5633 u115 115)⟩,⟨(R u82 (R Z915 u81 81) 82),(R (R (R Z2318 u46 46) u61 61) u173 173),Z4439,(R Z5829 u115 115)⟩⟩,⟨⟨⟨Z269,(R (R Z7735 u28 28) u92 92),Z269,Z269⟩,(R u91 Z1591 91),(R (R (R u117 Z2770 117) u118 118) u125 125),Z4972⟩,⟨(R u76 Z479 76),(R u117 Z1900 117),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z5395⟩,⟨(R u7 Z713 7),Z2083,(R Z4103 u115 115),Z5732⟩,⟨(R u7 Z1143 7),(R u126 Z2384 126),Z4528,(R (R Z6194 u28 28) u92 92)⟩⟩,⟨⟨(R u7 Z307 7),(R u65 Z1689 65),(R (R Z2928 u88 88) u118 118),(R Z5031 u115 115)⟩,⟨(R u76 Z579 76),Z1954,Z3353,Z5549⟩,⟨Z761,(R (R (R Z2162 u46 46) u58 58) u170 170),Z4259,Z5768⟩,⟨(R u121 Z1280 121),Z2429,(R Z4572 u115 115),(R (R (R (R Z6846 u28 28) u68 68) u92 92) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z6998 u28 28) u92 92),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1484,Z2504,(R Z4632 u115 115)⟩,⟨(R u71 Z369 71),(R u100 Z1749 100),(R u126 (R u121 Z2992 121) 126),Z5275⟩,⟨Z644,(R u71 Z2016 71),Z3550,Z5615⟩,⟨Z808,Z2254,Z4392,(R Z5804 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z7359 u28 28) u92 92),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u126 Z1545 126),(R (R Z2635 u19 19) u179 179),Z4688⟩,⟨Z440,(R u100 Z1849 100),(R Z3120 u92 92),Z5350⟩,⟨Z686,Z2064,Z4071,Z5641⟩,⟨(R Z1049 u53 53),Z2330,(R Z4451 u115 115),Z5840⟩⟩,⟨⟨⟨Z288,(R (R Z7743 u28 28) u92 92),Z288,Z288⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2876 u87 87) u115 115) u127 127),Z4989⟩,⟨Z483,(R u117 Z1911 117),(R u126 Z3303 126),Z5405⟩,⟨(R u7 Z725 7),(R u121 Z2115 121),Z4115,Z5741⟩,⟨Z1197,(R u126 Z2391 126),Z4543,(R (R Z6310 u28 28) u92 92)⟩⟩,⟨⟨(R u71 Z318 71),(R u65 Z1698 65),(R u57 Z2941 57),(R Z5037 u115 115)⟩,⟨(R (R u76 (R Z597 u68 68) 76) u92 92),(R Z1973 u118 118),Z3373,(R Z5557 u107 107)⟩,⟨Z774,Z2186,(R Z4280 u107 107),(R Z5774 u115 115)⟩,⟨(R (R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58) u154 154),(R (R Z2452 u107 107) u127 127),Z4584,Z6917⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z7003,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,(R Z1496 u125 125),(R u57 Z2509 57),Z4644⟩,⟨(R u1 Z395 1),(R u100 Z1754 100),Z3018,Z5285⟩,⟨Z650,(R u71 Z2022 71),Z3645,(R (R Z5620 u107 107) u115 115)⟩,⟨(R u84 (R u82 Z903 82) 84),(R u100 (R u76 Z2283 76) 100),(R Z4404 u115 115),(R Z5814 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z7446 u28 28) u92 92),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1556,Z2677,(R Z4703 u115 115)⟩,⟨Z459,(R (R u100 (R Z1868 u68 68) 100) u116 116),(R u126 Z3202 126),(R Z5377 u115 115)⟩,⟨Z691,Z2070,(R Z4087 u107 107),(R Z5708 u107 107)⟩,⟨(R (R (R (R Z1098 u18 18) u30 30) u54 54) u150 150),(R Z2342 u125 125),Z4461,Z5850⟩⟩,⟨⟨⟨Z292,(R (R (R Z7764 u28 28) u92 92) u116 116),Z292,Z292⟩,(R (R Z1653 u88 88) u92 92),Z2897,Z5019⟩,⟨Z493,Z1928,(R Z3315 u127 127),Z5415⟩,⟨(R u71 Z740 71),(R u121 Z2128 121),(R Z4219 u107 107),(R Z5753 u107 107)⟩,⟨(R u57 Z1242 57),Z2401,(R Z4555 u107 107),(R (R Z6542 u28 28) u92 92)⟩⟩,⟨⟨(R u71 Z326 71),(R u65 Z1704 65),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z5044⟩,⟨Z605,(R u7 Z1981 7),Z3385,(R Z5567 u115 115)⟩,⟨Z788,Z2196,(R Z4295 u115 115),(R Z5781 u115 115)⟩,⟨(R u91 (R u83 Z1381 83) 91),Z2463,(R Z4596 u107 107),Z6926⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16368 ok16368)
