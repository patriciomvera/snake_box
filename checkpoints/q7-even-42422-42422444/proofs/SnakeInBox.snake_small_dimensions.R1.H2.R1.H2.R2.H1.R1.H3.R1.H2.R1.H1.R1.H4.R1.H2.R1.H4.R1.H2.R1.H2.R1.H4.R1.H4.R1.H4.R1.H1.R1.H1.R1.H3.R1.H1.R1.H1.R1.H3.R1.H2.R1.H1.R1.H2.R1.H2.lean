import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s31728 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440993) (lf 972888580521803802) (lf 90117)) (node (lf 35736342732825) (lf 125351037141016) (lf 35736342732825) (lf 35736342732825)) (node (lf 9371810785588483047582) (lf 1144040762611908680) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123710025212065) (lf 111062486171696) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 13490069641) (lf 1026906486007955484) (lf 7674755353052736733222) (lf 13490069641)) (node (lf 15503646887) (lf 1080983767806246940) (lf 15503646887) (lf 15503646887)) (node (lf 98531217821735768226848774) (lf 126458467909734) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15235375275) (lf 7305577260705321746440) (lf 15235375275) (lf 15235375275))) (node (node (lf 14026940557) (lf 105562176651328) (lf 7453376426261984362564) (lf 14026940557)) (node (lf 16040468655) (lf 981894682009731124) (lf 16040468655) (lf 16040468655)) (node (lf 114912724033677) (lf 96766418878476) (lf 114912724033677) (lf 114912724033677)) (node (lf 140204243271870) (lf 8191102043237306908684) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 87421711769747) (lf 1035951068658057312) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015777091735) (lf 8486403099391829803072) (lf 105015777091735) (lf 105015777091735)) (node (lf 119860928987282) (lf 14496776218) (lf 119860928987282) (lf 119860928987282)) (node (lf 3440941) (lf 828750302432985110) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1204359) (lf 3375481) (lf 999900283084193824) (lf 1204359)) (node (lf 1008894837821505680) (lf 1080989262411497496) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 106115288670369) (lf 8855464088253328293964) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789603) (lf 13960151120) (lf 15369789603) (lf 15369789603))) (node (node (lf 95117487743109) (lf 1026915279751708683) (lf 7674737340853250474026) (lf 95117487743109)) (node (lf 101166882275464) (lf 139648446693404) (lf 101166882275464) (lf 101166882275464)) (node (lf 4899528713) (lf 1080989262948466788) (lf 4899528713) (lf 4899528713)) (node (lf 140203907735727) (lf 972865489569316872) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10403111059) (lf 1035937874518523976) (lf 999917877820375110) (lf 10403111059)) (node (lf 132503030849709) (lf 98964100251700) (lf 132503030849709) (lf 132503030849709)) (node (lf 7449731147) (lf 1103473178103300116) (lf 7449731147) (lf 7449731147)) (node (lf 3211529) (lf 8781541968785162420236) (lf 3211529) (lf 3211529))) (node (node (lf 1279039888305635340) (lf 1080990361923141643) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105565532897460) (lf 1080969471202082880) (lf 105565532897460) (lf 105565532897460)) (node (lf 122610379350219) (lf 14496825376) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162431) (lf 7305676347593705472022) (lf 3162431) (lf 3162431)))) (node (node (node (lf 2483134469) (lf 85770966892568) (lf 8781587015776552484896) (lf 2483134469)) (node (lf 29140078338083) (lf 981883685282676764) (lf 29140078338083) (lf 29140078338083)) (node (lf 15235342531) (lf 1035951066443415636) (lf 15235342531) (lf 15235342531)) (node (lf 7449927719) (lf 130854635290686) (lf 7449927719) (lf 7449927719))) (node (node (lf 647199) (lf 98965375320116) (lf 972886382974910512) (lf 647199)) (node (lf 24741897609229) (lf 1080958476085788716) (lf 24741897609229) (lf 24741897609229)) (node (lf 936859236700815496) (lf 16443375696) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175186128) (lf 7305793433487435923464) (lf 16175186128) (lf 16175186128))) (node (node (lf 83417800140907063963435012) (lf 139651667558411) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1482931) (lf 8855464075059188760628) (lf 1482931) (lf 1482931)) (node (lf 53331750395977) (lf 1103469879702585366) (lf 53331750395977) (lf 53331750395977)) (node (lf 3195157) (lf 7305631310497920057364) (lf 3195157) (lf 3195157))) (node (node (lf 121506572181645) (lf 900805692213133336) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548469) (lf 1035933475465379904) (lf 1548469) (lf 1548469)) (node (lf 15101304989) (lf 1103512761596231716) (lf 15101304989) (lf 15101304989)) (node (lf 3342663) (lf 7674728322658879438870) (lf 3342663) (lf 3342663)))) (node (node (node (lf 188423) (lf 126450682494987) (lf 7674611237864660615206) (lf 188423)) (node (lf 125905692565637) (lf 8412616103305648078876) (lf 125905692565637) (lf 125905692565637)) (node (lf 112713432342661) (lf 123153356161110) (lf 112713432342661) (lf 112713432342661)) (node (lf 7584145509) (lf 14497169482) (lf 7584145509) (lf 7584145509))) (node (node (lf 1695919) (lf 139650056749063) (lf 1071965575314260038) (lf 1695919)) (node (lf 846771849111306380) (lf 1144046258291081260) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8043708269824413548682) (lf 108860778528776) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007269) (lf 6493929530858903093260) (lf 2007269) (lf 2007269))) (node (node (lf 819742003734659206) (lf 125353386082390) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 103916265447589) (lf 1026920777310175286) (lf 103916265447589) (lf 103916265447589)) (node (lf 114912724066449) (lf 1103496267982045206) (lf 114912724066449) (lf 114912724066449)) (node (lf 3440925) (lf 999900282278887444) (lf 3440925) (lf 3440925))) (node (node (lf 6375596055) (lf 1080962874132037656) (lf 6375596055) (lf 6375596055)) (node (lf 12953575607) (lf 109959216545864) (lf 12953575607) (lf 12953575607)) (node (lf 140202699612319) (lf 96768432144426) (lf 140202699612319) (lf 140202699612319)) (node (lf 3424597) (lf 7305631313796454940698) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 286731) (lf 3506533) (lf 972867690203217952) (lf 286731)) (node (lf 53330676293657) (lf 17046339608) (lf 53330676293657) (lf 53330676293657)) (node (lf 175926223028256) (lf 1035940071327039564) (lf 175926223028256) (lf 175926223028256)) (node (lf 123709890961617) (lf 14496956464) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 221195) (lf 1035913683047514123) (lf 7305703380186586021930) (lf 221195)) (node (lf 11208532105) (lf 8855446047466539712540) (lf 11208532105) (lf 11208532105)) (node (lf 127007486189767) (lf 17047437432) (lf 127007486189767) (lf 127007486189767)) (node (lf 15168258218) (lf 6124994647185017716744) (lf 15168258218) (lf 15168258218))) (node (node (lf 11879587985) (lf 1026926274868150283) (lf 8781541999571487998020) (lf 11879587985)) (node (lf 12819226791) (lf 900818889574252596) (lf 12819226791) (lf 12819226791)) (node (lf 8117504253868195217548) (lf 1103489670241091596) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 3162371) (lf 882806691430170636) (lf 3162371) (lf 3162371))) (node (node (lf 120407060603027) (lf 139653010219104) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015642841239) (lf 8412634137495366893632) (lf 105015642841239) (lf 105015642841239)) (node (lf 186922681532436) (lf 91270202834976) (lf 186922681532436) (lf 186922681532436)) (node (lf 3211569) (lf 6125057705276382412822) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335435) (lf 3473785) (lf 7305793446681575456800) (lf 1335435)) (node (lf 1008911880453062800) (lf 126451891093528) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 869299194036617376) (lf 1035940072535146572) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1859779) (lf 14899675230) (lf 1859779) (lf 1859779))) (node (node (lf 112711552868493) (lf 94566053412875) (lf 972891880130478122) (lf 112711552868493)) (node (lf 1342097980609806346) (lf 819749698234925100) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 5436416009) (lf 1144046262183395430) (lf 5436416009) (lf 5436416009)) (node (lf 17114718415) (lf 7674593206973476683784) (lf 17114718415) (lf 17114718415))) (node (node (lf 14161240211) (lf 139651399606344) (lf 8191291228506517274698) (lf 14161240211)) (node (lf 12953460909) (lf 98964100268084) (lf 12953460909) (lf 12953460909)) (node (lf 14027448523) (lf 134702523645972) (lf 14027448523) (lf 14027448523)) (node (lf 3326217) (lf 6051207677487115059220) (lf 3326217) (lf 3326217))) (node (node (lf 88521223397517) (lf 139653412601863) (lf 88521223397517) (lf 88521223397517)) (node (lf 12685041819) (lf 1080983770222166080) (lf 12685041819) (lf 12685041819)) (node (lf 122610245066907) (lf 1103475378200330276) (lf 122610245066907) (lf 122610245066907)) (node (lf 3350935) (lf 7453277321781414592534) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 100064618266648) (lf 891813892295540772) (lf 9463472261)) (node (lf 10773348923200854310916) (lf 810733702887145500) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1613893) (lf 1035953265466703956) (lf 1613893) (lf 1613893)) (node (lf 131407143526567) (lf 114362363281476) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1187975) (lf 119858848161844) (lf 972891880533131312) (lf 1187975)) (node (lf 1351106279510458380) (lf 1035947772606201900) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1663051) (lf 1103464381204840456) (lf 1663051) (lf 1663051)) (node (lf 16174940336) (lf 7674737322161552801800) (lf 16174940336) (lf 16174940336))) (node (node (lf 810733704834072708) (lf 123154631229524) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12282388643) (lf 1035926878395613236) (lf 12282388643) (lf 12282388643)) (node (lf 101553310987325458780586000) (lf 91269531746326) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3277079) (lf 972868788909555732) (lf 3277079) (lf 3277079))) (node (node (lf 8117414157133615939724) (lf 85769960259608) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953559213) (lf 918844280784126024) (lf 12953559213) (lf 12953559213)) (node (lf 53332690001999) (lf 1103486373450989606) (lf 53332690001999) (lf 53332690001999)) (node (lf 3391821) (lf 972886381230080022) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1237127) (lf 17046757400) (lf 936849888703545382) (lf 1237127)) (node (lf 30239724199971) (lf 8855355975473992138780) (lf 30239724199971) (lf 30239724199971)) (node (lf 918844288368394372) (lf 1080990361923141718) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7584145481) (lf 1103512764549021776) (lf 7584145481) (lf 7584145481))) (node (node (lf 2214731789) (lf 864791193073483830) (lf 118761215950928) (lf 2214731789)) (node (lf 3288719399) (lf 8855256909476329340980) (lf 3288719399) (lf 3288719399)) (node (lf 42336231399437) (lf 122054918258696) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781943) (lf 6272586616372495335436) (lf 16577781943) (lf 16577781943))) (node (node (lf 819742003734659206) (lf 9329115222) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9002857885867424759972) (lf 119858982223926) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 132506252353737) (lf 1103512760656707606) (lf 132506252353737) (lf 132506252353737)) (node (lf 3244321) (lf 7453376399873705295892) (lf 3244321) (lf 3244321))) (node (node (lf 12819112095) (lf 1026926274868150296) (lf 12819112095) (lf 12819112095)) (node (lf 106115691372719) (lf 1080983770759037000) (lf 106115691372719) (lf 106115691372719)) (node (lf 9371954918371161129118) (lf 1103496269324222506) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3359063) (lf 8191102050933888303130) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548899) (lf 3309929) (lf 972868789714862112) (lf 548899)) (node (lf 106113677910173) (lf 131956025983000) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691421873) (lf 112158239801420) (lf 106115691421873) (lf 106115691421873)) (node (lf 1013431976714764496) (lf 12752191550) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1269899) (lf 139648446816284) (lf 936849888971980842) (lf 1269899)) (node (lf 12416589989) (lf 8855464061865049227292) (lf 12416589989) (lf 12416589989)) (node (lf 1035941177416278150) (lf 1144039664710877280) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1648379043718479918) (lf 7010438362724686807048) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 1204243) (lf 105562176946240) (lf 1071975471724216388) (lf 1204243)) (node (lf 35737416622125) (lf 8855355988668131672116) (lf 35737416622125) (lf 35737416622125)) (node (lf 990906280989720716) (lf 1103496267310956556) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 3252619) (lf 118759604977676) (lf 3252619) (lf 3252619))) (node (node (lf 14698111123) (lf 1080989262411497483) (lf 14698111123) (lf 14698111123)) (node (lf 9076653869361651925142) (lf 1144026468423663680) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 188022797295638) (lf 12349341728) (lf 188022797295638) (lf 188022797295638)) (node (lf 3391797) (lf 972867689532129302) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597603) (lf 3219847) (lf 7453376406470775062560) (lf 1597603)) (node (lf 2886000675) (lf 17046634520) (lf 2886000675) (lf 2886000675)) (node (lf 5033730115) (lf 8053768276) (lf 5033730115) (lf 5033730115)) (node (lf 195719848296484) (lf 1103490773108179006) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 112711552966797) (lf 864790088797028363) (lf 118759605272624) (lf 112711552966797)) (node (lf 11611234467) (lf 1144019870011621420) (lf 11611234467) (lf 11611234467)) (node (lf 119311039013063) (lf 16442884116) (lf 119311039013063) (lf 119311039013063)) (node (lf 9372026984762097385646) (lf 972874285662470152) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 46732801122323) (lf 112155823800331) (lf 1071975472529522768) (lf 46732801122323)) (node (lf 132504104607917) (lf 119858848006196) (lf 132504104607917) (lf 132504104607917)) (node (lf 13893198023) (lf 107762072190996) (lf 13893198023) (lf 13893198023)) (node (lf 3293453) (lf 7305586274501646270484) (lf 3293453) (lf 3293453))) (node (node (lf 103914386186389) (lf 131949449314315) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819194011) (lf 8855446067257749012544) (lf 12819194011) (lf 12819194011)) (node (lf 999920078253867162) (lf 1103486373316771876) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3506497) (lf 891813891356016662) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000375941) (lf 9328820248) (lf 7453376408669798318116) (lf 10000375941)) (node (lf 125905692565667) (lf 819740902141902876) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042054213) (lf 1080990361923141716) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 1103492972668338246) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302667) (lf 1035926879402246196) (lf 891820490707484740) (lf 1302667)) (node (lf 103915728511147) (lf 1008900882584829996) (lf 103915728511147) (lf 103915728511147)) (node (lf 120410416455883) (lf 1103472077786349576) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007219) (lf 972891877848776712) (lf 2007219) (lf 2007219))) (node (node (lf 810733704834072708) (lf 131950455947348) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1482805) (lf 139650057306164) (lf 1482805) (lf 1482805)) (node (lf 114912858317001) (lf 96767089967126) (lf 114912858317001) (lf 114912858317001)) (node (lf 3490073) (lf 828759098391920660) (lf 3490073) (lf 3490073))) (node (node (lf 2214846491) (lf 1026915279751708696) (lf 2214846491) (lf 2214846491)) (node (lf 12684992669) (lf 1144026468960534600) (lf 12684992669) (lf 12684992669)) (node (lf 12913153249393488019486) (lf 1103496269055787046) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3178833) (lf 972888580253368342) (lf 3178833) (lf 3178833)))) (node (node (node (lf 40133852209157) (lf 819740903148535836) (lf 7674701309857208188966) (lf 40133852209157)) (node (lf 10847144907794593103878) (lf 1026906483659014172) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1026932878649892996) (lf 1080987070501879904) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8121000009) (lf 134706148081774) (lf 8121000009) (lf 8121000009))) (node (node (lf 3288473609) (lf 1008906381149601846) (lf 7674728344649111994430) (lf 3288473609)) (node (lf 4228243499) (lf 8412580087702768582708) (lf 4228243499) (lf 4228243499)) (node (lf 1495237412451287052) (lf 1103466580496564236) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007229) (lf 972862191302819852) (lf 2007229) (lf 2007229))) (node (node (lf 18143619751945) (lf 126458468032614) (lf 18143619751945) (lf 18143619751945)) (node (lf 9002857885867424645268) (lf 1026920778652483638) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8855446076609906966728) (lf 93468823470106) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3227943) (lf 8781541973183208931348) (lf 3227943) (lf 3227943))) (node (node (lf 14966579355) (lf 109956800512024) (lf 14966579355) (lf 14966579355)) (node (lf 140200686117023) (lf 1008916275747618888) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332689952801) (lf 130853293113386) (lf 53332689952801) (lf 53332689952801)) (node (lf 3539287) (lf 891813891624452122) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 972874287273082912) (lf 1204357)) (node (lf 123705863938193) (lf 1080987063388209176) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691323553) (lf 8486511192379956658252) (lf 106115691323553) (lf 106115691323553)) (node (lf 1013430876934635680) (lf 13289062470) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 42334217805837) (lf 94563637493771) (lf 972881984525680682) (lf 42334217805837)) (node (lf 828759099600830600) (lf 1035913684256079900) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 4899528773) (lf 139653010096224) (lf 4899528773) (lf 4899528773)) (node (lf 16175194319) (lf 6125039683181291503624) (lf 16175194319) (lf 16175194319))) (node (node (lf 10134659219) (lf 109960223178824) (lf 8781560015069509140550) (lf 10134659219)) (node (lf 11216124835161333678096) (lf 1008905279020630068) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6376005711) (lf 1103464382010146836) (lf 6376005711) (lf 6376005711)) (node (lf 3482023) (lf 972885281047347212) (lf 3482023) (lf 3482023))) (node (node (lf 18143888236557) (lf 139653278654564) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115288719541) (lf 1035933474257272896) (lf 106115288719541) (lf 106115288719541)) (node (lf 1835225) (lf 108862389141536) (lf 1835225) (lf 1835225)) (node (lf 3522869) (lf 972868789043773462) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1409359877) (lf 85770966892555) (lf 8781541979780278698016) (lf 1409359877)) (node (lf 15235063971) (lf 8486276978811053899804) (lf 15235063971) (lf 15235063971)) (node (lf 14161584323) (lf 131956025983060) (lf 14161584323) (lf 14161584323)) (node (lf 1099004218327990436) (lf 114361960628286) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 7527046286980976582794) (lf 918833285130780683) (lf 7674728336952530599984) (lf 7527046286980976582794)) (node (lf 1400995) (lf 900814491527741484) (lf 1400995) (lf 1400995)) (node (lf 114912455598217) (lf 2007224) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129856716849) (lf 118759604944904) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46730922074117) (lf 1035940071326973963) (lf 46730922074117) (lf 46730922074117)) (node (lf 16174686353) (lf 8855446060660679245876) (lf 16174686353) (lf 16174686353)) (node (lf 16040714439) (lf 134704671129620) (lf 16040714439) (lf 16040714439)) (node (lf 3244303) (lf 972862191839690772) (lf 3244303) (lf 3244303))) (node (node (lf 103914654638229) (lf 17046634507) (lf 103914654638229) (lf 103914654638229)) (node (lf 104466222497946) (lf 8855464081656258527296) (lf 104466222497946) (lf 104466222497946)) (node (lf 15101305051) (lf 1103496268921569316) (lf 15101305051) (lf 15101305051)) (node (lf 3162439) (lf 1071957876451164182) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 123154362794008) (lf 8781541981979301953572) (lf 13221666949)) (node (lf 15369347237) (lf 864776898415689756) (lf 15369347237) (lf 15369347237)) (node (lf 112713432342723) (lf 139654083772500) (lf 112713432342723) (lf 112713432342723)) (node (lf 1071983720075411622) (lf 1103503967784779846) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1433735) (lf 1080962875944468532) (lf 909835988728627270) (lf 1433735)) (node (lf 97318390243469) (lf 8855473077860397006892) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698520779) (lf 12349145096) (lf 14698520779) (lf 14698520779)) (node (lf 1859795) (lf 972858892767887372) (lf 1859795) (lf 1859795))) (node (node (lf 47832447000599) (lf 17046757460) (lf 47832447000599) (lf 47832447000599)) (node (lf 169328347742228) (lf 864791192066850870) (lf 169328347742228) (lf 169328347742228)) (node (lf 132505178595529) (lf 104463671476246) (lf 132505178595529) (lf 132505178595529)) (node (lf 3244315) (lf 891813891221798932) (lf 3244315) (lf 3244315))) (node (node (lf 2080595991) (lf 98961684070424) (lf 2080595991) (lf 2080595991)) (node (lf 11732417495893667069982) (lf 1080973869248577608) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123710025195679) (lf 1103503965637296166) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293521) (lf 8781587010278994346006) (lf 3293521) (lf 3293521)))) (node (node (node (lf 9740205143286557491204) (lf 85767544340491) (lf 7674737338654227218470) (lf 9740205143286557491204)) (node (lf 11745419427) (lf 139648446398492) (lf 11745419427) (lf 11745419427)) (node (lf 56630687883331) (lf 1080989269525135460) (lf 56630687883331) (lf 56630687883331)) (node (lf 1621361844068057160) (lf 5903624711100845686792) (lf 1621361844068057160) (lf 1621361844068057160))) (node (node (lf 5436219409) (lf 100064618807350) (lf 8781541996272953114686) (lf 5436219409)) (node (lf 7449600047) (lf 1144019870548492340) (lf 7449600047) (lf 7449600047)) (node (lf 114912724082829) (lf 90169349013516) (lf 114912724082829) (lf 114912724082829)) (node (lf 140204310388927) (lf 972865489837752332) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1269787) (lf 131956026204272) (lf 1269787) (lf 1269787)) (node (lf 170428463505430) (lf 900825484228100160) (lf 170428463505430) (lf 170428463505430)) (node (lf 8855446076609906933904) (lf 1103492969715548186) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3244331) (lf 8781587009179482718228) (lf 3244331) (lf 3244331))) (node (node (lf 8191210140627843104918) (lf 1080976068271767576) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325167) (lf 1026930674257133640) (lf 17114325167) (lf 17114325167)) (node (lf 1585320401457250336) (lf 104465416306736) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3318163) (lf 972885281986871322) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 972891879056736282) (lf 155653)) (node (lf 53328528777241) (lf 126450682986520) (lf 53328528777241) (lf 53328528777241)) (node (lf 1581121) (lf 1080973869785677896) (lf 1581121) (lf 1581121)) (node (lf 123710025179345) (lf 1103496269726875696) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 900799099506311300) (lf 1026906483658555403) (lf 972891879862042662) (lf 900799099506311300)) (node (lf 8486322024707295297670) (lf 119857237393436) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821735768159698950) (lf 139653413552230) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15973761226) (lf 7674512142180183867400) (lf 15973761226) (lf 15973761226))) (node (node (lf 10805715081) (lf 105562445086784) (lf 7674737355146901635140) (lf 10805715081)) (node (lf 11745452199) (lf 8265042163909842763828) (lf 11745452199) (lf 11745452199)) (node (lf 121510062301325) (lf 134702523580428) (lf 121510062301325) (lf 121510062301325)) (node (lf 140204243140798) (lf 7305676342096147333132) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10671595675) (lf 1035951066443415563) (lf 10671595675) (lf 10671595675)) (node (lf 135802505339063) (lf 8855337980866691924032) (lf 135802505339063) (lf 135802505339063)) (node (lf 22817710148) (lf 130852219371546) (lf 22817710148) (lf 22817710148)) (node (lf 3457325) (lf 7231844335302459260950) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335431) (lf 3408249) (lf 1071957877122252832) (lf 1335431)) (node (lf 1008911880453079196) (lf 125352379449368) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 869299194305118384) (lf 1026932873280389196) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892579) (lf 16443441336) (lf 1892579) (lf 1892579))) (node (node (lf 112709673787525) (lf 1035922481355735084) (lf 972886382572257322) (lf 112709673787525)) (node (lf 101166882259080) (lf 810742496564248620) (lf 101166882259080) (lf 101166882259080)) (node (lf 5436416069) (lf 1144046262049177700) (lf 5436416069) (lf 5436416069)) (node (lf 17114718439) (lf 972867688592605192) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013723795) (lf 1080973870792310856) (lf 1071975471858434118) (lf 12013723795)) (node (lf 12953460911) (lf 139650057011252) (lf 12953460911) (lf 12953460911)) (node (lf 6375989319) (lf 1103475377126588436) (lf 6375989319) (lf 6375989319)) (node (lf 3227913) (lf 972888579582279692) (lf 3227913) (lf 3227913))) (node (node (lf 1279038238836817932) (lf 126452897874022) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819341483) (lf 105561170034752) (lf 12819341483) (lf 12819341483)) (node (lf 122610379350171) (lf 1103503965234642976) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244351) (lf 7674611229068567592982) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630618117) (lf 85771235328024) (lf 1071975469308297248) (lf 4630618117)) (node (lf 55528894275619) (lf 8412526031313100505116) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161633475) (lf 1080987063388209236) (lf 14161633475) (lf 14161633475)) (node (lf 6912794663) (lf 1103490773510832196) (lf 6912794663) (lf 6912794663))) (node (node (lf 647215) (lf 98965106901044) (lf 8781541988576371720240) (lf 647215)) (node (lf 26941055082509) (lf 94566053740588) (lf 26941055082509) (lf 26941055082509)) (node (lf 972888033719779464) (lf 2007256) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175186096) (lf 7674728314962298044424) (lf 16175186096) (lf 16175186096))) (node (node (lf 83418980732527781374738436) (lf 9060401236) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12148170915) (lf 1026919679140855860) (lf 12148170915) (lf 12148170915)) (node (lf 62127843418185) (lf 87970996813846) (lf 62127843418185) (lf 62127843418185)) (node (lf 3227925) (lf 972865490374623252) (lf 3227925) (lf 3227925))) (node (node (lf 6936696433977169445004) (lf 1026906483658555416) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1548461) (lf 1144040762075037760) (lf 1548461) (lf 1548461)) (node (lf 14832738461) (lf 130852890460196) (lf 14832738461) (lf 14832738461)) (node (lf 3162443) (lf 8191237156723686408214) (lf 3162443) (lf 3162443)))) (node (node (node (lf 319495) (lf 131950455947288) (lf 7305703377987562766374) (lf 319495)) (node (lf 125906229436549) (lf 8855337961075482624028) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907571875973) (lf 1035953265466703958) (lf 125907571875973) (lf 125907571875973)) (node (lf 8121016421) (lf 1103512764146368586) (lf 8121016421) (lf 8121016421))) (node (node (lf 7600842271574581133446) (lf 139650057429044) (lf 936859785516154954) (lf 7600842271574581133446)) (node (lf 846773498580074636) (lf 139649520435244) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1679437) (lf 1103492968507588616) (lf 1679437) (lf 1679437)) (node (lf 2007221) (lf 7305586270103599759372) (lf 2007221) (lf 2007221))) (node (node (lf 86871553228934) (lf 126452897726550) (lf 86871553228934) (lf 86871553228934)) (node (lf 103916265447573) (lf 1080963973643927606) (lf 103916265447573) (lf 103916265447573)) (node (lf 132506252353741) (lf 114359276273686) (lf 132506252353741) (lf 132506252353741)) (node (lf 3473693) (lf 972881983049285652) (lf 3473693) (lf 3473693))) (node (node (lf 6375858207) (lf 98964099989528) (lf 6375858207) (lf 6375858207)) (node (lf 12953575599) (lf 1008926176720977992) (lf 12953575599) (lf 12953575599)) (node (lf 1144037465621479630) (lf 12349423658) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3473749) (lf 972865490777276442) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548875) (lf 3539301) (lf 828753601639006240) (lf 548875)) (node (lf 87045020344130017658339344) (lf 131948912230424) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1441187619047604256) (lf 1080976068271833164) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123709890961569) (lf 1103503966308384816) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 352267) (lf 1080949679992307723) (lf 7674638261661448142890) (lf 352267)) (node (lf 12416589991) (lf 1008892086491807772) (lf 12416589991) (lf 12416589991)) (node (lf 927851487757353094) (lf 8486529217773582450784) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 130857051963562) (lf 6272568599774962565128) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 14027071633) (lf 1035933476472012864) (lf 7674755369545411149892) (lf 14027071633)) (node (lf 16040452263) (lf 1144024268595068980) (lf 16040452263) (lf 16040452263)) (node (lf 936861435992506508) (lf 107761535320076) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3187075) (lf 891813890684928012) (lf 3187075) (lf 3187075))) (node (node (lf 14698127515) (lf 1035953267681312868) (lf 14698127515) (lf 14698127515)) (node (lf 135802505322663) (lf 8486421113790339317824) (lf 135802505322663) (lf 135802505322663)) (node (lf 186922681532436) (lf 1103478676466827296) (lf 186922681532436) (lf 186922681532436)) (node (lf 3244337) (lf 6272631657866327261206) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597579) (lf 3506553) (lf 7674728328156437577760) (lf 1597579)) (node (lf 1335331) (lf 139653412601880) (lf 1335331) (lf 1335331)) (node (lf 869298094524989600) (lf 1144040762880344140) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1859747) (lf 134706147819630) (lf 1859747) (lf 1859747))) (node (node (lf 95118293049477) (lf 139649519812619) (lf 1071975469979385898) (lf 95118293049477)) (node (lf 11745468587) (lf 8486367059599694495788) (lf 11745468587) (lf 11745468587)) (node (lf 114912455614661) (lf 139653412749414) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114718383) (lf 972868788104249352) (lf 17114718383) (lf 17114718383))) (node (node (lf 7748434236364146507923) (lf 139651399090187) (lf 8781587038866296668234) (lf 7748434236364146507923)) (node (lf 11879686289) (lf 1026940573888315444) (lf 11879686289) (lf 11879686289)) (node (lf 14027448519) (lf 12349243412) (lf 14027448519) (lf 14027448519)) (node (lf 3178765) (lf 6124994653782087483412) (lf 3178765) (lf 3178765))) (node (node (lf 103914654638235) (lf 139653412872294) (lf 103914654638235) (lf 103914654638235)) (node (lf 12684976283) (lf 119859653312576) (lf 12684976283) (lf 12684976283)) (node (lf 122610245001371) (lf 1103478676735262756) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375425) (lf 7674638250666331865110) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000343173) (lf 105562176487448) (lf 118759605174308) (lf 10000343173)) (node (lf 11611185315) (lf 1144013271868014620) (lf 11611185315) (lf 11611185315)) (node (lf 46734412128323) (lf 1080989262411497556) (lf 46734412128323) (lf 46734412128323)) (node (lf 127008828350631) (lf 134704671522884) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302673) (lf 1008905281906409524) (lf 1071975470382039088) (lf 1302673)) (node (lf 1351104630041640972) (lf 1080983768879988780) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12175202411205714526218) (lf 82472499068936) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2023669) (lf 972886380290555912) (lf 2023669) (lf 2023669))) (node (node (lf 85771907383428) (lf 125351037141003) (lf 85771907383428) (lf 85771907383428)) (node (lf 12282388627) (lf 1144040761269731380) (lf 12282388627) (lf 12282388627)) (node (lf 101553901283135817486237712) (lf 1103475377260806166) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3293463) (lf 8191102047635353419796) (lf 3293463) (lf 3293463))) (node (node (lf 8117414155484147122316) (lf 139648445939736) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559197) (lf 981896882375196744) (lf 12953559197) (lf 12953559197)) (node (lf 53332690001951) (lf 104464745218086) (lf 53332690001951) (lf 53332690001951)) (node (lf 3440973) (lf 8191246163922941165590) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1368199) (lf 774704900767711243) (lf 118759605190694) (lf 1368199)) (node (lf 56628540137507) (lf 918820093944234012) (lf 56628540137507) (lf 56628540137507)) (node (lf 8412634141899923931268) (lf 139653412601942) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8121016393) (lf 130855843250256) (lf 8121016393) (lf 8121016393))) (node (node (lf 3288473613) (lf 100064618512438) (lf 1071971072872398928) (lf 3288473613)) (node (lf 4228259887) (lf 819754096281436212) (lf 4228259887) (lf 4228259887)) (node (lf 44535388872717) (lf 1103512759717183496) (lf 44535388872717) (lf 44535388872717)) (node (lf 139654554501302) (lf 828747003226963980) (lf 139654554501302) (lf 139654554501302))) (node (node (lf 18143619768341) (lf 17046757462) (lf 18143619768341) (lf 18143619768341)) (node (lf 9002857885867424759956) (lf 1008906380142968886) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709085524113) (lf 130851950936086) (lf 123709085524113) (lf 123709085524113)) (node (lf 3277089) (lf 7674737328758622568468) (lf 3277089) (lf 3277089))) (node (node (lf 14966595743) (lf 1080969471201902616) (lf 14966595743) (lf 14966595743)) (node (lf 106115691372703) (lf 119860190183496) (lf 106115691372703) (lf 106115691372703)) (node (lf 1144037465621381278) (lf 114360618450986) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3408215) (lf 7674611231267590848538) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342697) (lf 8191102054232423186464) (lf 77978150488493595035746308)) (node (lf 123705863954589) (lf 14630715416) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691421857) (lf 1026940575498928204) (lf 106115691421857) (lf 106115691421857)) (node (lf 1013431976714764448) (lf 134703329247300) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1400971) (lf 810742494416699403) (lf 118759605223466) (lf 1400971)) (node (lf 11879620745) (lf 1026906485001322524) (lf 11879620745) (lf 11879620745)) (node (lf 1035941177349128326) (lf 8855473106447699329120) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13503521126143398363182) (lf 7305586267904576503816) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1543675923) (lf 105561169854475) (lf 7674755370644922777670) (lf 1543675923)) (node (lf 62126769446957) (lf 918833288083767348) (lf 62126769446957) (lf 62126769446957)) (node (lf 1695823) (lf 114358605185036) (lf 1695823) (lf 1695823)) (node (lf 3318163) (lf 7305766414088694906892) (lf 3318163) (lf 3318163))) (node (node (lf 8043492070650799079562) (lf 125353386246244) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9076626847213796245654) (lf 119859653017664) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 188022327394326) (lf 1103486373048336416) (lf 188022327394326) (lf 188022327394326)) (node (lf 3424565) (lf 828753600967917590) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7674737335355692335136) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 6641602571436743295004) (lf 11208532131) (lf 11208532131)) (node (lf 5033746499) (lf 17046356052) (lf 5033746499) (lf 5033746499)) (node (lf 125909316706469) (lf 1103492972131467326) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 6346382602072256233604) (lf 864790093830291508) (lf 7305766433879904206896) (lf 6346382602072256233604)) (node (lf 1417387) (lf 900814489111822380) (lf 1417387) (lf 1417387)) (node (lf 114912455614601) (lf 16443015204) (lf 114912455614601) (lf 114912455614601)) (node (lf 1974385) (lf 882806691161735176) (lf 1974385) (lf 1974385))) (node (node (lf 29139004497941) (lf 112159246434380) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030833297) (lf 139652607934516) (lf 132503030833297) (lf 132503030833297)) (node (lf 14966972619) (lf 1103490770289606676) (lf 14966972619) (lf 14966972619)) (node (lf 3326221) (lf 7674521155976508391444) (lf 3326221) (lf 3326221))) (node (node (lf 121506572230805) (lf 131950724448368) (lf 121506572230805) (lf 121506572230805)) (node (lf 12013887643) (lf 1008911877701107776) (lf 12013887643) (lf 12013887643)) (node (lf 999920078253801626) (lf 1103489671851704356) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3522881) (lf 936849887629803542) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074117765) (lf 9060401176) (lf 7674737337554715590692) (lf 11074117765)) (node (lf 125906229436579) (lf 8412580074508629049372) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042086981) (lf 126451891093588) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805189808295) (lf 1103496271203270726) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433739) (lf 1035926877187244043) (lf 909834889216999492) (lf 1433739)) (node (lf 97318390292621) (lf 8486529189186280128556) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893214411) (lf 1103473177297993736) (lf 13893214411) (lf 13893214411)) (node (lf 2023651) (lf 999917873659625480) (lf 2023651) (lf 2023651))) (node (node (lf 98966516703364) (lf 131948912214027) (lf 98966516703364) (lf 98966516703364)) (node (lf 20669964324) (lf 7379562420672666271798) (lf 20669964324) (lf 20669964324)) (node (lf 123709085573325) (lf 134702523662358) (lf 123709085573325) (lf 123709085573325)) (node (lf 3522841) (lf 972874286467776532) (lf 3522841) (lf 3522841))) (node (node (lf 2214846487) (lf 94566053412888) (lf 2214846487) (lf 2214846487)) (node (lf 1564735) (lf 109956934828104) (lf 1564735) (lf 1564735)) (node (lf 1576312102153994270) (lf 114360350015526) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3211601) (lf 8191264178321450680342) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9739988966106397196292) (lf 918820094950866972) (lf 7674728331454972461094) (lf 9739988966106397196292)) (node (lf 10847144912192639614982) (lf 1035913683047972892) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1630279) (lf 123159933026400) (lf 1630279) (lf 1630279)) (node (lf 8121098313) (lf 15973679214) (lf 8121098313) (lf 8121098313))) (node (node (lf 5435957257) (lf 1026920779659116598) (lf 7453376422963449479230) (lf 5435957257)) (node (lf 7449468971) (lf 8486367063997741006900) (lf 7449468971) (lf 7449468971)) (node (lf 1495239061920055308) (lf 1103469879031496716) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1810621) (lf 828750301761896460) (lf 1810621) (lf 1810621))) (node (node (lf 1261025489527685140) (lf 126458467762187) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1499191) (lf 8855473083357955145782) (lf 1499191) (lf 1499191)) (node (lf 8265082710607389065360) (lf 96767358402586) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3260711) (lf 7674755343157132083220) (lf 3260711) (lf 3260711))) (node (node (lf 12819095703) (lf 109959216431128) (lf 12819095703) (lf 12819095703)) (node (lf 12819292335) (lf 1144037464076976200) (lf 12819292335) (lf 12819292335)) (node (lf 193520556818512) (lf 134702523875376) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162463) (lf 118759605092378) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 891813892027105312) (lf 1335429)) (node (lf 123708011454621) (lf 123153356161048) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557171377) (lf 1008918474770874444) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504023779) (lf 134703731900490) (lf 15504023779) (lf 15504023779))) (node (node (lf 80999653353768227677749252) (lf 94567060389932) (lf 7674728333653995716650) (lf 80999653353768227677749252)) (node (lf 101166882275492) (lf 1144040759659118620) (lf 101166882275492) (lf 101166882275492)) (node (lf 40136939708425) (lf 8855473108646722584676) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194287) (lf 828750301493461000) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403094675) (lf 119860190306376) (lf 972891882009526342) (lf 10403094675)) (node (lf 11216124835161333661712) (lf 1026919677798547508) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 7449747535) (lf 1103469879568367636) (lf 7449747535) (lf 7449747535)) (node (lf 3514795) (lf 7453376395475658784780) (lf 3514795) (lf 3514795))) (node (node (lf 15944730714125) (lf 139653278367755) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416639157) (lf 1080969471202066496) (lf 12416639157) (lf 12416639157)) (node (lf 1777864) (lf 1103492970118201376) (lf 1777864) (lf 1777864)) (node (lf 3359031) (lf 8191102048734865047574) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483101701) (lf 98965106622475) (lf 7674755349754201849888) (lf 2483101701)) (node (lf 11476983971) (lf 8855211860285916020764) (lf 11476983971) (lf 11476983971)) (node (lf 15235326147) (lf 14630715476) (lf 15235326147) (lf 15235326147)) (node (lf 134155788124324) (lf 134704671473726) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 7527046286980775231620) (lf 918833289358835764) (lf 972885283463266352) (lf 7527046286980775231620)) (node (lf 1417261) (lf 1144024268058198060) (lf 1417261) (lf 1417261)) (node (lf 119310502109321) (lf 16443228222) (lf 119310502109321) (lf 119310502109321)) (node (lf 7583965233) (lf 999900281473581064) (lf 7583965233) (lf 7583965233))) (node (node (lf 46732801155093) (lf 112159246712908) (lf 46732801155093) (lf 46732801155093)) (node (lf 132504104607889) (lf 1008905280631341108) (lf 132504104607889) (lf 132504104607889)) (node (lf 16040845519) (lf 14496727060) (lf 16040845519) (lf 16040845519)) (node (lf 3260687) (lf 6125039689778361270292) (lf 3260687) (lf 3260687))) (node (node (lf 121506840682645) (lf 17046790264) (lf 121506840682645) (lf 121506840682645)) (node (lf 103366039781530) (lf 1026926276210622528) (lf 103366039781530) (lf 103366039781530)) (node (lf 14832853197) (lf 114360215797796) (lf 14832853197) (lf 14832853197)) (node (lf 3211591) (lf 7305766419586253045782) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221798021) (lf 125353386082328) (lf 972888581192892452) (lf 13221798021)) (node (lf 12148056197) (lf 1144019868937879580) (lf 12148056197) (lf 12148056197)) (node (lf 125907571876035) (lf 17046634580) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108012517094375590) (lf 1103512763877933126) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695879) (lf 98965107179572) (lf 936857586492899398) (lf 1695879)) (node (lf 103915460010125) (lf 1035922480349102124) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893198019) (lf 1103486371437723656) (lf 13893198019) (lf 13893198019)) (node (lf 1859763) (lf 5903633720499123699724) (lf 1859763) (lf 1859763))) (node (node (lf 84022336846697872777953286) (lf 17046339595) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716973740197) (lf 900819986804178998) (lf 101716973740197) (lf 101716973740197)) (node (lf 132506252353743) (lf 1103489670912180246) (lf 132506252353743) (lf 132506252353743)) (node (lf 3277083) (lf 909828289731313684) (lf 3277083) (lf 3277083))) (node (node (lf 4228112411) (lf 119858847449112) (lf 4228112411) (lf 4228112411)) (node (lf 1432179870104207390) (lf 109959216529480) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 140202833862863) (lf 1103512761730449446) (lf 140202833862863) (lf 140202833862863)) (node (lf 3342673) (lf 999917874599149590) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9740205143287027277830) (lf 85771235786780) (lf 972886382303821862) (lf 9740205143287027277830)) (node (lf 15503515811) (lf 1080949679992782876) (lf 15503515811) (lf 15503515811)) (node (lf 56630687948871) (lf 125358956281956) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040878283) (lf 6124985639985762959368) (lf 16040878283) (lf 16040878283))) (node (node (lf 9731940489) (lf 100063611633675) (lf 7674755366246876266558) (lf 9731940489)) (node (lf 11879702699) (lf 7527172400960118521908) (lf 11879702699) (lf 11879702699)) (node (lf 121509793849541) (lf 1103473177566429196) (lf 121509793849541) (lf 121509793849541)) (node (lf 140204310257855) (lf 972867688861040652) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10404098780955983101962) (lf 14630715403) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 170427993604118) (lf 900825484362317888) (lf 170427993604118) (lf 170427993604118)) (node (lf 8855446076609772716176) (lf 111061009776666) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3260715) (lf 1071975468502990868) (lf 3260715) (lf 3260715))) (node (node (lf 1318945) (lf 112158239719448) (lf 1318945) (lf 1318945)) (node (lf 17114325151) (lf 1144039663100264520) (lf 17114325151) (lf 17114325151)) (node (lf 193520556703776) (lf 1103490772168654896) (lf 193520556703776) (lf 193520556703776)) (node (lf 3342687) (lf 7453376403172240179226) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 8781587012478017601562) (lf 286725)) (node (lf 53330676293661) (lf 131948912214040) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356162593) (lf 1144046260170129480) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025179297) (lf 114361021104176) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1138699) (lf 1026906486276390940) (lf 8191291208715307974694) (lf 1138699)) (node (lf 11879637157) (lf 139652607737884) (lf 11879637157) (lf 11879637157)) (node (lf 113812943986883) (lf 131956026048624) (lf 113812943986883) (lf 113812943986883)) (node (lf 15973761194) (lf 972858892499451912) (lf 15973761194) (lf 15973761194))) (node (node (lf 11879456905) (lf 119859652853771) (lf 972886384317087812) (lf 11879456905)) (node (lf 12819226795) (lf 8412616116499787612212) (lf 12819226795) (lf 12819226795)) (node (lf 121509793800333) (lf 12349177868) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203706269886) (lf 972870987395973132) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 120407194837147) (lf 123154362990688) (lf 120407194837147) (lf 120407194837147)) (node (lf 101717107859607) (lf 900825486644019264) (lf 101717107859607) (lf 101717107859607)) (node (lf 22817710100) (lf 1103472079396962336) (lf 22817710100) (lf 22817710100)) (node (lf 3506477) (lf 7305631311597431685142) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1597575) (lf 3424633) (lf 7305766425083811184672) (lf 1597575)) (node (lf 8265006124671624773776) (lf 139653278367768) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 869299194305118368) (lf 1144039663368699980) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15504007363) (lf 1769656) (lf 15504007363) (lf 15504007363))) (node (node (lf 95118293082253) (lf 1035922479140667403) (lf 8781541985277836836906) (lf 95118293082253)) (node (lf 1400875) (lf 810742498980167724) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 139653278531684) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911055) (lf 828753600028393480) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161207443) (lf 109960223457352) (lf 8781650087062056714310) (lf 14161207443)) (node (lf 16174686383) (lf 1035926877187522612) (lf 16174686383) (lf 16174686383)) (node (lf 7449731143) (lf 1103478675661520916) (lf 7449731143) (lf 7449731143)) (node (lf 3260681) (lf 8191264172823892541452) (lf 3260681) (lf 3260681))) (node (node (lf 1279039888305586188) (lf 126451891093515) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12819341467) (lf 1026940574693621824) (lf 12819341467) (lf 12819341467)) (node (lf 121510733373595) (lf 1103512761327796256) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277119) (lf 972870988067061782) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483200005) (lf 98965106622488) (lf 972870989006585892) (lf 2483200005)) (node (lf 55528894341157) (lf 8486313007608072929308) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235375299) (lf 123153356161108) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 108864805060676) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81605370723245044590002182) (lf 119858848129076) (lf 7674755358550294872112) (lf 81605370723245044590002182)) (node (lf 11068262641749675245580) (lf 1035922479141011500) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 972891882211819656) (lf 1103458883646619656) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 132507124760752) (lf 972885280778911752) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 99516339626131) (lf 14630838356) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170899) (lf 1144039661758087220) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192781) (lf 1103472078725873686) (lf 62128917192781) (lf 62128917192781)) (node (lf 3162391) (lf 828752501322055700) (lf 3162391) (lf 3162391))) (node (node (lf 8117288054694580748428) (lf 1035913683047514136) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1548445) (lf 1080969471739166784) (lf 1548445) (lf 1548445)) (node (lf 1008927827197264028) (lf 96768163708966) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3195211) (lf 7453376400973216923670) (lf 3195211) (lf 3195211)))) (node (node (node (lf 581639) (lf 9060679704) (lf 7674638259462424887334) (lf 581639)) (node (lf 8412526040113556504708) (lf 1144024266984456220) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311429) (lf 1080989262411497558) (lf 125907840311429) (lf 125907840311429)) (node (lf 6913040457) (lf 134704671621200) (lf 6913040457) (lf 6913040457))) (node (node (lf 1187857) (lf 139650056749067) (lf 118760813297738) (lf 1187857)) (node (lf 1433647) (lf 7379517383576880857140) (lf 1433647) (lf 1433647)) (node (lf 44535388921925) (lf 1103496267042521096) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114783975) (lf 7674521151578461880332) (lf 17114783975) (lf 17114783975))) (node (node (lf 100065692762246) (lf 131950455947350) (lf 100065692762246) (lf 100065692762246)) (node (lf 101716973625493) (lf 100063611879478) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085556881) (lf 134704671146006) (lf 123709085556881) (lf 123709085556881)) (node (lf 3490077) (lf 7674728321559367811092) (lf 3490077) (lf 3490077))) (node (node (lf 10805829787) (lf 139650056749080) (lf 10805829787) (lf 10805829787)) (node (lf 12953575583) (lf 1026940575230492744) (lf 12953575583) (lf 12953575583)) (node (lf 1008928926708908190) (lf 104465013653546) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3490133) (lf 7305658335394219212826) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 286739) (lf 3178857) (lf 7305658338692754096160) (lf 286739)) (node (lf 87046200935750735069642768) (lf 8053768216) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 175926222913568) (lf 112158239785036) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709890896033) (lf 1103512762401538096) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 614411) (lf 85770967646236) (lf 972874287944171562) (lf 614411)) (node (lf 11879637129) (lf 1144037461124186140) (lf 11879637129) (lf 11879637129)) (node (lf 8486430125394151096454) (lf 8855464099248444571744) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 6493929528659879837704) (lf 1957999) (lf 1957999))) (node (node (lf 14027202705) (lf 1035933474257109003) (lf 972891881875308612) (lf 14027202705)) (node (lf 16040583343) (lf 8412634130898297126964) (lf 16040583343) (lf 16040583343)) (node (lf 990906280989769868) (lf 1103490769752735756) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 3195139) (lf 909828289194442764) (lf 3195139) (lf 3195139))) (node (node (lf 120407194820755) (lf 1035953265466703883) (lf 120407194820755) (lf 120407194820755)) (node (lf 7010591510958326464662) (lf 8855355995265201438784) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232641372183) (lf 96767761055776) (lf 52232641372183) (lf 52232641372183)) (node (lf 3309873) (lf 6493992586751244533782) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335443) (lf 3539321) (lf 972885282389524512) (lf 1335443)) (node (lf 2617548835) (lf 131949449314328) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 1080976068808933452) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 15973417070) (lf 1876069) (lf 1876069))) (node (node (lf 112710479093893) (lf 819754097288069172) (lf 891813893100847152) (lf 112710479093893)) (node (lf 11745468587) (lf 8855301941074556616748) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125765) (lf 139654083838064) (lf 119310502125765) (lf 119310502125765)) (node (lf 140203773452495) (lf 8191102041038283653128) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1220629) (lf 139651399639112) (lf 999917878088810570) (lf 1220629)) (node (lf 16174686381) (lf 1035947773143072820) (lf 16174686381) (lf 16174686381)) (node (lf 14966989007) (lf 1103486372243030036) (lf 14966989007) (lf 14966989007)) (node (lf 3195149) (lf 6493929535256949604372) (lf 3195149) (lf 3195149))) (node (node (lf 121506840682651) (lf 139653412601867) (lf 121506840682651) (lf 121506840682651)) (node (lf 12819259563) (lf 139652608032832) (lf 12819259563) (lf 12819259563)) (node (lf 120410684874907) (lf 96768029491236) (lf 120410684874907) (lf 120410684874907)) (node (lf 3408193) (lf 972874286601994262) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074084997) (lf 109960223064088) (lf 7305766427282834440228) (lf 11074084997)) (node (lf 12148056227) (lf 8412535038512355262492) (lf 12148056227) (lf 12148056227)) (node (lf 46734412161093) (lf 125352379449428) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805726941383) (lf 14497120324) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1433745) (lf 1026919677798285323) (lf 909831590682116158) (lf 1433745)) (node (lf 1351106279510409228) (lf 119858311135276) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1486229663507824650) (lf 1103469878763061256) (lf 1486229663507824650) (lf 1486229663507824650)) (node (lf 2007267) (lf 8191246156226359771144) (lf 2007267) (lf 2007267))) (node (node (lf 98966516703378) (lf 126452897726548) (lf 98966516703378) (lf 98966516703378)) (node (lf 1466531) (lf 1080962874669400116) (lf 1466531) (lf 1466531)) (node (lf 101553901350691461298487312) (lf 93468555034646) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3326231) (lf 828755799856988180) (lf 3326231) (lf 3326231))) (node (node (lf 8117414157133615890572) (lf 810742494416699416) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12685058221) (lf 8486421118188385828936) (lf 12685058221) (lf 12685058221)) (node (lf 12913153249393488019486) (lf 1103489671985922086) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3457357) (lf 8781541974282720559126) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1630343) (lf 810733703893778460) (lf 999900283486847014) (lf 1630343)) (node (lf 56628540203047) (lf 1144026466007744540) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026930679425286276) (lf 131949449314390) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8121098341) (lf 134705074339934) (lf 8121098341) (lf 8121098341))) (node (node (lf 5435957261) (lf 100064618528822) (lf 122060287705182) (lf 5435957261)) (node (lf 7449485359) (lf 7379562419573154644020) (lf 7449485359) (lf 7449485359)) (node (lf 1495239061920104516) (lf 81373255860236) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3080313) (lf 7305604284502109274124) (lf 3080313) (lf 3080313))) (node (node (lf 13745439023113) (lf 125358956118027) (lf 13745439023113) (lf 13745439023113)) (node (lf 9002839869819446395028) (lf 8486529194683838267446) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 132505178546321) (lf 1103469879971020826) (lf 132505178546321) (lf 132505178546321)) (node (lf 3195173) (lf 972886381095862292) (lf 3195173) (lf 3195173))) (node (node (lf 10671579287) (lf 105561169854488) (lf 10671579287) (lf 10671579287)) (node (lf 140200686117047) (lf 139652608098376) (lf 140200686117047) (lf 140200686117047)) (node (lf 1144036915530023070) (lf 134704671309866) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3424599) (lf 972870988335497242) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1106053) (lf 3211631) (lf 7305676353091263610912) (lf 1106053)) (node (lf 123708011454623) (lf 17047437336) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691389105) (lf 1080983771027472460) (lf 106115691389105) (lf 106115691389105)) (node (lf 1013431976714698912) (lf 13154844740) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1663115) (lf 864785690750451723) (lf 7305766430581369323562) (lf 1663115)) (node (lf 12416491657) (lf 1144039660147474460) (lf 12416491657) (lf 12416491657)) (node (lf 1646665) (lf 1144040764222521440) (lf 1646665) (lf 1646665)) (node (lf 16175194343) (lf 972859992011096072) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812111379) (lf 139650862735424) (lf 972888583474593862) (lf 1812111379)) (node (lf 11215908654132681342992) (lf 1144026467618357300) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5436465227) (lf 134704671064076) (lf 5436465227) (lf 5436465227)) (node (lf 3350935) (lf 972881982512414732) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 125353654681700) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651826838) (lf 1008911876090396736) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15034163400) (lf 1103489671583268896) (lf 15034163400) (lf 15034163400)) (node (lf 3473717) (lf 7305658333195195957270) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1089541) (lf 3383707) (lf 972886381901168672) (lf 1089541)) (node (lf 11476967587) (lf 774704903452196892) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 125358956118100) (lf 13356277955) (lf 13356277955)) (node (lf 134155788370116) (lf 111063425695806) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 7526974222789667537028) (lf 900818890580885556) (lf 7674701315354766327856) (lf 7526974222789667537028)) (node (lf 11745452195) (lf 981894681472860204) (lf 11745452195) (lf 11745452195)) (node (lf 119310502125705) (lf 16443064362) (lf 119310502125705) (lf 119310502125705)) (node (lf 7584211025) (lf 891813890416492552) (lf 7584211025) (lf 7584211025))) (node (node (lf 46731190542357) (lf 119860458258443) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953460881) (lf 8412724202890844700724) (lf 12953460881) (lf 12953460881)) (node (lf 16040714443) (lf 108861583835156) (lf 16040714443) (lf 16040714443)) (node (lf 3162383) (lf 972859992816402452) (lf 3162383) (lf 3162383))) (node (node (lf 121506572230797) (lf 139654083960944) (lf 121506572230797) (lf 121506572230797)) (node (lf 104466222563498) (lf 1144037463540105280) (lf 104466222563498) (lf 104466222563498)) (node (lf 990912328639266970) (lf 1103490771363348516) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3547567) (lf 118759605059606) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 14630838296) (lf 972886382169604132) (lf 13221601413)) (node (lf 12148121765) (lf 8486367050803601473564) (lf 12148121765) (lf 12148121765)) (node (lf 97926681079912863791333380) (lf 139653412601940) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108016365720846534) (lf 134704671539270) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1695883) (lf 1080962875676033076) (lf 936856486981271620) (lf 1695883)) (node (lf 103915460059301) (lf 1026915281094344748) (lf 103915460059301) (lf 103915460059301)) (node (lf 120410282221763) (lf 1103478674856214536) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023635) (lf 1071975467697684488) (lf 2023635) (lf 2023635))) (node (node (lf 1237015) (lf 9060679764) (lf 1237015) (lf 1237015)) (node (lf 20669964308) (lf 8412580088802280210486) (lf 20669964308) (lf 20669964308)) (node (lf 132505178595533) (lf 12349259798) (lf 132505178595533) (lf 132505178595533)) (node (lf 3162395) (lf 855785094202769428) (lf 3162395) (lf 3162395))) (node (node (lf 4228128799) (lf 139649519812632) (lf 4228128799) (lf 4228128799)) (node (lf 35738356211759) (lf 1026930672914825288) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025195727) (lf 134704671277094) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244369) (lf 8781559988681230073878) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79791760533807327459983364) (lf 918820090991050763) (lf 972885282792177702) (lf 79791760533807327459983364)) (node (lf 10847144912193109417990) (lf 1080949679992766492) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 47834058006599) (lf 139653010899040) (lf 47834058006599) (lf 47834058006599)) (node (lf 1621357445350457416) (lf 972854494452875272) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 3288604689) (lf 1035927978913873974) (lf 7674737351848366751806) (lf 3288604689)) (node (lf 4228243495) (lf 8855301945472603127860) (lf 4228243495) (lf 4228243495)) (node (lf 114912724082885) (lf 87970325725196) (lf 114912724082885) (lf 114912724082885)) (node (lf 16376365244) (lf 7305631306099873546252) (lf 16376365244) (lf 16376365244))) (node (node (lf 1261025489527685128) (lf 126458468065382) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 34638307581975) (lf 1080963974181027894) (lf 34638307581975) (lf 34638307581975)) (node (lf 8855378520966094717072) (lf 12349292570) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3309863) (lf 972888580119150612) (lf 3309863) (lf 3309863))) (node (node (lf 14966579351) (lf 139651399090200) (lf 14966579351) (lf 14966579351)) (node (lf 12819292319) (lf 8486529204579442917448) (lf 12819292319) (lf 12819292319)) (node (lf 193520556818464) (lf 12349472816) (lf 193520556818464) (lf 193520556818464)) (node (lf 3244383) (lf 7305793443383040573466) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 909828290536620064) (lf 1597573)) (node (lf 123708011454609) (lf 139653009899544) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115557171361) (lf 1144037464345411660) (lf 106115557171361) (lf 106115557171361)) (node (lf 1876195) (lf 13557497930) (lf 1876195) (lf 1876195))) (node (node (lf 81000833945388945089052676) (lf 119858310512651) (lf 972885283060613162) (lf 81000833945388945089052676)) (node (lf 96768164659336) (lf 1080949680529866780) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436416071) (lf 1035953266674679908) (lf 5436416071) (lf 5436416071)) (node (lf 140203907735783) (lf 7231844327605877866504) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12013707411) (lf 119860190339144) (lf 8191291226307494019142) (lf 12013707411)) (node (lf 11879702701) (lf 1035926877187506228) (lf 11879702701) (lf 11879702701)) (node (lf 5302214727) (lf 87970862596116) (lf 5302214727) (lf 5302214727)) (node (lf 3547567) (lf 7674737324360576057356) (lf 3547567) (lf 3547567))) (node (node (lf 18143888187405) (lf 1080990361923141639) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526455) (lf 105561170018368) (lf 12953526455) (lf 12953526455)) (node (lf 15034163400) (lf 1103496268653133856) (lf 15034163400) (lf 15034163400)) (node (lf 3424567) (lf 8781397859094644441110) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630585349) (lf 9060384779) (lf 972888580924456992) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 774704905868115996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 17047437396) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 14497071166) (lf 1892455) (lf 1892455))) (node (node (lf 647185) (lf 98965106884660) (lf 7453376415266868084784) (lf 647185)) (node (lf 26941055131685) (lf 918828890037256236) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311039013001) (lf 16443277380) (lf 119311039013001) (lf 119311039013001)) (node (lf 1657386792661942320) (lf 1071957875511640072) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 46732801187861) (lf 112158239719435) (lf 46732801187861) (lf 46732801187861)) (node (lf 8855301943827497320592) (lf 1144037462734798900) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1712209) (lf 1103512760522489876) (lf 1712209) (lf 1712209)) (node (lf 3293455) (lf 828750302298767380) (lf 3293455) (lf 3293455))) (node (node (lf 103914654638221) (lf 774704900767711256) (lf 103914654638221) (lf 103914654638221)) (node (lf 104465551409306) (lf 1144039662563393600) (lf 104465551409306) (lf 104465551409306)) (node (lf 14832853149) (lf 134704671260708) (lf 14832853149) (lf 14832853149)) (node (lf 3227975) (lf 7305793441184017317910) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 125351036649483) (lf 972891879727824932) (lf 1105927)) (node (lf 15369412773) (lf 7527172387765978988572) (lf 15369412773) (lf 15369412773)) (node (lf 125907840311491) (lf 126458467762262) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108016365720617126) (lf 1103496271471706186) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1433759) (lf 98964099989515) (lf 118760544862278) (lf 1433759)) (node (lf 846773498580123812) (lf 1144040760732860460) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698537163) (lf 1103489669972656136) (lf 14698537163) (lf 14698537163)) (node (lf 1728691) (lf 6051207673089068548108) (lf 1728691) (lf 1728691))) (node (node (lf 84023517438318590189256710) (lf 14630838358) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101716973740181) (lf 900819989085880374) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085556937) (lf 1103490770423824406) (lf 123709085556937) (lf 123709085556937)) (node (lf 3326235) (lf 936849887495585812) (lf 3326235) (lf 3326235))) (node (node (lf 6375596059) (lf 1026919677798285336) (lf 6375596059) (lf 6375596059)) (node (lf 1432179870104141854) (lf 139651399188552) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 140202833862815) (lf 130853024677926) (lf 140202833862815) (lf 140202833862815)) (node (lf 3375445) (lf 1071975468637208598) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9731907717) (lf 85770967367708) (lf 8191246172719034187814) (lf 9731907717)) (node (lf 12282355879) (lf 85769960734748) (lf 12282355879) (lf 12282355879)) (node (lf 98530627489893313900199942) (lf 139653279334500) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040878251) (lf 6493920521460625080328) (lf 16040878251) (lf 16040878251))) (node (node (lf 10805715085) (lf 139650191646774) (lf 972888582937722942) (lf 10805715085)) (node (lf 11879702695) (lf 900818887158333492) (lf 11879702695) (lf 11879702695)) (node (lf 112713566560397) (lf 1103475376589717516) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773386943) (lf 7305658327697637818380) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10404098780955983101962) (lf 17047437447) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 101717107957911) (lf 981894682815037504) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698569923) (lf 114359544709146) (lf 14698569923) (lf 14698569923)) (node (lf 3309867) (lf 7305604289999667413014) (lf 3309867) (lf 3309867))) (node (node (lf 53328528793629) (lf 139651667558424) (lf 53328528793629) (lf 53328528793629)) (node (lf 140200551833775) (lf 8855473093253559795784) (lf 140200551833775) (lf 140200551833775)) (node (lf 123710025212121) (lf 108863462883376) (lf 123710025212121) (lf 123710025212121)) (node (lf 3375457) (lf 7674737332057157451802) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 548869) (lf 3457381) (lf 1071975468905644058) (lf 548869)) (node (lf 35736342700049) (lf 8053751832) (lf 35736342700049) (lf 35736342700049)) (node (lf 175926223028272) (lf 139651399483464) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025113761) (lf 134704671359024) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 106507) (lf 1035913685262712860) (lf 1071975469710950438) (lf 106507)) (node (lf 12416508069) (lf 8412724189696705167388) (lf 12416508069) (lf 12416508069)) (node (lf 127007083520195) (lf 139654084640880) (lf 127007083520195) (lf 127007083520195)) (node (lf 15973564586) (lf 8191020976244990836744) (lf 15973564586) (lf 15973564586))) (node (node (lf 14026940553) (lf 1026926277217255488) (lf 8191246189211708604484) (lf 14026940553)) (node (lf 16040452267) (lf 8486403092794760036404) (lf 16040452267) (lf 16040452267)) (node (lf 990906280989769924) (lf 1103486371706159116) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1148553160883421374) (lf 972874285930905612) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10537361555) (lf 123153356161035) (lf 10537361555) (lf 10537361555)) (node (lf 135802102669463) (lf 1144024269400375360) (lf 135802102669463) (lf 135802102669463)) (node (lf 186922681532436) (lf 1103473178908606496) (lf 186922681532436) (lf 186922681532436)) (node (lf 3178801) (lf 972865490508840982) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1204363) (lf 3449251) (lf 972881983854592032) (lf 1204363)) (node (lf 1008911880453079184) (lf 1080990361923141656) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 869299194305052832) (lf 8855473095452583051340) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15504007331) (lf 134705074077790) (lf 15504007331) (lf 15504007331))) (node (node (lf 112710479126669) (lf 94567060668460) (lf 972888581595545642) (lf 112710479126669)) (node (lf 10994466657705893576714) (lf 1144013272941756460) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 4899512329) (lf 1080990362460094566) (lf 4899512329) (lf 4899512329)) (node (lf 16040911023) (lf 7305658325498614562824) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013756563) (lf 139651399090183) (lf 972891882277961802) (lf 12013756563)) (node (lf 132504104607919) (lf 1080962874132316212) (lf 132504104607919) (lf 132504104607919)) (node (lf 7449862223) (lf 96766955749396) (lf 7449862223) (lf 7449862223)) (node (lf 3293449) (lf 1071975467966119948) (lf 3293449) (lf 3293449))) (node (node (lf 88521223397525) (lf 126453166309478) (lf 88521223397525) (lf 88521223397525)) (node (lf 12685041835) (lf 1035947773948379200) (lf 12685041835) (lf 12685041835)) (node (lf 122610245066955) (lf 1103473179177041956) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309887) (lf 7305703369191469744150) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630683653) (lf 98965375057944) (lf 972874287541518372) (lf 4630683653)) (node (lf 55528894275589) (lf 8855247889082935050268) (lf 55528894275589) (lf 55528894275589)) (node (lf 8338874188302428700867) (lf 139653009899604) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526599) (lf 1103496271069052996) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187979) (lf 119858847449099) (lf 972888581998198832) (lf 1187979)) (node (lf 1351106279510458404) (lf 1026940573351444524) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 972891882211803272) (lf 1103463281693196296) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 132507124760752) (lf 8191237149027105013768) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 99516339626117) (lf 14630420491) (lf 99516339626117) (lf 99516339626117)) (node (lf 1499315) (lf 8855473082258443518004) (lf 1499315) (lf 1499315)) (node (lf 62128917192777) (lf 1103473178237517846) (lf 62128917192777) (lf 62128917192777)) (node (lf 3227927) (lf 7305658332095684329492) (lf 3227927) (lf 3227927))) (node (node (lf 8117414157133615939732) (lf 1080949679992307736) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12953559221) (lf 139650862612544) (lf 12953559221) (lf 12953559221)) (node (lf 1826911) (lf 12349390886) (lf 1826911) (lf 1826911)) (node (lf 3342667) (lf 7674737329858134196246) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1122439) (lf 8053260299) (lf 891813892429758502) (lf 1122439)) (node (lf 1368103) (lf 8486421093999130017820) (lf 1368103) (lf 1368103)) (node (lf 1026932878649893058) (lf 125352379449430) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8121098343) (lf 14497218640) (lf 8121098343) (lf 8121098343))) (node (node (lf 1140957193) (lf 139650057461812) (lf 1071967774337515594) (lf 1140957193)) (node (lf 3288719403) (lf 8412535051706494795828) (lf 3288719403) (lf 3288719403)) (node (lf 44535388921869) (lf 134704671031304) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114783927) (lf 972859992279531532) (lf 17114783927) (lf 17114783927))) (node (node (lf 100066162565254) (lf 9060679766) (lf 100066162565254) (lf 100066162565254)) (node (lf 103915996881045) (lf 1026940574022533174) (lf 103915996881045) (lf 103915996881045)) (node (lf 132505178579089) (lf 14496743446) (lf 132505178579089) (lf 132505178579089)) (node (lf 3178785) (lf 972885281584218132) (lf 3178785) (lf 3178785))) (node (node (lf 10805829783) (lf 900825483422728216) (lf 10805829783) (lf 10805829783)) (node (lf 17114341567) (lf 1035947774485250120) (lf 17114341567) (lf 17114341567)) (node (lf 1144037465621479582) (lf 1103490771766001706) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3539285) (lf 7674593216869081333786) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 548883) (lf 3228009) (lf 7674593220167616217120) (lf 548883)) (node (lf 87046201075363972919820304) (lf 125358956118040) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691421881) (lf 139651667624012) (lf 106115691421881) (lf 106115691421881)) (node (lf 123709622460577) (lf 130853695766576) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1155211) (lf 85769960259595) (lf 891813892698193962) (lf 1155211)) (node (lf 12416508041) (lf 8486529180390187106332) (lf 12416508041) (lf 12416508041)) (node (lf 1035937878814244998) (lf 1026943868396666976) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13503521126143398363182) (lf 828744803935240200) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 7674638256168252833928) (lf 1080969472745799744) (lf 8191291225207982391364) (lf 7674638256168252833928)) (node (lf 1450033) (lf 8486421107193269551156) (lf 1450033) (lf 1450033)) (node (lf 990904631520952460) (lf 108861046964236) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3227907) (lf 936849886958714892) (lf 3227907) (lf 3227907))) (node (node (lf 14698143899) (lf 1080989262411497479) (lf 14698143899) (lf 14698143899)) (node (lf 9076653869361651925158) (lf 918839885153534016) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 188022797295686) (lf 134702523744288) (lf 188022797295686) (lf 188022797295686)) (node (lf 3375413) (lf 7305649325995941199894) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597587) (lf 3187075) (lf 8191237162221244547104) (lf 1597587)) (node (lf 2885984291) (lf 139654083772440) (lf 2885984291) (lf 2885984291)) (node (lf 4765294659) (lf 139651667918924) (lf 4765294659) (lf 4765294659)) (node (lf 6778560549) (lf 1103489673596534846) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552835717) (lf 864790093561856052) (lf 909828291610361904) (lf 112711552835717)) (node (lf 11611234467) (lf 864785694508711980) (lf 11611234467) (lf 11611234467)) (node (lf 110514274869385) (lf 16442785800) (lf 110514274869385) (lf 110514274869385)) (node (lf 140203773452463) (lf 972870987127537672) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46730922074131) (lf 112159246417996) (lf 1071975472126869578) (lf 46730922074131)) (node (lf 106114751766673) (lf 1080983769416859700) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040730831) (lf 1103489670777962516) (lf 16040730831) (lf 16040730831)) (node (lf 3244301) (lf 828744804740546580) (lf 3244301) (lf 3244301))) (node (node (lf 86322065875085) (lf 131949449314311) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819259547) (lf 8412724209487914467392) (lf 12819259547) (lf 12819259547)) (node (lf 999920078253867210) (lf 12349374500) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3440961) (lf 882806692101259286) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221568645) (lf 9060384792) (lf 972881984123027492) (lf 13221568645)) (node (lf 15369281699) (lf 8855256896282189807644) (lf 15369281699) (lf 15369281699)) (node (lf 55530505183301) (lf 139653278367828) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805726941351) (lf 1103503967650562116) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695889) (lf 1026919680415924276) (lf 118760007991358) (lf 1695889)) (node (lf 97318390292645) (lf 8486511174787770613804) (lf 97318390292645) (lf 97318390292645)) (node (lf 1486230763019452426) (lf 87970057289736) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2007251) (lf 972888579313844232) (lf 2007251) (lf 2007251))) (node (node (lf 98966046916740) (lf 126450682986507) (lf 98966046916740) (lf 98966046916740)) (node (lf 1466515) (lf 1144046258827952180) (lf 1466515) (lf 1466515)) (node (lf 101553901350691461298454544) (lf 1103478675795738646) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3408153) (lf 972870987932844052) (lf 3408153) (lf 3408153))) (node (node (lf 1302559) (lf 94563637493784) (lf 1302559) (lf 1302559)) (node (lf 12685058205) (lf 918844283200045128) (lf 12685058205) (lf 12685058205)) (node (lf 1576312652513787934) (lf 1103490771497566246) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3490125) (lf 7674755344256643710998) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1122313) (lf 810733704162213916) (lf 1071957877524906022) (lf 1122313)) (node (lf 10846928735012479320070) (lf 119857237098524) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1026932878448541828) (lf 1026943874973335648) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584129097) (lf 14899937374) (lf 7584129097) (lf 7584129097))) (node (node (lf 2214731785) (lf 119858982346806) (lf 130856380727406) (lf 2214731785)) (node (lf 3154468903) (lf 981890283963154484) (lf 3154468903) (lf 3154468903)) (node (lf 1495239061920104460) (lf 1103464381473275916) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2007261) (lf 7674539165976971395084) (lf 2007261) (lf 2007261))) (node (node (lf 18143619768329) (lf 125358956437604) (lf 18143619768329) (lf 18143619768329)) (node (lf 9002857884217955877012) (lf 8855464076158700388406) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 132506252353681) (lf 1103475377529241626) (lf 132506252353681) (lf 132506252353681)) (node (lf 3162407) (lf 8191246162823429537812) (lf 3162407) (lf 3162407))) (node (node (lf 12819095707) (lf 139650862153752) (lf 12819095707) (lf 12819095707)) (node (lf 140200686117039) (lf 8855446071655795523656) (lf 140200686117039) (lf 140200686117039)) (node (lf 1843297) (lf 14496907306) (lf 1843297) (lf 1843297)) (node (lf 3490135) (lf 7305703371390492999706) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 972870988738150432) (lf 1138821)) (node (lf 106113677893777) (lf 1026943867054456856) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691389089) (lf 119860458618956) (lf 106115691389089) (lf 106115691389089)) (node (lf 1013431976446263456) (lf 134703463465030) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1155085) (lf 918828887084204043) (lf 7674701312056231444522) (lf 1155085)) (node (lf 12416589961) (lf 8855473069064303984668) (lf 12416589961) (lf 12416589961)) (node (lf 44535120453701) (lf 1080987063925211232) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114734831) (lf 972862191034384392) (lf 17114734831) (lf 17114734831))) (node (node (lf 1812127763) (lf 109960223162440) (lf 8191264204709729747014) (lf 1812127763)) (node (lf 11216124826914795126800) (lf 119858847711284) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5436465223) (lf 14496661516) (lf 5436465223) (lf 5436465223)) (node (lf 3449251) (lf 7305793435686459179020) (lf 3449251) (lf 3449251))) (node (node (lf 18143888236565) (lf 139653278367751) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076653868811560468630) (lf 1026926274868314176) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15034163400) (lf 1103490771094913056) (lf 15034163400) (lf 15034163400)) (node (lf 3506485) (lf 7674593214670058078230) (lf 3506485) (lf 3506485)))) (node (node (node (lf 872488965) (lf 9059893259) (lf 8191246169420499304480) (lf 872488965)) (node (lf 12013838499) (lf 8412490002516081475612) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 126458467762260) (lf 13624713411) (lf 13624713411)) (node (lf 134155788370084) (lf 1103496270666399806) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 7527046280383705464964) (lf 918833289090400308) (lf 972881984928333872) (lf 7527046280383705464964)) (node (lf 1433771) (lf 8486403088396713525292) (lf 1433771) (lf 1433771)) (node (lf 119311039013061) (lf 16443113520) (lf 119311039013061) (lf 119311039013061)) (node (lf 7584210993) (lf 936849886690279432) (lf 7584210993) (lf 7584210993))) (node (node (lf 29138736029701) (lf 1026932871938015243) (lf 29138736029701) (lf 29138736029701)) (node (lf 16174817457) (lf 8486511179185817124916) (lf 16174817457) (lf 16174817457)) (node (lf 14966972615) (lf 1103496267847827476) (lf 14966972615) (lf 14966972615)) (node (lf 3211535) (lf 828747003763834900) (lf 3211535) (lf 3211535))) (node (node (lf 88521223348365) (lf 17046757496) (lf 88521223348365) (lf 88521223348365)) (node (lf 104466222563482) (lf 8486529200181396406336) (lf 104466222563482) (lf 104466222563482)) (node (lf 999919527894007962) (lf 1103492970386636836) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195205) (lf 999900282413105174) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074183301) (lf 14629928971) (lf 8191246171619522560036) (lf 11074183301)) (node (lf 11611185285) (lf 8855301932278463594524) (lf 11611185285) (lf 11611185285)) (node (lf 97926681115941660810297348) (lf 131949449314388) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1108016365720846502) (lf 14497136710) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1302663) (lf 1080962874132037643) (lf 118760410644548) (lf 1302663)) (node (lf 95119232770189) (lf 1144039661221216300) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980291) (lf 134702523547656) (lf 13758980291) (lf 13758980291)) (node (lf 2023603) (lf 828743704692031500) (lf 2023603) (lf 2023603))) (node (node (lf 47830433718291) (lf 8053751819) (lf 47830433718291) (lf 47830433718291)) (node (lf 169328347742228) (lf 8855301946572114755638) (lf 169328347742228) (lf 169328347742228)) (node (lf 123709085573321) (lf 1103486372377247766) (lf 123709085573321) (lf 123709085573321)) (node (lf 3195163) (lf 882806691967041556) (lf 3195163) (lf 3195163))) (node (node (lf 6375612447) (lf 900818886352863256) (lf 6375612447) (lf 6375612447)) (node (lf 35738356211743) (lf 1035937872303784008) (lf 35738356211743) (lf 35738356211743)) (node (lf 140202833862875) (lf 14496874534) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260753) (lf 972891878788300822) (lf 3260753) (lf 3260753)))) (node (node (node (lf 9740205138888510980100) (lf 85770967351324) (lf 7453376409769309945894) (lf 9740205138888510980100)) (node (lf 88859811120685952352403462) (lf 85769960718364) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630687899719) (lf 1035953273251348580) (lf 56630687899719) (lf 56630687899719)) (node (lf 1621361844068073544) (lf 8190984947447971807240) (lf 1621361844068073544) (lf 1621361844068073544))) (node (node (lf 5436088337) (lf 1080963975187660854) (lf 972886383914434622) (lf 5436088337)) (node (lf 7449468967) (lf 864790092555223092) (lf 7449468967) (lf 7449468967)) (node (lf 121510062301387) (lf 1103472078054785036) (lf 121510062301387) (lf 121510062301387)) (node (lf 140204310388959) (lf 7674566187574735667212) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1261025489527668744) (lf 131956025982987) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 170428463505446) (lf 7527172407557188288576) (lf 170428463505446) (lf 170428463505446)) (node (lf 8855446076609906966672) (lf 1103490770692259866) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3162411) (lf 972891878654083092) (lf 3162411) (lf 3162411))) (node (node (lf 14966841503) (lf 1026932871938015256) (lf 14966841503) (lf 14966841503)) (node (lf 17114325175) (lf 8855464086054305038408) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457250336) (lf 1103486374122078256) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3293535) (lf 7674728324857902694426) (lf 3293535) (lf 3293535))))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 118759605141536) (lf 1138823)) (node (lf 864779649745649808) (lf 1035953265466703896) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115557105825) (lf 8486529206778466173004) (lf 106115557105825) (lf 106115557105825)) (node (lf 15369789635) (lf 134704134553680) (lf 15369789635) (lf 15369789635))) (node (node (lf 81000834017446539126980612) (lf 1008900880973791243) (lf 7453376411968333201450) (lf 81000834017446539126980612)) (node (lf 101166211170440) (lf 1144046257217339420) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535120453641) (lf 1144040764490956900) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203907735759) (lf 7305631303900850290696) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14161191059) (lf 1026930675263766600) (lf 8781587036667273412678) (lf 14161191059)) (node (lf 106114751783085) (lf 1080962874132299828) (lf 106114751783085) (lf 106114751783085)) (node (lf 6375989323) (lf 1103472078591655956) (lf 6375989323) (lf 6375989323)) (node (lf 3178761) (lf 972886380558991372) (lf 3178761) (lf 3178761))) (node (node (lf 1279039888305635348) (lf 1080990363466727526) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953526453) (lf 139650862317632) (lf 12953526453) (lf 12953526453)) (node (lf 15034163400) (lf 134704671227936) (lf 15034163400) (lf 15034163400)) (node (lf 3522871) (lf 6494019608349008805910) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1409392645) (lf 9060679691) (lf 972891879459389472) (lf 1409392645)) (node (lf 1351717) (lf 1144008873821437980) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 1026943867054456916) (lf 14161600707) (lf 14161600707)) (node (lf 7449927751) (lf 1103503967247908926) (lf 7449927751) (lf 7449927751))) (node (node (lf 647175) (lf 98961684070411) (lf 7674737344151785357360) (lf 647175)) (node (lf 26941055131661) (lf 1008900880974118956) (lf 26941055131661) (lf 26941055131661)) (node (lf 972891882211819716) (lf 16443326538) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 132507191877809) (lf 972881982243979272) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 46732801122309) (lf 139651667558407) (lf 46732801122309) (lf 46732801122309)) (node (lf 12282405043) (lf 8486529193584326639668) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412365) (lf 1103466581167652886) (lf 53331750412365) (lf 53331750412365)) (node (lf 3326223) (lf 7231844334202947633172) (lf 3326223) (lf 3326223))) (node (node (lf 121506840682637) (lf 810733698323546136) (lf 121506840682637) (lf 121506840682637)) (node (lf 1581245) (lf 8855473088855513284672) (lf 1581245) (lf 1581245)) (node (lf 15101305037) (lf 14496858148) (lf 15101305037) (lf 15101305037)) (node (lf 3293511) (lf 7453367393773962166294) (lf 3293511) (lf 3293511)))) (node (node (node (lf 73735) (lf 126452897726488) (lf 1071975469576732708) (lf 73735)) (node (lf 15369281669) (lf 900805693153017884) (lf 15369281669) (lf 15369281669)) (node (lf 125907840344261) (lf 14630715478) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870067985174806694) (lf 134704671572042) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695903) (lf 98965375615028) (lf 999907981276201030) (lf 1695903)) (node (lf 846773498580123788) (lf 1080958476622889004) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14698504387) (lf 1103490769484300296) (lf 14698504387) (lf 14698504387)) (node (lf 1108019663920054450) (lf 6272568601973985820684) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 100615985488019) (lf 123154362794070) (lf 100615985488019) (lf 100615985488019)) (node (lf 99517816152213) (lf 918834387595395126) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178579145) (lf 1103492969447112726) (lf 132505178579145) (lf 132505178579145)) (node (lf 3391773) (lf 118759605043220) (lf 3391773) (lf 3391773))) (node (node (lf 4228112407) (lf 1035926877187244056) (lf 4228112407) (lf 4228112407)) (node (lf 1432179319744348190) (lf 1035937872303800392) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 140202699612367) (lf 1103478677137915946) (lf 140202699612367) (lf 140202699612367)) (node (lf 3391829) (lf 828750302701420570) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13490004101) (lf 119857236639755) (lf 8781541983078813581350) (lf 13490004101)) (node (lf 15503581351) (lf 1026940572277702684) (lf 15503581351) (lf 15503581351)) (node (lf 98531217785703672605851654) (lf 1080990369036763238) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040681643) (lf 828743704423596040) (lf 16040681643) (lf 16040681643))) (node (node (lf 11879456909) (lf 900825487650652224) (lf 972891881472655422) (lf 11879456909)) (node (lf 12819243183) (lf 900818887292551220) (lf 12819243183) (lf 12819243183)) (node (lf 121510062301381) (lf 1103478675124649996) (lf 121510062301381) (lf 121510062301381)) (node (lf 140204243271902) (lf 7453232280287582666764) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1270031589404983306) (lf 1026943867054456843) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 105015777091751) (lf 8265042170506912530496) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698569875) (lf 134704671178778) (lf 14698569875) (lf 14698569875)) (node (lf 3391789) (lf 6125039690877872898070) (lf 3391789) (lf 3391789))) (node (node (lf 35736342749209) (lf 14630420504) (lf 35736342749209) (lf 35736342749209)) (node (lf 140200551833759) (lf 1035937873511891016) (lf 140200551833759) (lf 140200551833759)) (node (lf 123710025212113) (lf 1103492971191943216) (lf 123710025212113) (lf 123710025212113)) (node (lf 3408225) (lf 8781541976481743814682) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p31728 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x76c17883d8a463017c0e880f102e200e40cb91e2a403018c90051b5822e01848da417b83a205ea8ecc1e923b1138604a84e08177023c05d40b7811e02da31bc6e10c6d0db6371836c86df1b8c1b7428380d60a0a246c06d091905a603481688107019c04140b5811e02d2059c08f016502e604780b882c701a40b146358dc218d231dc6e10c7518e6370863886d71b8c1b543718dc60dc21b4c6e306d10c0e0488302832702440c9448f80da123a248c06d092145b6371916ca2d310f48b45157809e455a11dc06b047548be18691dca3c7478c039522d83ce46be03491ae82f7022408a819702f548ae3148032a45304640b2c06902c9489e3ca8783903a1e0a8e7c0f1239d07161e482dc82cf01a40b3416180d2079c0b041c3838a1bcc0e1522585d603d42028314a44701a40f381668eef1ddc15452218c1e088a249c06d0925487e30281eb0bd545ce8b985eaa43b1a5c38247a78ff21e9a8d1c2f500c6076c1ec87712345486e3798422a4330bd40ed91a307be1dc63b8881f0f45485e36a87028007077c00147c78f521f1a3aac82f0ea9485604380eb0586010404d5213822605ac0ad5211805e11ba907c06b03ce0e140b0520d83ce038a8a1c04f2285197e29b865e8e7718bc64d427180c609c2062c73b0189482e086852b01c54826086852d01c5481e19180e2a40b0c9407152038f721c7a3ddc7570f7546ee8dd80c4a4030bbc8d151fb8f761f1641887c48f7b024c17d80e28e6b017c0628735105e1c7c03b800523490cce19980e28e73031439a8739105e207c38f87bd23f611f28ffc06b05fa038a8fec4a50a9147ee0038076a3f30dd400147798e461de28fbc05f093e11fa388c0f10a46190c38847d18fa2152a8fac0ff0d9147ce0628735105e1c7c03b47118942017c38851f18e6a03128d2d1a504e147b602f91eca3df1c8c3c5407b82de03bc02f807aa3db00ec03951eb82de03bc1748002a35b017c8cf4775880a0c623a5c5f10a9d000e02f80030ff21dd4137800d000a46b2001c05f0e4e1d2c00151bba37609d23d2c8170f4946c600980c523621c328f4c11923b51f063d487c08e6f1cdc06251e786021b028f2d1e10819478e8e9820a8efb1c8c39742a781160a9a399c7db0f521cca398c77d0ff21cc28e6c08f01fe0b648e651e1904a1eba38dc71b0fc945e62bd85f4904b209c412473d8e7a03123efc8330fbd1dde3bb91790629477e2b186c4903710ac07e881aa3bb14bc071476f81f61dba8edc06903e60e040b051d9882e040c10f51d7905e1dda8eac81f0ee1474e3b48723903e1c8a8e7c063239d4746085860f044d45c60259170a39f00e4039472d90621cb28d0d1a1062d473602980b2a37746ec3b851c380c6470a8dcc0eb05860c5a3b7c08f009202ca39fca39148a091454747158092012c0e547138f82031438a873e8e171dbc3ba870b0e261c7c3df91b8a3971ce40624711818a1cd439c870b0e221c7c3de91b9a37201da8e4c81f0f79471e0f980690702059a8e2c7750ff21efa8e1c23104e1120e219858d09054706071802702c5000e039800302b546fe04d83150f131cb44188788a37b025429480e2a2df45bc0624747903e1d1a8ddc81f0e7145be39d916f02b51e36389878ca373001c23f481b811e06dc40d4745905e1d128dbc061007603bc0b7919f80e603148cf871e8eb7205c3ad51a9a3521dba8dac1d902b546ce417876e8eaf20c43ab47b9905e1ee28d8c8310e6d1d9e3b3820ca35f04640b047498e92205c3b951ad82b601cc8d5c745235320bc38f474190621d028d3c7130ee946963ba80c50e261cf28d1c23104dd46860628787233f20bc39a481b80a202ca38cc7191035309e12e8c268f3f1a74380471d8e3a1e7a38dc71b1055467610185f4a337029c288479190661e428cbc6e3232d1c5e41287170f5e101a8ccc30f080d465e19f836aa32b200c38d87b1081120d610484088f571eac3cdc8350f35464e10284088f271e4c20487170f5d46462dd86f4a31f05641bc518d8ec21f8641387e08ea31c6c3a8518b8fba1fa641a87e8a3131d848c3c8270f250c9e19d832701c546160ac8590a2771b3489d518387961bd28c0c5bb09b2141a8bfc5f30af7209441388008ae315c4067857aa2fb00640178468846f08dc11a83baa2970f9c1db4c29887a452a613c6e3073e0f1c1b44c219842309c330866d1851309e6168663184d30866118c210cce307a8bdced1093a3b2a8bcc82f0f0d45de1e183ba8f4320bc3d0517587921bd28b9c0cf01be0882245c06d091545c60338103010545be40b8748a2db0f041a08368a2d7035406d8032847308dc11c86dea2d301b4298848aa2cf0d940a4516587862b7a8b1c1e7043d458629d80e2a2bf047c2c0515d8b7e14328adc1eb0bc9153628a854ca2b3079c11051578206019c25d80828fe720bc3f951558232052a8a9c5bf0a2108a606480d70449088e11480cb0445454606e8224a29f042419e514d86021ac28a5c0950a6213828a4c60d0de9451e2ff86f4a28b1b8c12e863aa28307ac11086010de9179e04a84372281178e2f380df0bc5450e03381070972020a8a0c4f50a521382129c26304a600ca89fc5c3227b0f4437a513b879644e62e186f4a26f16fc37a51358aae15ac07143038252064a11dc23b06060a0a899c313058d) (ReplayFast.packedGroup 6 0x4c2e10d8424997f16ec65f53098b7a062c2d8457b8bf615ec37653078c4200ca982c7e5260720ac3765301866e10aa97ec8230dd94bc6310861f0065478636a85ae86670c841994cb587861bd24d0c56f0c29260e35080e292e71bb44a7d1e10811243610c821301c5218618982c88f071e0c4c1890d12e6175c43085af0d9e1b5436c870312731a24444c3a30de921864d08939129e1e0c4c185d710c21c0c37f867f1111269609e81a2911302240458cb5131a35c2430c7831306175c04680870daa1b2c2d889a50dda208c3e487df09de161429e861510c21bd409a81ab111126863c189830bae268465fc4d90b5d268626c87831306175c2d986d50e061b3c4c6c3a50de924362dc897291a71b3434148a585661a123c1c5ef011226844b98cbf121a1e0c37a89a50ec24bbc444818b0b3235fa3c1c08701164bc41e183c10ec622944698783059608fc122898d25d7187431b4cbf934225cc975808d077e0f9c37a87030da2452c2d58cbea5f70acc1da49a193424bec44449a1a5fa243497787630f9a25cc04680870b7624e497c84ef134214f497fc6970d814bf69758089011a0f9c38189730b4616846bd52fb8b7a25ca97cc08d010e4bd297bc32908451d864128760a5eb151427752f38df60eda977c089010e4bb2975c9a50d96022404392eb121a1bb4411875f12e64bc437a85bd25dd4bc60448087078a4bbe44492ed840a0682975c9a50dae25cc1df914b031622244a786ed10461f7c2c2813510c1209641286eca5d314b42b780e2a34f018c3df91c9234e472c0048270a5cf023c07e80e2a5cb16ec2da52e3886a12b424552e180aa02d2949c10b25254b7e21984a1240711fc9018076a5bb00f407884a700ed4b6e3118682a5b317040e652d7807a126c23f920300e94b5602480b4a5a702442ed85d701c600840c952d1880a07548f152cf8e3e01da966c4b102ca4af493352cb83e6058a964c03b00ed4b1e93986b0a45718ac91551298a5a17aa889d1290a32148c8895129a252145c88b52c5805e047408f84932587191c32686de8ef70bbc11882a90ef61e941ee527d896249f2960c2ff06794afe0f4821ea57b0df41c38441888210fc36f52bb879e0da295cc5bf0a0d4ade8d482708e930dd408992010e92056a20fc41f0de906fe0df81bd0de94ad6295848ca56714b425e8578a5631a7c37f52af845a47b48d4826e8903120413952ad867e0da2955c4b501054aa603481f301c54a9e3038226a4970bbc92552a588361bd2951c0570232459a950c1e70842087a3d5c7ab080d4a7e35486fea53b187431a529b8d2e1a1a947c401078a4a3a94cc37302c94836034920ca52f138c04e529585e6472a949c60704490036178875523ae4a4400682a8a523076c0be528f868e0eea946c3e501c54a2e17f81f724114a260fb9160a50f052c0a9811d06d14a1635892838c461a22940c42f08f949fe34c80e2a45f07cc034922ea4fb058c017848aa4f747f4236527984e2004423f526d8a7649b293bc537092545861869160a4eb14dc24851c58c3a1a22240d1c509011d0e3a1872ea4e7188c32d5271a3a60832937c4350a6e122a896d12f0a4e44b2936c6fd24b91cc61608730a4c314ac930526b89d60272934c6431e35499e295848aa4cb0d4c3c887ad080d498e08081c10a0602d2930c4350915497e21a84688ecf1f0c3b347d18f861f4292ec30d0d61496e0168264a4b305141268032a4af1a2430e862b04c9495621a8492a49708c492547798ef20a9a929c1f302cd494603b91a92401493e3918076a49b14e421a848ca497475c15452498dc60e82923d149044d49162958492a48707cc8d752418ad21b2291fc55f0d9148f602980fd05b606f4059523b8dfa0c342005239805a048c1b58264a277117c89d8634872b045c0e883950e5548de3918072a46b07440cb803923c548ce0808501016d486621a846c8e630104117809b0e620a9a3bbc08b057a08bc3bb521382160882905c5bf044947f621d84390dbd47de0758041058620ca8f8c10b0ae547ae08c8162a36b05bc8da51bf892a16728ddc71f072b1d540be438d871a1b5c1ca51b784ea46968e2847e8eef0b9c3bb4833810e46fa418c063234920be03191ba8e230ba4388470b80ca1c2a413c1d3236d207e0319218903b03cc8fe474b8a321d2a3bac2eb0ee9120e28f84829033074c909481780da482a409c1d323d5204628b91f680ef017c03b407380be01ca03cc05f00f101d602f807484df018c137409f810e027a0bec08902f905fe044817e88ff019423f409b810e026a23ec06508f91206032848084e7018c139427780c609da13ac06304e90576030815c82b701840ad44cb811a132a266c08d09990276043809c901f151427642a981160aa2267c08d099d1fb641387ec8f3b209c3ce47c990661f223bfc8330efd1d7e419875e8027207c0094805903e203a3a1c81f0e851f0e41791f08e1320bc38447b5905e1f0a3d9c7b50f651e663da87988ea71ed43a94803900a200a3f7c8050fdd1f9640287e48f9f20143e74765900a1d923e6c81d0f99201e40e88068f531ea440947fb8f521fea3edc7a90fb51fe63fc88188f6f1fe4408476b902e1daa386c8310e191db641887b68e1f20c43b640138e1e004a386c70d00251c263848012a3c703bc02f91e287b3)) (q (ReplayFast.packedGroup 6 0x3f0c0b7902e9d0746fc7414eb389323aca741ce83094250d44c28f6f092a036c06b80c900da019ca0e85eb280215e48bd4e83a85214f40368067237e3a0aa14d435092a165424a8985288a3dbe33589809d0f009400a84689d073b2c740c4a92235197603680671d063a0432e84a91ed51976741943500da3dbc24a80db01ae03247b68603130a15e4335865d13013a0e25080671d0e1254a2a80671d0a180ca148e82a86b125403385ef288650d4a2ac5951d0950d62f79434a8a71264761545186ca4d32a1ad4432869513e30d8636a86b1254a1a944d81b60324a248572a897019c14e5449804200540a7814b0dc64ffaa1ad43500ce46fc7684827811a209aa23c2f523f1510ea1a9443092a12842ce944581b6035c064806d2242446c32e8578a88750d424a80db019201b425084a72886165472a9105223640d4a07c573281e13fc37a5443892a167c03680691f9205bc432866b10bd5106a0786f48cbb50042f546598cba1b4c32c543f81ae0324113543d806e467aa1dc06d2873128486e50d1894e12848684ef5a11e0afc8564743833a1d0a776ceed1fc2066c77a4eed833a065c7765435895250d2814c16f205150de26c8682a86b1274a19c06700da3382a18c0b10a21500637294009327229c46d8245132550be411879106a550b606b80c9044e50623a1c09d0e86050aa15c06d00ce127475a542980da019c24e8e80a40700440029202a8170f14a05445588aa1db4390541980d2019ca0c54278276162aa12c06d00d2127c7e4816f2069508e8f6871f04da1f0aa10c06d00ce131296bc42f25ad507e03680671daa191476551efa3de0c5a808c06b00d2019c7558f9902de4042a0ec0671da55066a0a94191cfe01a4033941b82d63a3aa0cc069282a019c74d5417804200540a583cf029d5056a0a816f02e23cbaa0acf3d02da3e02a09c16d1f6550460b79020a81f035c064940d844e0f2c110532b87a24caaa05c5bd0316071aa04c6431d01501e3c883548ffb1ff48c2540582b2500e7bf86431f095006036806b0d3a19729ffc3cf22714f261df8426a78f4f1c9e453fd8f2e17e640185f8a7f716f437a53f980d601a41fb8347072d4fde036806900ce3ec475a816f20354fd6036806b27e7186c32d47fd8fd21ff29f8c06b00d20fb41c6518ba7de462c8c253ef827616129f6c67f0d0219529f5c2e9234d1c2e3858270a7d30f0c1db53e7845a4f9617b8270a7c7152492787d4a7c3012407d8082891b14e424653df8c461a2a9eec6a50c4619529edc4fd27b310dc27053d7822a066c0be53d58dce1c029e9c0b3016e4f461e29138a79f16ac614427785de09da9e6c05908dd4f2e092816894e324349dd4a01a79628044e1813b14e12806099813d14014f2e4ee8a43026a2c6a9e4c841109e04f442253c7a78e21b409d8876a78f04d409988bca38301a48e053af81324eba9e2c3bf0de94f0e34e93c18dca1bfa922c4c3248a131a9dfc587277b1f9c3cc8356a777170430a53b98dce0fb438153b789b2143a9dac61b0c691f3e3e78808a64318dc31a805b26414ece1e880b105bd4ec622d846300654ebe0d2918d0b11484600c9210a75b015405d5283812a024c94153ab84aa0dc29d4c095012647129d3c6e50d461c0295bd2b700ed4e9609a85848f3f1b943cf53a3825a16129d0c095012216f42d948c18b7e23029cfc24506ad4e4604a8093238a023c015801727214e763f28582a737170c286539988a6160a9cbc3370d914e562f287049e6f1a543614ed79e7a3cdc0cc8ed690f716e443d539382764e329c8c50f0a1a1574236538f827a4e361aa938b8f324e2641686eca70f0f24047809306620b7a9c2c13306a921461e5808f01222142460c095011e158c286487b812a02442eb85b290a3170410d81c89087210c43d8847027a214243dc13502662302421c84310de04ec43d538382b204d42c8918b0b094e061aa87990fcd4de61e69378a6f70f24047809326f54dfe01b92df8a3a4b7a9bec09501264a6a9bdc32905bd4de612a82e08e3b0de4376871d105926b637189aca6ef15e42865375804e03440b44eef833a065c77753738d2e1b129b8c19b1df146ae8d5815aa6df015405b536da6460f4405a536ba3f6133a9b4c10d0aed4d9e031822d0e114d96046851f0f854d8e17a81e323954d8621f8492a6bf014407f82d3016d4d76084935b83d2038a9acc10926af07ac07153558a7212429a9c04d01052ff6338866d17f92fde333866b0cc62fda9a8c23b05394d3e9a480e301220eea9a6c057029d4d2e32882828efb1df404d529781ce00dc94986070ae6065494b534981260c14071534781e201ca9a2c70d0e410a9e11882a6a687016c01953418c4a4cfe37486dea67b0cbc1e480a905bd08be173822f057a0a9a99dc5250c7e11fa99cc6b906314cde0f6812102d111c62988470a66b0cfc1e7836aa66703fc05b5331a30e1eba997c425265b06ec37a532b8b8602c40e6415384aa0da20a6c15300320532994c45f0c694c9e1828400a64b04042bb4471887a1232233c467003a11c2991c101016d4c8621b8468a63f0d041dd531d88a613c298dc7df0b054c660c581caa62f0cdc3615315878e09741b853138db218dc31a805b087211a24d6c3c70de91e0e3c189aca6230acc8bb530fa60a1612986c61d0d05) (ReplayFast.packedGroup 6 0x32410f8ea3878a1bd26ccc0d70192170c9054d779d0214047664d0f892a01b47618881894e390a3f7c1df288d0a9e153806d1b311de62548fc6854f1fbc153474382e200e416dc1d323c50a9e15382db286606e4034806d1f8e074c0778039092a17f47b685ef0b2d0a9e16d9433037205c407780c900da01ac0348015032a06740cb87ef20f23f1c78e8ffd03a602cc15d82a7239a0b4c82990a123da08b41778778854f01a40368fc700d641e485f8743239e47e438f90f523ae0ec415390a08fdf12a4a1947498b7614323a1c06d05d20bd417790b3076242221cac58f0fde4c0a16dc06d00d20b6c0e981d103aa3df47dd83a505b6074c034806d03ae3f2c6ae94330372451c034806d02e203bc01c849501b603242b984e3094e3ef403985010e423b8c396927085b750cc0dc817101de00e424a80db01ae032403680210e9215cc27182db1a1e1d0c37a85c30b7613fc0c98eed094e01b40348f171f7a3fd41ca92708e8704b424a806d00d21b843778ec31aba390c68681cd022606743a184511101343e06d80c9092a15cc03685030dea165472a42db85b6125406d80c90e9215cc2719433037205c4077803900da01cc390872d24e2343a16dc6f101b6032424a87490af200546bb82db27a535de37880c9002a3a8c19693d28e9350cc0dc817101de00e43a492370ed11d262f79433037205c4077806d00d601a4106819d1aee3bf47768ee327d60e941d58f130e923c0a9f5c0d7032a008403681b91aee3bb40c985b9033a01b468686f49aef065c0ca80d70192008400a80b50b7e4fac6bb81930192005405a84f90b7e01b4a0e86cf1caa180c2d7541d8192005489b80b49aef01b46bb86f4a7d703240ca8015078602ca938c19d24e11c3604582310e1949c6074809c9d6701b40338eb31d6906e60dc84950b3548ee24e9452a2cf019c01080150dc6053c663510386ea204a7b6c16f24e201ca741c2c3013d209e25491028ff708b4137471b878a064a32ec5b312b917463e284ca84931d343fd85d0837306e424a80250042005412485bf0b8211a40a5865c89071c6c2c14249849206e424a80db019215cc27f84830cbb01b40338e851eda126c7b34483892a5134124c1b9049201b491d8483104e40a432e911b206a50942f88858904f035c06481bb0441120e01080150b82052a0dcc5fd090612842418249104e3a0c8b385c700da3db472a81b8a2cf128424a80db019215cc27185790d6601b4035806900ba008400a8f6d21823f2483d8ecd01e2078417484f50a02445478f808d0a3e4d9401b91a10e560274161819522ce4152741d43b0907019c75c882704923a0c24a80db019215cc036806b00d2019c02e8eb11d963a54755852303c212643218ec509ea14047678e75090603ac9f54e838492019c67385c71d0606e637a81b90c254f9e37a841d0c25209e03388271d0a209c250806d1ed948ee0368e8320af3db424f8f769d07019c742482784923a0c2fe806d20ae50e42e3849501b6032414881b90c2615e42b986bf094201b403580691d9a13d482a90351f9241ec89191150a4e0bdc41350578b8e125406d80c900da019c82b81b90c2615e435f8ecb00d601b432c806900ce3a54755941f0b1a258a82bc0671d7140a60368067094245ea766c4a722093a0e03686f520ae1c3e2508e548cbb01b40338eca8bfb3abc2508ecc84931974250824885a308c441842498bfa19740368e811d0617f432e902901ae01b403580690bfe181c86e8fc920f640d472a80ef02de074c37a824921820ba440991f906e643dc207923b0d86196489186410d6e267a124c06d08360a4482a803b00da01ac83d80d9019201cc38f872123661c3c124833d0d7e448c32093e6849308b415d82d10492428c33291c385de470a814c06d22413b360368e809d8f077c8fc465d8bfa1974757c06d00ce45ea0dcc021002a0d8c0dc81489137009400a85bf08d119762fe80671d723a0c32e85fd283a40a444d4ea380d6512a74bc2c32341226e03385ff0192125406d857519ce50d473a85ff28860d8c01080151d9a01ac0338eab00da3b2c32185ff2886181c75080e9010e01a474a81d311363b1c35f86591daa0a4445188d105ee149475182411061226e03580671d5601b4765864301d2021c0348e9503a60c3c17486c311360afc75783ab078a1a5474b8199110d226e359805d11364682a21c06719ce1bd2a1ac0c9002a4db437a54299d964fe624c8ec4a37f4754138505780ce339a814d4490cb93b361e881489d8f019c7584ec3804a0054370846c8bfb3a0c32e849500da019c01280150bfa3b0c3018ecd093240a47634ec38bfa19747619056a21f008400a86e3029d441ea0b86f4913711d444d50df83160d1c1db4ec3892a019c0128015093a12648148ec2a0af17f432e849500da019c01280151d92128c8148ec09edf1b9c9fc45fd894e197474194351ede17f4817c021002a505c0a78fc38dc61bd27b7c495004a00547b78fc3093e40a4887860f205d3f0e0368025002a40a48834f6f9ede01b40348021002a03bc25090df1f96074c0a7814b06ca06547e19056a05351242344fc3a4e247b27b7c495004a008400a8f6f08da11a40a7814b0dc24ffa7b7c06d00d23dbc24f91071f7a18148144f6f9ede443c7e0860502de40aa7b7c6030c1e))) (q (q (ReplayFast.packedGroup 6 0x4c49248ff802623faa2fc72b081915862b080e2a3cb4794376545d8ac61842a2dc02f003a053aa2cc1830391515e11381c8a8ab042c0e4545386661b12a21c4452885513622f93b4a8970e44a24c1ed0242064aa23c23f089218e2a22c10b0af1510e21b8634a6db0f9c9b65441840a06922c4c7e50b114ef69de8584a87704f409d89caa66304f49985439a2be1b7a998c20506aa4cc42065435a2420692a19c0f90fa150c636586f4a85714d43625305a60a162aa12c32f05c5507e06e8226a83b0ca41714501827a08142808584a827158c364540f80b614429ffc46504c218e29fcca9d027a315a9f5c1e501c54f9e19886c4a7cb096431c53e3802622d29e9c2590c754ede12c8636a723080c4f449178026245a9b8c205033d4db633f8704a6c704f41028f42a6bb08145e2534b827a4d1e9c0858aa673367c2f88e6ca62b03cc9f1525984b6496291cc119247120ce0758832a60703e499c52d380c64d8a962c1f125a53afe29c92c49d07023c75f404180823a0a386c0630e1948ee250923a9d9b128476652d58b764eda5fec66317f949ae076926aa5430bfc9ae523582e248d23a5c0f70e951dd607a8774a2c316f48b044cb8a2a132a73ac1f11ce909260f882488cbb03fc32e5271807e49c294bc5c328614a4e2df9390a4c7079c0b1523786164d2a905c10126d947e60f59292a3db0e7c98a51cf82124a8240cc0611031452e1df914a9edb0d047b6518980a2498a8bdc05304c945be14b86c6a2c3062c2d951558316451e2d886dd077544f629d9139860e038a890d18906a943de2a285f2a1a31b5c1da507b848a0b2a3f0c4f10f971f2c3f08582a053086c9dd4ff58116021c12282cb1fc71e047ded18706a53ebe1a3838e9efb0fb49ea4f6d87820ed2781c0f10e153bb636e83929dab0d041e083b69da7040405c470ba4061c2a767c53b03ee1bf42f44277846209da761c05702a106ae0d593711fc53a0651089f908a6281264ec66f0cd219cc64e4bff8c3619525eacbff22f529865828bd5027a29825ffc4a11d012fde330866f0cda2ffa5facbf917ee2fd2751c0371d453afe03380fb22c13ace11682f504dd3abe07d92d49d57012c8aa46278c4e00ca265c43109ca132a751c0e70efa01ca73ac5330b5617a26ccc12123b535de31484d70d05343e2e0913c926700e49a3489b84660a0a3bcc2b305b91d1e7a88e7f05263d1232ec2d30c0f015405945fd8c8a4f92114c5c30399004e11484a100ce004c0348cca8a031f7c3ff85fa82b7056c4154013892a166c00944758d2a1962124c5ab032506e630486f4835706740cb8ef0802708a4250801282b7200c2fd4013845206ac009847510a5004e0d58067037204b40ad8ea119ce01ac7558229092a036c064805d04920dd475f8eaf09323b147fa85011d9e39d42198013033a138c420857325b20e940e14249906e074c0338ce70226125402e824922de03dc0748ed10c0e39d2124c06b00ce3aac17482f71d623b542fe86bf10c619cc432415b845240a40d5806719ce056c11481b9092a09243a3841d0cb91d1e033822901ae03240dc81ab0492089424a80db0ae636646738ea28e5f10342fd872b90061ec2303c50127f1092608980670bde181c76981e10a46163412482a68357019c673815b045206e424a80d7019205ac75081ab1d8a125c768872b044e087c3038ed30b1a250c226813b12664ffc461472b883a3df432ec0db01ae03242b99139044109a636a86dd072d06ae11484950372056c033816b1d4240a40338ce701ae03247fa82691136181c8a48ed327ce163410f81ab0cb909a606d80c9281d056e0dc806702b609a4395816d1d711cae13480691f6909a60dc812d02b650640338229092a01a41348e8f1aa6126c24f8faf0e56504a134c1b902b605b4759806702b606e40b68cd7025a506424a82690e57036c064860f281d056e033877902b609a6a158eb682b71de403384951a1e165475c4013807e021c08981d324e203a4397872b0e8e004c3e1826902b5343e03380690ef23a3c11488531d7216343018eba8a03036c06480150a0215cc9b6889b0de91de62508228854f07842c6815c845301b4a19877921a2343ca1981b900d201b43bc8fb102da385c1538039092a036c06484a921b6183c2b984e309fe140478580e700e61c84396809d032a4f141144d0fa86601b4a1c8779854e50cc0368eed0ef243043bc84951a1e3b0c15381b928663c0c036849501b6032400a8d771d0215cc9b691489e073db424a806d1d023c7c7fa816d01e2036c06b80c900da01ac02e907b1e06445417491cf082e1c7c390872d252e3ef48904ff5804a005427a84689f7b07849b24f6d80da01a47e44779892a343c76181b928660a9c7b687789d8f07840ad47799dda035c064806d00d61de40b681131d8e105ca1f821f0c0a06542549079217e44748e781e10e3e1d540be885503163ff2763c77900da01ac2549079217e43d417480f11d8d1de603680690ef1343e153943300da12546878ecd1eda209a7ddc31308193df610d839f278d3db606d80d70192183c11085730b865102781c0f100da01ac0348fc920f643dc1748ec69ddb343c7764827894e209a776c06d092a009400a8f031dda11a47664f17852218da776c421287e182c7764f0388423664776c42101ae) (ReplayFast.packedGroup 6 0x56ae1e781cd03920514ad555b3870e1b7aa0dc69b2b4e1b12a0ad4151d36506c73f55b1878a5622ad7cb4b0cd62c2aad6c6950d0956ae0488032ab4356ac30f8636a127024404983ba9e23424c85882bf1e21515e06380d128ad411e04a95a0a08b07dc1db4efb9df6423478382c1208d3bee77d82bd05863c1277dcefb057e4112ad5c3cf0c6e18ec36d826308d14f960c493e4ab5317ac2d955a785f60c0434255a5a6424c32a97c0cb2a5d49ae0f681628087010c93555a386820daaad0c4370065567e7508f431d0a05bc79a415d82260572acec61d0d0a1a2434c944309c13e1e19882e29d433a8474a81711f0d3a860b5816d1d413fe68168ec521763d9c9188ff8ab37147c889444388861382965c39325960e3aab0c6dd0db655820c0c181038e079c0955599830a16c285bc6e92b1a1b7a827d0b7209e0af484c55978726565609286dea09742c482582bd2125564e24e84a91d69564631b86db06d1188631b86db0c3e18841b7958f828a00ca1a2c343068a00caac6c3492b1948ce02a9232ab1b0d2c019558b8a5a15caac4c5c10de9561e058939aab0b433c8588405203d560e37586deab03047408f86deaaff033c06f8226aafb0d2c1c7557b8b86143aabcc5bd0b5d55de30e93b6aae302940e453e58afe16c28a3c3d10c3a0acc342957127ca062c2de914707720c3437e81f7251d4f96aba93e49797151ca6e8bcaaaeb0acc1e880b104b20b82ab9c6f90dbd55c6370957127ca1b842e19174a7cb0acc30e86890d0a14d49f284e0a51b0f8c94655718b7a45d2ab7c3d1014a0cbc16f556d802a0094033806d08de130aab5c0272aad3ef61228b7b9f7a1e041634b5396f62d4c0ac89e6968f198c3368b46aad3062c2da55678426069c9935565819a032c2005563847e0a62ab0c44729e9557e2ad856f269d329e3328ca6aabb15a4262549385fe100234ed3c30f3e1a741fc92e88d3b4f0c34e879f0bb61b1c1fc9492aab752545705559aa920da2aa8c4532aa1555e00b814f29e5555656f8245169940a62e390288f8b1f143e95553878a0fec0c183b6aaa311445e754e987f253a41da45658aca154c071554f82b23552313c6250c4d55360c583b6aa970e74a505549849a096c01955478dd20a0431284870cb51cce200830d061219622a4c7330a91551634e93c30d864a2c36045098b8606bc2845543867215b436355418fbe1612a9fc13b06a9496e02b925aaa7b1eb47dd553b8f221d3aa9cc33d053954de29985e48ac315442b054eb831653aaa9ac6c905261302a99c441092554c60e381c900a2053aa52c6350c6e12dca52552f81be15caa96d369021a038419e552b824a05923fec7fd0be554a606f857684c7051c131836eaa4f15142a08b82aa4b01540e55523a76218d2a90c2870cb54c9e1dd9327076d4e0609d9380aa3f0bec1da551d819e17aaa8dc44d0b05546629e85c70be5545e19a8426aa2b1a7c2ac86c0aa2713b43e687e2a2ff45fc3765511838e072c07e80b6aa1f006c0188468aa1b013c14e533f8dc2186c99f550b84be18ea9bbc08f012a031c06a9376aa13004c42655078122007ca7c5505a9ea0ed2a81c10b2335000e7da906b1d7242c47af90cf05ea0dd40b680f10005540629985eaa9fb019c03680c901b653f2a7fc4250522109aa7ec577098153ae1e294eb076e53ee0f481c696072c0c3398b38a9f30edc1dc809329e953de04880930771456e29d915aa9eb0d341a78032a9e7024404781caa9e3101481e54efa01210148235471a8e25382a76c3e7084953ae0e381cb01fa089aa74c3070e01539e2f294e58a761c02a71c67d0dbd53861f38702a9bf1b8437a54dd8a8a15045f454db8dd20a0430d8656a9b3196c32b94d78a72122aa6ac12d2719534e1448658a9a30f4c3c9c79306a5533e1e98704a99b0d1c1fb83b6a99704f41aa54a98dc24f4267cc09919f14db61df936d29515326189824524c9531e0d38192a98b08142fa4edb82b23b6aa61c05101fe02caa60c20922f152fe36d83b4a2f345e437654bd81324bb2a5dc621049e18daa5cd1690cb152de1a383f3076952d620083b4a73b0d1c1de4809a73a20228cdc5c3233552ce02d846c9f5f0a047d754b189ee1b02a57c13513c952b636586cd0ca951762df945ca9571b5c36d8654a9530f9c86847bf8f6e1efaa53c18f07f6485c2d854a585221b22a51c3390d914c1e31d863708ca4c1a8ccc3d32331528619b8422a93f081420651e7a3ce1b22a4ec6e90725526e2d686dea933037410f5497866e48faa4ac245285f50bc37654938672038aa41c3c50316520a9c0d38127dd52462b18614a40b0ce4902548f8abe1b023e7c5630d8113c627887cf0c61523602980baa91709141a951558b7a0f148aa53bf848a114c9df54898cb20a14363548785161b0aa42c5690d81520e2d894818d9e1bd2a3fc3bf068e0f841db4faf8dd23ebaa3ec12d261d51ee02980b4a8f30cb416e5477847e0d4aa15c529285551d62bf81910b61120e24186eca8e7114c9a554718dae452a2c4c5890f2d51be1fb86e70e054f9621b93e4a1a34344381546d868e0fd41da546b876a07bc0c9518d815e0b7a0d1c13d034646342c254698cb21baaa33c2050402285aa0ec3c928394e2e9c58356a7234e44529546581be1002a31c39d071951860098928924b)) (q (ReplayFast.packedGroup 6 0x53f2462c5c723091e8e92787a2916f20ec42c80d7019223141138599116e3dbc1d088e90412407a462c83b118a22b442488f90dda208c3ef93ef11d523161ce93f0916f3dbc42448558c46229241dc8e310d226dc37688230fbe4fbc4ac41fd83161b741db409f8dae1b540c59309078a4bca022c04524e501e6036806921ba16347da404580f2011442588af122a1b9c1d094d5285901160228855008a07f442c809f0dda20b43d9807900d6019c104840d061e0e84a16812d2ac64e2a0fec6e712f901160fe86d50b8e011442c8209040a4c24420404583fa027c03c80448fef08fc14e404590b21bb441687b30812103417581e30daa171c411875f0fee20ac401801300ce01742fd851901f21f0c38f942f271a011403b943f199d1fde97787f6813f07f42e388590daa017441d891927c622b424a86ed104620ac416875f10061ecc47188c30b961724462892f07a60f54984886d040a17ec8f280f90e6e1cb44c2817925da4dc401f88b709c61f447dd809e916f22dc2a2921d11a9261636b86d50b621bcc1db492fa612464c43649198dce238a47acfb728223aea468c12d271a230a0fec0790192035c113885901b601b403581fd0dd21b9c4d589150bd621a410490130c8640da0fec1fd00f2032406b822710b2036c1d088d1122a17ac43482092041234642c80790dda20ac40180c901ae089c36b88d1108a212ca628841271a04b4477c5bd29d523461d086d700420054a0c81491c521bec439c18b0f4f0f141db437b8a4a08b48d241fd80f2035c42c80db0bca07f437383a11c5107f648a94c110d101e60fe897d01b6035c0fe85eb00f2216493986d510d21bb44158803233a0dea29fc4d925c907f60fe927311a21bb406b80db0bca14fc41187910f4d14fe36583dd87964fea1edd3c7271907f6468927303fa251437688230fbe4fbc42a41fda8e21b9c03c88d110b249cc36a88ef261216ec2d286ed104620ac3c887df100623d42f983dd0bea21dc0fe83da87bb005406480b50b0a160c09e887309d6139479243db8be617d407b8015019202d40358067107a21dc475892f233a0d540ce853f285e3c04a118e7680f32344939807907ba0f6a47ac6e50daa4c2444394cb129923be36a8839a6da16ba3fbd30910710f7637688230f220f743d3d3c706a91dc642995dd10f90f7637385c707ba23bc2e383dd12ba056442a43dd8daa4c221edd27312fa171c46886d5261222449c6813310d101e62e388d110b249cc36a807912fa21a4376882b0ea20f6c099837a87b705cc101837ba612224203cd27300f21b9c47686e512c6100c376871d10421e6c1bd83db04da078c29185d307ba1e9c3fb43db80262464369806d00d23f247d886630cce2584a52896480f31b9c37288d110b249cc2e5807911ea1bb438e882310421e443cd837b08060bd41a983dd045a46fc3d1407990b2172c93988d1080601a403386ed104220ac3cd87e91006164c23b83db06f61c741368ccb271a0f7401c87a30e4601e403b817101e617ea1edc6ed10421fa42c988230f22100c4c480690c8a26140348d5906a60f6c3b88eb291a3230c47192730dda20843cd95ff11a21b9c1bd88ac91a31fa44688592abff1b9c456815910892346372864311a149ce46d89b70dce23e48e9c96712aa01a4010801510ca053c2cc815902763cd2105c0ef041641b68e98074931301ac0348d48930b1be46b5447b88f211ec8d8495f83f645e242cc85912bd2606036806b20ce16348364859930221647b7898891e31b6c369839290b321640ac88f0930326149398980930b261437688210fd257fc3218592a59f00ec9b392cea4e749cc3728988a4e701ac03692728b9f00ec41080770fd21c7c3f985910a46173aaffc06900d616647cc5345a68a01daafec697261957ee19886c2abf301b403580690dd2571c36d8396a5f70f0c97d55f780da01ac32c55f5914a0acca5f530385da4c0a0aec16b02b9566e2e3959aaaf702c4abd55698b7a55a2131c3cf04c53a0e0fb8e82abe70f0c3bc404181d601029f2c5bd27c9568e1e095a2a847018ca11532f87964cba8d2c645234a17f20aec1d302b90c7e197831f01c556462dc9590abe301648be814aabdf012c0414153879a054aaf6c6e50d5e1c02af5c27f0cad57a631a94bb2761579e1e686f4abcb016423455e38bba1852af0c10b23b9577e380830729d20ee4093819288170c4c20555dd82664e324c1c69f130556fe1809358ab430fc41f780e2ab23175c30a54ed877e53b2a30cf5f1d7205b47da5425814a5092a2bc6e12b7e0f3c12e95910c6e0e7c36d958904c656842e1945728c21882a2bc091011e515aaedc08f012a143aa14c091012a16d2766cecd285157661c88287072d575e1c186deabab1b5436b812aaa0f1194a8551838b861b848c1528f878a024404980d101a64a3ca8355d38dd20a04a6c40fb81f602da9bfc0e726fd57461e595889d1b05c40b58e8cab9f0e3414286370db61b4c1c855cd8eae1c82327c64f0dbd572e1e5821b25b1497ea27861b0502571c12f925eab9314a42b955c78dd2196aae2d1e5175956fe370861d0c6e0f14adf86f4ab87567c50a55c1820e0a82adfc5bd047e3224a178b32a83f0334a0f55bd839a072408d934cab7701640a755b983d2070aadbc033030e53e2adac1e9264d) (q (ReplayFast.packedGroup 6 0x569c34d86c291b326b41e5814c919f128c88d48b3a642119a27dc4fb0b424bb2437c4ab0c69210e14082a08eef15142fd41ab812a024c04883b9077a1bcc36e85b4803f4ea44d9801f2aae265446c866d119d007e3bb8995011e024c04881ab0386007c9d48fdf12de198c4ba41ab8eee555c0d589b310de210c9bc88b32aae4c7c1f388e6a6f3007c42382011a3906ae4d981aa9193023c04993788357555c464419983560662aabc777132a0d4400b8027029e023c04881c310864e323bbc7772aae4ea44ca89790cda25ba3bbc0d1018e1ddc113956bacda1b6cb07477781a2031c3bb821f078a03440638777043e17044d9956a9e8b005c014966e8eef4ea44d980c7004e005c049802908064e1c10d826502920cdc98f84170546020c2b488431eba3d147a88f4d01f21ddaaabc0d1018e025404895570442087c2dc85b50dba59b2ad5c417263d555e01580172aae086c43d928eaaaf16f40688027018e089c1e589b32aad007e00f808f0056009c00b80290296053c2de95aaacdf0cb413255a981aa034404a80912b513d9625484a71ec959b61df9092acd70cb436153df812a024c9ef5669806e19e4a0387a90e51599e047809305bd59969428686904f12844135663812602441a391769deb3bd4785475b8eb605fa4cad3a913295986147865a9e530564794565f8bd616e42da560f812a024c34452f787924bda98fc093012226ee1df83b89367024c04883c1263d269e37286232c1d265694189a7132a19844d9937d137559761e182d305fe0eec0f780e2acb700cc0c894f8acb3187401782b3069e22948e291770a6a064427040b585660f0caf982e101fe02d2b2bc3cd04aa0b72b24d6491641589e3718b4d2c4e315ab2ac49f1b69594e36886f1212559463318a26ac9f1b84371964d968e2cfc3338b40ac971b8c4758849027622b2b24c4531625591e07980f11c055916116835284e708b413956438436184ab20c4fd08dd58fe545813d188958f63709218ac771b84b195639943e58de3338a20ac6b29dc09d8a48ac67313462b866118a558be370962f2c63199c3368c48ac5f1b84b16cc4b0cc63142b15ca990cc22a7213ec32504fa0a82b14c56d0d91589e09d8a2cac4b1ba41cb5623a77256fc7be5621873e5282b0fc1eb03ca51c2b0ec6230d461a12b0dc3f7299a296c1cb561987fe058ab0bc2812c2b1a8c31186e50cad584e1e483ed25ed58461f38422ac1f1a8c32a560d80a202eab05c8232c131e44b03c3532c0b08fc975560382060882adfc53b2b7d580626c9160abff0e8414d55f78a7614cc96d504583e24112ad6c3c507760d741a7814ea3ef101417591f6aac719b4547549b8b7217040c940fb809203eaa15c05326450926a4d83ba824f0acc1dc83b50db6049c12486889fbf188cad64197a8563f7c0cb551989f2014499154eb8236047c2d852ad87364ab295cc5632571535634a92daa983024c18395e0a87f1bc437781c6a85706740cb542385ea09d2a08c2e90c86002a8dbc64305ea46da22ac03d086213a422a940781ce01da79cc52b09213bcead087029dd7184408586129db300bc93341999db23ce40cc8f42832f3bcc0cb8eea9fbf066c7ef53f1878e0d94215473185e21cc2992ceb902de3ed2758ceb102de3eb2904c61d2b4e4822979c3cb03914bb629993d8a4e704342ba470b8c861c2a935c2f50f85493e2559260a3e710cc28e847ea3a7032c06f85749d1b02644e94bb580322ed273ec1f502cd21364268e8d1cf9469e3c68774976b00bc2354a8d83ce089a52dc12124d52876025814e906314c421e84928017469c23f800b002220c24f7ca1d176a27bc1018a5a943b474c54682011439474e1048205139546fe2dc85d70b61469609d9406a30b0e741c7839305420fa419a92a8a27703c48f78076a25708fca1750cf8616226a835c081098940de02d8264a0430f041b74fdb8a6613827dbc6e91e5b188c32b4f25a8561a643414f0387d610a274ac3292be539de26f85ae9ab30f2419884269313016c823491989f24c923e5c7cb101d234628f85190a4e44aa462c2e91e0522de1e283b70da24f420e8c05f23e505f60e8817c8827104c37a484d82e205bc796483b8d4657da3b8c61d0d091c7634b86c284171a5c3424079861e558a022c04500f2214c03480670e3a1664a30404581ae036c41d820b008a01e44b3884d0e0617944618771079616f40c583b70da24f12426c967118601ac03384150fef1fdca17471d80f223444b3420b90763dbc1d04079916e004c41d804500f2249442686ed02b2208438e87e9123101e642c88b70b3220ec022806d00ce082c0ac88650dda20ac4018079098a5464a70407990b222dc0ac8865118a16641b980db01ae032411383a11096407c03c90ed040a17949c68841025a502a2fcd06b06ea433a105c83b116e0dcc03485991f6a0e840358f9900ce3a540368fc9008a216410587031fb60f4c20a85cb1f5a1c7441f8710841701b40338599098a14f445b837300d23ed41d084031d2a23140098859004200542e3814f23a63cd438e85f9109e45e409f813d03aa082a2fcd59f0dda07ec2fc882a918b166445b837310760114034884502b23ed446d88c5074124be0358067053d24661e987030b8e1642462c6ed10421fa446294e091d303c403b48d5a276) (ReplayFast.packedGroup 6 0x57a2a9bc2f52d09049e1e18126a54f07ac9535425879650929edd5370f3d17fe36693da8903043424045038bfe140a5fbc10d17ed58ee0f391d0ac270e74b09562fac5e58ea0e2c3310389501e01b9406923314a448c528f80564a3aaefc4bd12dd54ee0d3953aab6f0fe4aef4621879e1882acbc3c52b6d55161a59596aa6f5004aa25239803248e2947c017251d3e1e1e48f86a94f1784a5354838b7a520a930d16924c2143289cc6830d1214e489c4eed9dba0a8274bc5ab2a6d2076259896e8f8b147c27285f109961f1440e446b80aa10dc27e846a81d703ac74b441188221bd224bc6d51dd90bbe24b82ef22094f6e36986db27b51cbe102872e9a3b04d468e45a98dba1b54a7085a922955bc61ce96ccaddf085c215518d87664634a7a56ed867658a2958c5df25615bae2cc84c6add3131c92a84c4a2e707ac8b9544b8dce53341a383f72895590e2e09642adcf14bc9ad47f18b2605d43a987f0a4bf497c9da56e5826a4c3aa48c5bf29214ebe2298135275d0bbe177911a86cf0d9c0a65023861208ec1da4fb988ce11b402a915c9d7b408c7dc816f1d7950f6043805f01ce50f2240c52f09015b8e94f80e30bc23bca94fc5df253d5b8635192daac331b9c1c7961907255b7e1e285bd03165442b6ec01d24cd5b6e2cc85690b355b6630e932928ad3e2e3448683060e1ac276fc05908d928ce7c58a331dbd5b5e1cd814cadab042411354dd82b25372b69c2b904795b468058f9302de3a92184c30905055b3e1f396cd9ec65382b08c3bf2c215b2eb4a86d90a7d5b26030805f02e91c4e0328712ad8f0c9cadc5693a4561a22b34c66f0cda301aa91c33508553b3e0fb86fd1d9e548c29d818b0bd9548e1e281c89d9f16f42e08ece85b705bc16d52d5894e18bcb3443498db60d2c1a49522a2071874b4a863b25aa014c16b96928d5b1b942ed86ad0dfd3e7e22f863a9ec7109421195bf0e013d267b18f531e6a3a147a191031e913e2e04b8a331f160b0c7cf56c58882122aa4cc01b005a052a983c0cd29312c1601680312a1e4c1c2364afd960a2bec2298afcad87051c0a28626ad83016493d4a7394e65b0409a813d13bd5b06501813316395afe3728702ad7b14a4270567f85ea59fab5dc1c900a2071a0e5c05700a6072ab5cc05f05d2467ab5bc11b032554ee08d81e50325537609981732a760d529edc441091d094e2bf857d04a532764f78223203d305637183450dbd2f2e5e594dd1829326e34482e10a6a4f6a5facbf5193a329c338866b1935329e64e8ca719415ad62ec9598994f18b464e8ca6ad67136494d533b8c565a52389d33b0a4a1c4ab58c5e303ee1e7a816d0090c5e40b2b57d2f10c715ab615983c305c15aae975805b253957a61f0947f02420e741c8550babd252ec97893b12a155aa634a8854a4ff1a6c93f56a787a2071ab52c3cd04aa4ab238dc71b07695a8e017801d029129d653a81350276291a53aca7502662c7a58bd6a314de04cc58b56a3826a04ec5205357812a14cc9ab56a18aba454a7d9cfb31eba05b475b569f877e1092b4ec6f3084954de0f89536a6171b5436e83909d970f2c98542ef892e129476542d185de0b42992d325203d5a6e2dd95e78dc6579aa80c3c5261255a48229500ad3307dc2f5569785661a22b4ac4d90d115a4e059810123015a4608080b2a98f0794ad1811b298d4d6e186935aa39703d48e555b98796109a955c04b25552ff60f795b897ef0c0435f833c97eb2fd45fe8bf718055a3e35885350d115a2e04783c52d155a3627c80b8ad1702b4adb568989a64b6aa11c4fd26dd40861a09020a4f312548b4422f807601dc38f91d7045d472e17691ca8fab0ba428b849d0c86508c3ea91c923aa49e2b43c5750b7e15e29b2c1d726c946deb3e829c8e6b04348db400180021cd2137c8e9000a09bab42c37504dd193e31e88308c97192c32986de8c93192432754e38df2538aad9c6ff0da61a0a322c51b05f2472a23fc64508fd47761a581252b6546de18091dc89031afc2bc401186ea190c250858d236e004424052b785ee4adab41c65109623ce2b40c4b122d159fe07981d0acfb1944b3dc539092559e60f98168acef0f348cb567582124832a19c6b9286556560919594a35346a403b565f83ee1bf433f965f0bd959ce0ea82eb0f8559c604582f1239559be8d48274a68747f49a1555781e601da3dfc7bf08fd508e07c86bb0a9d4bb632182708f7f1efc33a42d181160b422fec6450a4a47248ea847f002217f295bc6410002555a004c7f90fb100060008009256d405ea1191a925b93e3637383f71daf1a5c3804497892e3b1424f910c892f125c24d8ed0832f065c76b4ee1880a405a76ec89b05452a8e6a282c119dd28d61e192ec946728cc16082bd1dc128ce76e82bf1f19273e5ce8a59027a2bda4e6c995141126f64de89cd146a04ec51949cd826604d455149bd939e26f409e89ccab3316f4acc56418b86141a99dc42f267558f62ed92b0ab53016c237558b80aa1b84ac5415180b20542ac5c4372c81555e17b87349e8b3d141704dcf9b9e19043218e5a9b9f376c31f8dcea95f0154b1e543b893a12a466f5379831e3b52796c6951e5911f6007847ca5db45dc0f783b494e72714539813b14892656a1d94af1495140e08085032b1525d62f495a901c525be08395ee91cf))))) (q (q (q (ReplayFast.packedGroup 6 0x4c49084c50986267c06d80c90aee117c3b3898a80f320a4009884b00da019c41b94011242217c4d184c500f214f442c82090af520de4148901135500462918010905320a40368067106e130c4b3895510ca000c010884902b223e41cd88db2b7604ec69d484980da01ac0348f990c863f2241bc925105320a4333883690534bf433180130f221f7c42488292a12247c31d9145047e4f8c1ac813b122d212622488490b06213a424c84b01ae03240368849122e01e442c822704124044321903490931124009884900f23a1c48d945d0bae24a2424c0d7019201a403382271d42162a41bc01300da019c49184c30892120c4a8482980da019c2614769838e482c0e147678cda19844d147118db21b54036806b0cb5163e224929c87af01b40358067098a0a742ae82592ad90f5641d89b6827f0f4c90e407980da019caae407584ba0a7a001c3d7109e0f5c432800307ae1bb441187df0b0a04b4ad188448007212c03c83d70e22000c1a88044800704fc09e812d092a01ac03485ef0006219442986ed105a1ecc1ea85c70b1e1da403a89811f2501d603a87250ed620dc03680690ece0304291820d1f6220a4204476981de03c48f2476780ea1c94391876b25a610240eb820c8b1f01b403480671d1e163475a43d58dda20b43d988210fd217bc033858f0b220f54204840703a603d410687690e4601d466c43d5906e17bc035806900ce01741e981df10520e3475289811092181430183d5201641a407785170ecd000e2f7849500062192414c06b00d20f4c1ba838d1091000e03480670dda3ed475c882d0f66000c0e980ef20da0832001c06b00d2019c8f28409061e0f4c001471187ae4c3c43243d7909601b403480670042005438883d7029e5184a0a942d0c0a20a446d896702763cbc7ac858d1ec120a647a939300ce01a400a8021029e50540fd806b105123d603486ed10461e44a9f954f11850f5e3888079092a212c06b806d00d601a40338021002a255445e814f107a5184a0a81fb23a23ecc4a186ed104620b43c887b308120f4c1c688eb06aa05641eb81371f623a3c7c985172cfd20a6456838d0dda0f4c4a745f98bf23ed2388c0791096243c48a892f12b21bb4414871911ea4fdc29185c7107a008400a9419029601a403580672da24c9424a859912864eec2c6853d0ad23a3c7c0895101de07fc38892b70d7923d60348067264a23d42cc85d712894e8e1a0954c925f243c48a947d28312456487941912ce00848b6835f00d6245447c9619136d2456034954e922305ccaa0874e921f035c064821f044e242e2e088ff879e3f0a03cc07911fd241e1ba897280f3249442581fb122e1bb403c882327c61f7c9d195a291ff01a40339509115f166c99240798dda208c3c8806b00ce0d4c03c91e4909722bc48797451216212c06c80c900d6019c47f82a1067a09643308906915f22bc485890180d601b423a48ff909624ba457c911109601ac0338663053e241c11f825d285e22ba425d4a5122a23fc06b80c900da01a403384c31222212c11384491d421bb441187df0b162402a52c91511fe5d0c48780670ad25bf248ac9152e86243ca00890b122252943318906a94b5d0c48788ff0c3a5292ba2c83b12295d0e488866712162454372806d00d619b49f98906ae830f3c37a573f827613042248586ae7b0f0489b5571842e55c2b9dc6dd2e565ce615c83baaa4b0164a925737a6221b4437a573587661b7ab67c3bf07ce53dcb675733ab425b32b98c20723ca03c40bb49758aaa159c4ba572fa2d24c32b93c02f00424cd492c92ac8d6b1ad435d90caa7d702449f548cf8932233a38dc5a70a66110a349c3470e350026b9380090a360bb435c8692a9570f0c1da4fd3890e52aa7e2cfd31f8a147c7e54fd38a4614747e9572d8dbe5cae2bf857d00655ca631186de8bdb1c042f657278a361ae42a746118c3207ac30857258c3a5bfeb7f8f8aae471c0c30996850c215c8676181510c714b8628292e0ae3f5a5c29a88a4ab9b15bc3624bef995a2d3c9c78c5894c72e0c531820517dd05ee0bd95cd00e50ac631582b10d095c7611d8684ae370f0c15982dea7570f349d5471b8e360ef2976c1910afe04aa89ec0932279307e11692ec98132f346048451183d47be07891ef25b95c6606580df0af15c5e1f383bf07695c5636986849e9f33b47a782bf1ea550a6a1486d92c1d5c4e26e95beae2329d44e3813d13c150ce28d9432ae1f44c435b90c8995732ac656866119495c36a7a9326abaf5634aeb4adb95b62b7c3308ad4ab7f16e42ea85b29ec71c04adf870280e700e4077817100e50e669dc83ed07323d8ab85c5bf0ac65c26364850d01fe181ab83c2b30ee14cd61cd93348c0f14343038506abef57dc2f257058a6a4f628dcc6e70bae1c0a3c4c0410f1246e2b81c45f25395c0629a84e0939b26544e68a7902662c8ab7fc6a725b55bf603684c511fd092e125825700652c5e8be815093ff2c5c4ff813d13b53bae775821f0c2558d6b7e9635026a04cc59056fd940e272409e89e2981f29b49c78c0eadf72cd4521820515e15be63cb8751100605dc25485faadef0a3c1cb56f5943227ac10289c6a6bb325c9ae8a9cade708ec141830b0ee1312e5488b4118964e3c6504bcb97963882b3cc1232cf15b9e3398c78ad0b042cb7355e98696) (ReplayFast.packedGroup 6 0x2a03cc00102724c3c427400b82ae0f1406c800110be04e41a0871106dd00060ab800103fe170400581fb02d605bc8b3807912ba5d040108015029e502a03cc00102b201e44758f6f12b101e609c86ed10461f7c000800b02d61612005c00302721bb4415875110461e44000812f02b20f54475839b117a002c09b817700760d62005c00b1096000c03c813903fe1bb441687b307aa0004097815911d60e6c45e840910461e44b22953723661c7c206801311d209b21eac001025e04e403c81ff0dda208c3ef858502da09b60368067199e3384302858d19d109ae1e290de825f04e437688230f22250c097953f1185081e8d9871f11d107fe2cc8078825f002c00081390006212c1cd890711d9002e03c859900ce01ac000800b02de05ac73d941722ce56240ab400b80f200040ab85c1002601ac0ff800b040e05b40978f3b1b0e441a097c19500d618147a581a7036e3fa478081d9025d081e03580671d321814756400b80f2000400585ef0272036400981e10b1a258c4a186ed10461f7c103812d0276230c810825d0cc62582103c5cd0fea4724940858683ff0654036806b00ce3a9c806816d0c0a3d1c83e81a7036e07847f28efd025f045c8dd9406801701b40358067001604bc28b85191d4e41f40b78605201904be036806b00ce3aa483c816f0a46403c30290848017035c036806b23a2180c005816f201a148c809400b80da01ac0338ead0a463a9a000c079109601b4035806900023e54097820910b2002c29185171f36180c7cb400b80d601a403380011d12000c009884b025e081c01083d5041221640b88f2b28a23e2401d80770e521f6c09c800b0dda208c3ef81ff04d63e5a0ffc5690cce16144a8412f827201e400586ed10561d44035806900ce0004744806d1f2a004c06b80c91efe05cc11391d1007217bc7cb955701e6145c136400b80d601a403380011d1201b47ca80d900f2004c06b805d0f0607fc0058f7f104620ac8e887df0ea23e5c0b9894d01e6145c01c812f24064d14217858283ff0364035806900ce0004744806d1f2a212c09c800300260084104820703fe05c4795945112c63e242e786ec800304e406c847b0002258c37688210fd2164c291859080171bb409c400188f6002c00080d9109604e400989630dda20843f48593118a4792000c84b0272004c10381ff0fba00020bac7170dd9002e23d813901b201b403480671d2605d44b186ed10421fa42c88523001505d609c817505a31d4c9c4400b80d2019c664806d1d2611ec0ab80131096082410381ff10b2002c16885c105ea3a2c4448e9088f701b4034806708f6190c749447b909611ec104817102ae21642e086430af51f76376882d0f660bd417484068af701b40348d5d220e3cc223dc13900f21bb441587510026035c064806d00d205cc0ba80390c863e1411391d10c0a17bc7e38fcb01e61464aab826d8e521f6c135c6670a9d04e600180d91346219442580d7019201b403580670af6255409d8139025e236c1cd88f904da09ac113847b02da3a7c3218e9888f701b40358069280509ae00180d9134621942bd89550276236c1cd88f900d601a44b381591a92000c03c80d9134621944aa857b0276236c1cd88f912ce05642f7884b027204bc136883f0026035c036806900ba09ac23d8f850fe2164c8e886050fd63f1c7e587df01e6146498a93450896160a23dc0d90c86268a136c83f00da01ac034806700ba05c40b5820703fe3a4c744826b04da11ec4b3457b8af6000c036806b00ce008400a886512ce1f740b7815911f20e6c0a794091cf51f764aa89670b0a1f743f4859300d601a43218d488af721944aa89670af623e40ac89108af701e42bd885910521814001896712aa2194036806b004200541cd814f11b646943a78173106e3d1c2c68f4a906f01b43218d349053259c432800300da01ac0108015105223e41cd814f1e76190c7a0482980da01ac034940482af055c4468157108221f406c888701ae032410f800300da01ac0348837278e20a41cd940510e120de0ab86ed10461f7c2c2887690532104034806702e205ac6654157804200540a580d902ae219442f884f0dda208c3ef8585278e4084388c25d0cc6216a0abc0d70192087c42580d900da01ac03482010e2225344aa89432806212c376882b0ea203644a6883d004200540a580d70192087c001801300da01ac033815902ae23ac1cd88bd278e4e2cb988e791e763d0423c92ce8e23212c10080d70192087c0108015029634722bdc0790bde16621eac59b00f1036e05b81c281b30f5406c80db280225aa06dc96b0dca4fd44b0866d12c9036600980d912525004372892327ea19b448f40d9907603641e995f90e22256447e886902b21bb441087e910461f7c9d285911122171c984897c81b301e437688210f36208c3ef886901b2463c47e40d990d201ac03686590006036c06c806707361ba447192c72db65cfc4ac407980f215ec41d89b700060364036806b0cb2036c96386e9074226d433689990ecf0974975457b80f220a44d5857b1096217c3b381fb0402221c2e086130bae25c23b3c57b00262484033806d098a15744d1884b133e035c0648767043e1bb441687b31f76228c1e8956d0dc245223b3c57b00ce217c0348021002a567c6cf814b282e56222bdc06700da)) (q (ReplayFast.packedGroup 6 0xf5c5c2806907ae2e0c2068667170110361eb83410dc60fec1fb80d700d21b94351862305b650dc36f8b7f0ae22ddc9e595270b2a2d4c7eb43d7881a1b941eb825d17e911ee371840f8b721bd2206c40d07af0d041e0836f025a0f5c1e993890dda1ecc41184070fbe0c3c2c295f317b20c4c559440d800226cc1a086e301ae0974126825b081a5cb21edc2b32cad0f5e60183d707b61a8c3b38bf487b7035c16d83db0c3a10363118bf487b72fc46019437179e15c42a285951ccd0f5e1fb8b5d07a61b4c37c8be1114a2ae418984070f5e1e748c789f286f71a8c42a42db8bae1bfa166c0012ab107562dd84d911121a1a09cc001049a5524314972c81af07545f4813901ae2f8c0348b7d0e3a1b04187853d17d64e248bf87b30b8e533c20341d582722fac333866d17ce2f94b9789a682732fac34b813881af075437282cd0dee1be406b42cd83aa1b4c16682b70d090b360ea8beb0dca2f9c3338001059a24741bd87050bba0b6a1bdc001059a07545f586e517ce24741fd866705b7038c5f4856f0d810b360ea8beb0dca2f9c3338be90ab61b020eac1d504db0fe4355870083ab2fac000891d03aa2fa434b8ed70dfe0fec97486c083ab199c5f386a3134e45a496d40c98c523f6a034c3e7019201a42eb8beb03aa000406480690bb617741f3931f077e1b5cb8b82b701c60874a8b4069819201a436b86d30dee452c114ce970d0501a60348beb07ce07563808ed702731a8c5f4866717cd04de2dd93c480d30f9c9d38001019217842ef83e7263e0efc0348bf501b31b84975929d0dea016c2de85bb0b4616842ca81270ae24eb42348ed51cc2399c68b96a309ce34ec57d8bc9027a2972064c3e72d7e035c03680c881af2fac5f3921d0cce2fa2064c3e728de1c14b5f935528e24cdc1df90d1047601d62ca8e6f1c7a375c72b8d670b1a0dd45ad406da9c21b542dc883880d71a5c98b4069864e1c72033c5d70c2501762298e48808b46542fd40258d464f02011c1b70299008600081472b1d005608691fe802756540b14001826e01b400a8025000211bc2e1902f0025000600080150042004c0a7839f00d6019c03a401380da035c012801500260a4401192eb08dd008e0098023000204dc06b85c32549004e0099419008a01ac033829f047e09b2022c01300020e7ca0c81388027008c0098001026e035c10d804523da166406c40458002011409b4023826e00043718023008b086c0224023802a1b8c06b80010652008c370826500d6019c02e8415053d017606480d700020ca403686ef026e0f2c0e694230dc20cdc035806900ce518c02e81d50452002c43288630cda216a114cd1b1b260dd4b2541d5802a1b8c06b80010652008c3708265026e0654201806b00ce0b6a036c013000204dc1e5819501ae0cdc201806d00d6019c0108015059a0e7c2108415073a0a440a784c107ae53f42e1863b04520dec27c92a500ba07541ba82db9b0e334c6d3803b05b5075600080d7059a108420a801500420e7c0a7801300ce01b4260833707ae53f409b83cb045213e42e192a500ba06542018d931a5a1d0c66d405d80da01ac034806700ba357c6a08d191aba33246ab808d0a3a03bc01c817103aa467c17a8d4687af004c033806d01ae0b342608015004200041cf814f026e0ca4064855d016e572a166c01300da019c16684c3026e00042cc83d58b8226b21bdc0d700020cdc47c88f30cda23da166c0150042053c009813701ae0004194833700d6019c011829f047e0994136941904362352136c865285e211209cc13910c9004e492813701ae00040348067002609b42cf9509264a518420c910f265d09b6a848137124a004c000821b00d2019c457413784da04dc16683db10890b361368137059a21b49c98876859b1bb441187df2bba4e9445e426d802a008409b8149008a032406b8001065202cc0348865114e22344b388db026633b404c893b0b7e09b4166839d124a3e7c47c89931e510b3643280d7000201ac034941903f610641c694dd11f109b606b800106520054011829104ca5064370841e826f00041cf81372b4504e606b8001066e218c1cf806b00ce19b414f825d10b504de0108015029504be217837a81b300040368067098a130cab684ff083d035e03580670542035c033806b053a08fc432813711b6255409d83570f2e1f949f740d780020e74033806b053a04bc09b80d901ae011430786ed10421e6c13688bd1286213c47595dd231e04e443b426d81b204dc00082cd079606e4365826c859b1bb441187df278e1612136c12f01b215a4000823f00da01ac1e581b90d9a196c0ffd42f2c9d035e022806d00ce130c00080d7019201a40128021002a15740a783d708de02dc37095cb03fe1834acf8841293606620ffd3c7002a00840a7800100d601a403386f5083a103c7a440d9826e03620b5c5bf135903660b5812f000207fc06c839d115a1bb441188210fbe1fa4a1088450b32000445e88c3274a056443690290b2107fe0b5806b00ce1fda0b5c12f026e236c432806d00ce1304224895502af04ec9a3413987a656e209bc00100d6019c1cf82a0825f249406c80138002004c48b839f2a124e4c45a40d980d6019c15040799d363aec2f88eb6801705bc0b58cc68007026416640018006000400583a11ede21a2005c079025a) (ReplayFast.packedGroup 6 0x16d404c8245099213c20eec467008e2f745fd8bd108a632f437a40d98b7203620eac467008e2f745fd8bd108a632f4ad880d98b3e075202ec00101b2011c5f6892d0862187402e84d90d1207f415c910308ca1174b958033032214fa02ec047086207745f980d9180a2f442b8854500ba140c0938a6515760264689851d81764eb4029863a8a07011c30e8bed264207f202ec1dd008e01720fec3c503fa55a2279c0012bc22fdc6c641dd8002011c6028bed125a16e40ee85d90baa10c4370861d278a2e1c27984d90d1250dcb9296971f1644f42b28abb0c7a45748c08313014e197422e8e01091601a46fe44f3808e301c0238bed03ba2f4421885b90dc24f145c3861d01b203140938a65157602649908047180a0c4c8e282a5059220943c04431808e10c460244cd824e299423fcabb0132342c05d805100a634c4810899483bb00040238c0517da24b423f86e10c3a077426c8cbf2c021a2436a86dd22060ae4232972c83bb011c602847f17da16e40ee44cbab4e03fc19e447f808e10c65fd80472cd10bce17983b10a7d0e8e3ef83098b1e160a179c4d92d2a1a1c311926c80bb2fcc602805d008e18745ee8bd10a8a2fb40ee85bd14ca4a7422485830fc61f3440784f309920264b4b8aba83bb011c30e8bed26424c4c2d74075997e1b6403a405d808e2fec5ee8bf3180a2f442b8846700b907560238bfb17ba2f4423384531c9903660238c0701b22fcc0ea8b0b03ba171c5ee804717da4c3c096813d14ca257ca0541dd808e2f7402381d51616301c5f6930f027a520c53241d5808e036460281d503ee171c0238bf3180e2fb4412966910022fec87b861d17a250dc0edc53b0bd50756023892d17da04bc532834101b22fcc6038c05104a59a44008bfb0c3a01d45e88777040a309c5c3412f8b7a035a06cc047180e03641e086e3008e103c5f640d996162f74023930f027627d206bc0010782062c2e79309028e5cea062c3c527f501762a2805c80eb16ec26c9695076216ca034c43323e614749b54047808e187406b80690d2e01d2034c069008e187406b86a300eb50dcad2406980d2011c06b807503aa03140ee86f301b10316000812f01ae011c03a81d51c7a49d472b80650bc2177c03493a90c3a4c343b88e73286e16ac15c82b705f214942b88d8101c6399c04481db01ca191406285fd0f4a375c1ef83730505077600080d700ea49d40978069008e4ea430e86e10dee32d437a81dd05e65a5423282b9074e5cb2179c00101ae177c2f093a90d56038c07283c1078a075471e85711cce45f40a8950f275a34ec68b82f30b5619fc4c48d811bde36fc0cd873085e70f148e28e610756139c6c0819b14b9077600093a90c3a1b8431c824f04be5cb4a7a84df2ac1075637086fd261a1dc42d0888880eb01a406b81d503ba1bcca3787030e0a434411d898526aa4cdc03a41dd808e187406b81dd286e0bca0eec1d500d20772179c0d7008e51d417993a90c3a543c38b805b0c6d0bce9d4861d0c72093c12f871683bb1aac9aa80d728ea011ca53946f0e0605a436a8075197e226c141950f0c7504be0348594808f035c0348047025e17842ca81dd0de616ec2d185a108ce53346c08e611c9a46bc2188d67022e07640bf875d0f8e132c2668e6709d2140c68b424397b655445fc41dd80d2165466180470dea0f141e0814c825f011c03480d70fba1bcc012946f17ea1a5c38286ff2b6616541fd86d708e2169473791af0776395c6b3823b0b1a375c3218bde808f01a406b80470de616ec233812f0b4616842ca94cd1cc2393421887eb0d2e535494d8e7324ea08ec2908e571bae133c8fd847e825f011ca37802501ae16ec23380690e861a5c37f95b30b2a1b4c23885a51a7639347378e730416395c6c08527047610bc08a81dd1bae11fc3dd817e808f01a43ee85951a76330c3f586f5196a011c3cf83a31fbd011e34b8e7326fa1acc06b85e10bbe49d472b8525008e006c01a812f253637bc10596b30b560bcc36d8467077a36043488e4d07ee0c2408a8815085e1c346eb412f8002149403282b707560e8c0718d811c7a039404481db022a0be43ad80c4808f0f0434b8e731986011c36d86d30c5649ec76b82651c9a0fdc1848dbf025e375a023c0010d2e39cc292806507820f14530937d01ae082ca1b82b9056e0eac1d1846704ca038c6c08e3d1c9a36fc072808903b6045417c804715fa10bc12191b08fd72fd437286a303aa1c023eec0d70e861a5c38286ff0daa1b2c4c685b08e8700945fa471780025cac73b80328b9f40841a083c1031658040e593112a2101a606b80690bae16e4a5394830b9d1c462dc85d70db21b4c2d7867b05b5173e2dc85d70b363baa2e6c3c52631164636f857b800248aa206c0010bae21ecb9182da87af16e430941d580d20fdc1eb83a1081a0f5c1fd83f707a6035c712857b27121ecc3cc840903f616440ea8e290b2a16e4ac8947502d235542e6858d1c3245a4933857d0b5d173657f8a5f29962f4a0eac40d07a64e243d98409080e32e406b80690dfa175c7168a630d7238840ea85708b23502c09691af06aa35545728aff02b2275a2bdc57b1c522f841fd83f702ce35542c68e1922d256cc35193548af7300c65c80d70dfa175c0ea8bf1179e15c42a28e20881b01a41eb8aed13ce4e045bc43d780d2))) (q (q (ReplayFast.packedGroup 6 0x26de0c58c7890870a041c686e9071e55f400f9547106e058c03f80dd0196210c14f824b06791e9e4cc87a707c2199c4d589b68f4f266433389f32c2e285c1408999068e28943d3899e942f585c5de47a787a61e9c52d962493e726dc1fb8c9e936f09ac63b49b5944a267e10489729333266464686671916189c4cf49ab87c20e747d7499f966a2a1caee8a169333266400f899f073626ac06b8ca293572a445dc82051347088c6c8499f93322d044cf8a908c4f0e6c313499fabba288209cc6e70272512a4ccc9990cce2a3cb0b8a949333199c00f899907365a94313899f01ae327a4cfcad3176e08141898d911bea24e48a749998cce266459f95dd143d2666b0b8b452bba2892313d16d04b65a941e086e3068e007c3748281072648e416686270882571a4c9c1332df20d524c6c1190331262e09e93bc9313199c64f4983991a199cb0b8c8a93030f0cafa497d843a548a4bac11b029525c626f969692d71a5498b4967878e58824b2c5bf0c31258e26f868292c30f4405885c30391257e10d95b892bb1a9435380e292b3119c236843722b9255635293dd0a624b6a4a8ca5b1da925361028945813233d2114c6971dae487436b86d304520eda4a1d3c32d6257da2d1c5db0b45245e10194dc9223244448b493b863a0cac0714939819a454247ac0cf01be087a274c183063d139e20c88f489cb13a449c84e709ca3c2249cd0d309d63c32274cf0f21c613a486a492f8bba1c0a496c3cb099924a6381915b0e012496758901892471364b7049218ca20a72082c1050105247e0f794fa86df52641b7491d80da1b9ca3f93b92bd217740c9491b87ce539ca70491787ce0e7c487961129da4de419a8220922b4c7c431c33510c52446487806d8bae01b2487c3e71daa0e7ca6394ec8d3b4f0c2ee869c921b03fc05c400180025cea483c0012279240600093ea91fb0004b9648f980025caa47bc0012d9d23d60008f628497000412548f38002575a476c0012e1923ae000913891c70004b4248db80025b8a46ac00123192316000920491870004b4948c180025aba1a4c0010691094e0008252917b00049ab48b580022c12457c00114e1189e0008626915b0004b6148a780023052451c0012d8d2246000927e911b0004b454889800246f2443c001268521f600089888e6b000439a487780024d6a438c0012cb921b600090b690d30004b2d486580024bc2431c001240d217e000962290b70004779485980024822429c0012981213e0009504863f000418f484b80025682424c0012bc12116000898290830004a85483f8002565a310c0010c4120f6000904690770004946469d80021a721a2c00106891596000856490730004aaf4837800256322b0c0010ac120a60009548904b0004a7a4815800253e2400c00127611ef600087bc8fef00049ac47f580024d223f8c001269d1fae00092a08667000419947e180024b9a3eec00112191f1e00092e88f77000492c479f80024a223aec00125150c9e000832681c70004071475b800244d2019c00100651c4634b82b30e211d0e34b88a505661b6c369929b22ee3a5c37f47318dc65cf2388c0c90dfd1c364d985d7025d1a462bd88a4867700041e585bd0d2e4df437a86cb0d9a4ac476b86ff0d0656842d5833b042e50fcab892f32a321b12322d1e105b517f634b85d705b61c4490e86d504160ec48df44cd8dce13322e7c0010dca1ab477945a3800223042b185dd06664dca2c4c4c929a9140eaf384f18d2e52c421844cd80020fb4b78447f800258f4974945288cb03fc0e440c9a536032410540d7878e035a218c0010d2e1b0438e937d2b661a0c94586d31dad0e96196871c87330004b6683f12e660c7cb7740d780021b9c1cc405d98525b82023c047125a2fb402e80d7074a0756000861d09b21a2415c81d52a0e5caa0eac00109b2187434482b90a7e03640ea83ab08ca1174b2d43a581ae4c4c0238bed074a16f45328bd101ae187421885a52d2e2aec28e8099008e2fb42dc85951a2d10c606b861d2642011c5f683a50b7a29943798bd117ba035c30e805d238a4c34b4b85b70d322aec04c851d2cbe3b541db8b0b069e04f4b908cec874b035c98980d70c3a0e9499080d70dc247141d586f4874b011c06b861d17da4c842da41dd87865cda06bc04717da017406b84d929aa30041d28bfa83ab000429f818f197e13642dd92b92302159c4ba927f056e1a1a06cc0010a7e064465f84d907625a4c34392890ace028c3a440d7808e2f745fd805d17da2f44233845301ae077406c86dd03aa16b4a6a8c01074b198c60341d5808e3b543d393e91616075453241dd808e2f442298bed0de616f453281dd0b4a11fc0fec2b3297e5a5a0eec04717da16f453286f31daa0ee458582b303ab04f455d8589273d03660238bdd17a2114c06c84cd008e2fb41e2818b27465cdc0ee40d9808e32f45f693090b5e299426480470dea32d41e08abb1616026412284f081af011c5fd846717da075406c804717da0e9436c8bdd17a2114c65e80d70b4e24e206bc6dd008e2f745e8845301ae07f453243a58db216b41d8868883fb011c5f686dd17a216cc98884c9157602643f040d7808e2fb4496818b01ae4c440eecc071616525455d41d5808e2fb406c804703aa29945ee8bfb17a2114c5f681dd07860f041d28abb1616) (ReplayFast.packedGroup 6 0x4bac11f886518b224be09d938a90cb096451747cf91f216ba24bc347110d0db600f944f064b52ec12f803284b3035c3b380d704b20c9492083390ad2521400f884106924bac34c889105220a140af8497071a07bc43b81f702564eec0a6432581ae55dc06b945704b224bc3e7836d06491f3ea5d801f0f9e504cb859507067214d443292eb11220a440af89b72b9d24be37493b50c360a0492f845d29b124ae2b7855b25510fa6b3d84c084b31664166801f01ae52ec12c8841005e0fa400c861d25d6007c41f83f507e624ba1f4c0d72aee035c3b3825901ae007c420970307d224aa497ca710d920a4c497492b8b32006405d8223131a055449586ed10561d444d589ef14f226540b9498d829a1664111929d193a26ac4f7959f1e8612e414a916f052e26f431b867d1df50fa600f884106920e7419b92eb2dda1b241f494a108520f2c1b3822103ce0794985812a925f007cb7484c5019e2bea495ca5b1319249e34c93d88c6759ec3604509895e0a249f9425981ae1acca2b850904b218cc1b689ef142e56bc49789f5124e29945f9892b02fd24be3358a2b1536264c64a436d87360cfc12e91450c6e0db430f95e48c670e7419b93170d9214bc8f88a60864b56bc192866b125d0c9662a938f153509f6a3d82de84b3142406b94570dc21674a5d950704fa088c432802f0696123c4eb839b2dae27144ef959f14b6057c0928385070e1b7c192829d04b218cc76686c90ace02cc0cc8a64864b007c19c8325065a02cc2aa819917aa29924efc29525d5275e06b94570b3a09f464e49c593ae19ac4e28a03271e277a4ebc9c113ae4e3c4f84865803e21925add325142909f6a83801f073a0cdc98b86c90a5e159c041827d0aaa3c0c480947e96173ae47af8171203d21960198865160b117431a45558ace15540714a17978619ac5c3450981ae497c28480d6932f033c06f8224925f29949c78bdc8a134ed430d845d2ba5035e06b8f8d0a111cde37383ff125d142639b8509132e17046278a2511fe285a4cbc509106923664e189f701322742284c73711b2170447f85090cc63154515939316952366331850918aa198c54d96e514551e9e33580468e6f035c7c687368eaf088c2cc8da08e6f2c146488b0b0cd62c1446c80d70d662ef44cd8997144a05fc54a87a707a609ac63e417f8dda20b43d9882b1006208c3af8209233a17ec8f284090a3203e40f182eb23421f4439b8099297a1d5c0d28115822a05fa5a9c32d2be52c2e5828509193d2c162848663145631549c98b4b07362bfe2cc8e2495fb23e42db4afb906223aa4b3c3bf07c2552a46cc0d7066e1b2406b850911b2007c1f683e915c9236606b850912ce0e7419b94a124361b241e588d92db63d7c539866314012b964da8bfb0cd6327a4dac6630ce230021c9c9b5072517a606580cf0bd12aee065951c95731a5436043e987d60fa45384ab381de4b5a538c5590ada038a52fc5af0dde1b7a52ec3fd01c5282e15782dc936f0fcc1fa80e2936b0cfc1c0816302320daa4d5ca0913ca4e3c4e549a181c6526c4d049898c121b024c1c6c722860a724a7c05b2a1920d65128c4f2dca2a523d3c9b51921161e29596c48a13035c166c6e905023cb2123c5991939035e3d386630cda091c51380d7152e5b9462840d7848e1e9c41a8b4707360cfc33686630dda208c3ef8bf501ae007c1e7933525765c9c166812d028e3144126939918fe161c61088f909aa11242ae850925c920d63d3866d048e189e3318a27106a3142123c247129e1e9c33686271311091e4d587a7129e19c43368983271e1bb4502882b105a04cc10087510f664e2c8f2840902ee091c12282eb2275260e4f58b9b106b04ec37688230fbe20d2496c62f2715210e9f29530906b260c9c545cb8ce2011a06bc7a70cda198c00f85cb1926289c41a8195040657745a3839b1346035c65448358f4e198c33685cb144e324c00f8a97106a2efc4968ca8906b1e9c331866d0dda31fc41687b3106a0f4c135482fa77214ec7be45cb8f4e19c402387a7129e172c4d5866d143219c45d886ed040220ac41691e50ea21ecc20483d305d6210c1cd8b3902664e2c0bb8247048a44ea2e5c7a7129e172c4d5866d1416080c0ca82232bba2c9c1cd8d908b9726ac4a782810f4e19b40ca83730446172c3139617169d172e33686630b9657744f545cb840a1bb48f29179104620ac41685cb0b921d7c40187b325de17ec8c980f905d620bc6c44989963e5b944f049838c5e161a4a7c7a70cda253cb0b8a9e929f1e9c33689b705021ba44a7898318b1253eb0b8b4f123b4e4c51747a78f4e262452f8ca3129e24745dc494f8f4e297c6518a5d17ea007c4a74a5f93121e9c3338a5d193e24743338a5d0f4e297c64f4a63843a0e7419a842894bb585c52e440d8b721032530c3e12d3d18662dc86190c2617643ad4a5d9312189c6278a01261d26263d3801f14ba2fd44c4892d14c22ee44a7cc790dce253a530ca5d0cce1e9c4c48a5f97ea31dc3338bb70dce007c4a7c5d70e060f4c1fe8a5f0dda07ec4a7498994ba26246514a5dac2e297252fc5d72b221c0c1ff875a94bb313c51289b7142f4e4c5a24983868e0f14b0d47a78f4e260c64849f387ee09aa4dbc6e9079e0cfc00f972707360a0496549998c4621b23d3c7a713320f144db94cd1945)) (q (ReplayFast.packedGroup 6 0xf1c371814b023e046c2b086eb0f7623f41dd86810b6e45cc9f847bb8ac239e412e8e868ac339e412d814b02360d2c4d9835f04ba0e7c45783c70dc616642b08ed50822046c1dd8305023e188c29f95812422194c0408b810fe2122425f4561915e0e7c2cc8e7904b6052c08d811f005e0d2c4d9835f04ba0f1c37186232b0210a41dd841107c61eec630846f0ac24b6c961906b12b931862cc865301022e044ae88868ca70a8432984c2970302044ae8b80928b12fc75f86b48f77166433f87bb08de13d4443c6b5190d1eee1f187bb09a6158441d8081098d1eeeb5e8c29097d107e20f8ae28853386421444858a7e322220fcaa118c22514617434b936639e41af824d115e1b8c1498323066a0a141a581450f76107c07184850b32130c26288870e6a51a2744c66d1cf7199c63b441f830610421a5ce79066a26cc12e88af1cf620a408f811b06963b5441d8531091214dc2db8e8688230f9476a434b9cf226cc73d882902360e7c12a83c704ba48e4126825b06460a4c45786e30b32130c262846f09ea13fc2b0834b0822107c2f181f89d0f321c641866118f9327e333866d193d39ee73c825b005e052a73cc39f22d939de87490b10d76321a1b8d3530106012c1b848ffab4606ec47f4ccb9996342a739cad50cde2b7a4e2d5f11389332e665846c9c7b15c42338e3c9cdf11c4246930c9ccf141c23889c49c9300bc23648af8b3622ba71ec0471a17342c25184a71da13866a9d8ed49bdf1bac4434dd7a8fe0f8452d838c8d1745a43454d89a2d24d54986438f85020e3a6c0ca2d0cde288a40dd1cd1035355e64d80468c83355c320864321c1355e833863f20dd355675e86412da134d676680468d174d543454d31ad1e1a124a8d1c712a134763428687012a15ea685d10d09523b12674c05910c90bbe23382ee99c345249094cd98c9a1102667c4f72b91332e21a8bd4997b00bc00e814a87271b8c4d9834111f90e3e1e3833f0dd20e3c1f5833f0dd20e4a64dcc9b21ad31865188c9904062a82506ca0d18c2080c53e4c9d821615da64dceb909364372649c18b078a1704ab495bf11f21f74b5d4c6587ee46e262ac4771cad0ebe1d786e50d5a53a4a5380e280cf16e40334c278126023c1704c158126023c7a282de97bb186c5ee48ed907e23b40194c09918a1b12505c031065a092c1e18a0a97b32f640e44a8984022a22476c187123e23b2603d297107a561a53ad71114ea2812602d3070fc10bf617e82828c4329c4364426384c6188206dc167266e48a406581e701b506060b2816702460602544ca5704122a224e1c9c328ce4e445d746af90f61aba097d3a1025d22d601488b4875f1b5c1d74c03878a4e8a582c56322a517362de85cc83fb0f0c0fe473982164a9a30fc61f16090e261c4967880cb019439c48d599361a121d4c3a911a9300607896b897f70bb4a194871811e21c2543c0dd2b6d1c2e250870a916b006c45a426f85d209ba434c0f52ce506ae0d5886890b34ea442c484fa9ee213a4e1ca531386082454346dd87861b725fcc1b90a21111e22386d50cb51b7651a94b4875f1b741d791be97e71f740e34bf18442042c36440eb810e03aa5f6c9ef04463682206c59b08192fa61a086e324f65b0412d902097cf0fec1fc87f097cb0fec82296be97c7598426046b58d6a5c3a586c77716192f862c28a0497bf16145cb4a379f7628da5eec6e511f92f6e6518663195122be1cf8e248d5f175c35693c10d5e22ba5ecc11b029d0b6616c933297af05642c94bd398ca198c6344bcfaca2288254bca970cce558a206c6e508192f267579350977f32343318c92952f2a5c3318a9096e7035c5b7866316e5155e2ab856b1096173c2ee95ed0eb52ede10185fa96c7035c5b1866d16c12e1e2499534970b1d7437f4b839daa3db40c182b701c52e0625994d296ff1314263848708dd2df60c78afc96ef063c5ae85b30dba41125aec18f0b692bee822932694f31edc33a4a6587423bb250bc21114e1280e1a792ec93e30cdc15182a111360c2c361436b8bb223121a2c34504b609341b54345879e4aec1b8814706890dae1e78021068a0daa004c0f900110dbe1a1836e91c71b0c90d86c911c610aa2f2c4890bc9248649084c0935702644d5427d84fa0b724efc44d1811275e5eb866717b10ebe2eb83af0e052716413923b1d82128c76449bdab263adc25090da935704d467649938dc244da24bc14d19d90d2e47c818d25c90966b6e808281af096437380d70dc2007c30e92eb253a52ec24b834b0dbe04941fb95d8892f1b8424b498d94b65762497cbd5008d21b63b891c50d521382432d581029520de02980570399142684c8ee121190ff6151837f05390db61fe86a127a9096606b92eb04ba142412c86671696096406b92eb04ba18749db929d0a121ba4140895506da4fcc1ce829115f22a9c97183131c110db694e861d0dc21ba414093f32a8a10d41b6425981ae4bac12e8259169e142606b88650cce2634975823f0a1224bc62a450981ae4bac12f861d253a263443286e1003e1ba414094db12aa4fcc971924f086a0db441b95d310da3afcaa28509024a0e74148962507a6264cacf81fb12e62e7a4c9c13b1eee1aec7a9498d90ca199c51580d725d6097ca5d861d253a1b8400f86e905024fcc21a883711fa2852432c25901ae) (q (ReplayFast.packedGroup 6 0x1b4c5f44361a0420d843718959226e4eb236ec4710a563e2a345c0470366243c79c859b1d9911ae03e816b06ba0d8c235804b0106032c5c0446b80fa0d8c1ae81b30c1605ac36e828b04761a2c0289657008e02cc05d96910c4a16fc733846b0d0d1a2e3718047071e08ec40d868b138a24441da468b847617fc34546dd80fa0d741b2816b053a2fe4a6182d3063b0c7436e4bf980fa06cc1b2829d06c6182c1c780470dc6206c2cd8ecd1a1614ac939481b8b7e2fe428784711d9906ce0b5807d0366206a4bec3cd05c5206e4be881b0c161704af3497d9d02332c305881b079e1b8c0238e8f2042096c4be4e8fa4663a3a665c07d10361b8c0a3835d06ca3a0476f859b08724864233816b008e35dc66586491cf13a3e8a492d89d170434960951f067924965188ae3195a2f1c18989249d0f09ecb694bd5868226cc31182552be62294159832b146a25724bec59b1995206e740860b12fa01f402386e30782408412d92190b3625445ea91492b3e206a740c0470dc60d04487859b1d9a14ac8b496c50c9a4b6a73cc29d17ee196273bc0af00652d565aa8a2c9c7b19c463e4bf98b7e2fe2488d5650ae615d2305c16b00fa182c0d9c2950dc60f041a090210096020c0659327036625d2305c59f1c7a05ac37183c10682244412d86f50c1613fc66580468c17167c71e93d12322011c7668d0b2e32499c017860a9223167c71e86e327a2408465e838f1222011a6aad6b7264d32ae9aa8f390d8131264488c08980706340954bad80360bf25c1d35305262e0a4efc247189219ac4ef4b838ade1b225adc04f2286528c041407d878201f21b8c62b06e1279e9e592c291ff569c19e438f997a3b7a1b8c57b071e024c68e407d8dc601f4ac483708bf311048b59532888b116426b855d2c8110feab28733016e51621b8c07d13660d048b695a3068a093412d81450b6e18a41b88d770b6a10fc68e8683056e136c22290230d8623fc1498a151aaa320a222c437087a05aca4486590b321114a9791f105120a147668401264a56144f3443f80fa26cc1a285b522da097421f8e870b6b062c2de857d09be16d221fc07d068216640a989b3068a0dc46bb816b087e55942b992c10aee221a21fc07d068216640b589b3068a0dc46bb916d04ba568c2db86e3076e069c5ad843f090e192c71e8047052617e25adc65905122d6a329c6290d0515ce070946486e30d0403e89b30ae60dc4ad186950d36194c4489045025e04b465549f5a61e30f2329c08106723bb22b9c07d2b460d041b8816b0dc6194c2b9816b0682054cab28e190dc64f444d983450d4a121c2cc8d81086e10e4ab485771ced194e1db81b383661bd22b9d25d061a51921b8c07d0dc64f4403e83410dc605ac8b689b3068a0974ad185b70b3e194c34c84671706559443b83710ae6342c99289f497070d0403e859f02d6568c4d98c03076e2e0c0d383392b0a2eb2329d3d108ce011c2b888cf087e4b0c5fa4445886e111432c8fd30caa4aec2cc8289050a194a730d3e10b3e2f5272bc5c31f85189606680cf0d610e3e2bd867d01a60e3a223c625088d01a673080691cad3866180833c9b0312fc29785770102130a2f5d0450bd5355e15b8560989319ac3388c48995730f49878c889567148c5594ca5919e011a64fc5951a69233e467910d093a441264dc4c10892113661e93051911091e123844d1899308e34a948497b758b462b4b8782165ba217ec2a305fa0a7a226c44d08a2308a123c44f08a2303203ec16b00fa091c1a0916d04b62f6c06f9045170e45b412d95a30296318464d8c88970f45b412d95a3197a052c12e85690e622ae49088b86993745b412d95a30296318412e8a0898c316e4a3a4a09990e19b463e4411882232aa502c5851411162e740858b1409091e0b5824697e3080c1008bb2935b18a40dd958280fb05ac4d68371019601f45edc3412b462e064ba93269037206c6c04b5596ea056463649ad8682568c8b6825b04ba05ac2cd814b197a3b7c08d932701be122c6ab497d997a3b7c0238cbd0b36244648892671d992446023890f8b36342a40dc6730ce228823f8c96f193517e62fc958516aa19c45ac47bb81ba032c19e460b83264c9a2dbd33724860eda244ca23145210ae3308a2c873f1aa426d868282d705ac1cf8489085623da244c91102d510ae04f890e878f2b7c1e38a2c8823327c5ed41bb92ba19620b5c8af037605ac1eac337248105ae1cf816b2b450f1e6168c57153a4ebc650434b88460a141c6416b83760f540dd8e791366096c12e8255078e0e7c4be88af0dc6052c08d834b0526108c21581fb03d20f8c41d816b0eb65c4c9088411097e12242db8ae307d6284a2dbd211128a2f6a208c60b13590fae6178ca518b64ebc550434b873e39e412e81bb13660f1c1af8255103605ac457825b0296046c1dd82b708221d6c908897d076e20ec26085310912139461041bb873e568c1e388af073e1b8c0dd834b066e4c04a5083eb2c524cb4110438f8c5234748b586b0869739e40dd839f071e09741a5456189ae1a22214c0d71911104e29986868697035c65541bb878e0e7c37181bb26024cb41e3839f0376528498081e9066e2fc20ddce7913660d7c12d824d0ac206ec47c9500837715841e3839f06961b8c214842b0376104a2b0c34b136639e41af824d04b6) (ReplayFast.packedGroup 6 0x17e4261441f82d60114097812d13e909e603483c1136605ac2af85c32c82118422c827911d90fa6034807d097e05ac022812f0dda208c3ef9021025a182a1c7c16b008a04bc71e8046808b1d9c022902107d25234034838f00fa0a44920816b0446107c034838f00fa01148108291248205ac24a823d0d6610e43318783192a2a6c4d48a2b02fe2f0a21cc04520420fa4a468069071e01f41489241052a05ac1e083410872166434543e980fa01a41c7804520420a4491f404580d20e3c022823d00fa32f42468731248215a414b93cd07d112360b58223091a142cb06841e8a1712341e086e323223222246c16b00fa0d94034838f008a08f41a083c1136604b434d83610cfe0ae411d86590dda0c3c411829d0fbe01fc0408891208a2df4305438f87821b8c1c7840f191208f4572438f82d60f041a0807d0872088c2cf838f20420a54acf8a310446167cacf85cb14490e3e03e816b044601141e0834100d21a6c1b0867f047a08ec1b2838f0a16583420f8cbd091a0e3c096859f0cb20c3c14e896f1949142e324829d0902530c28546498ede25bc28540458ece192411e816b00fa0f041a0843900d2521402283650522194c363853d19121bb441588030dba198c64146dd938617ec648468b8446270c77c959f11b1011603e816b00d21924a42823d06820f04810836f0d16408c03f829722de260c4ba853d2bbe01141db468ba04204b40b580690c925214111823d06820f041b79023053a0c3ca61948f083e196637688230fbe27bc2c291e5173d19263b3807d00d2196411e83c10dc6192439886f50d861b0423389890522408465e92b51a69196614a916f12de4082324c06900fa12fc324465384b626cc50188290af6258a324d021047a0e3c65e84c58b3e123c69a448787760ad4b5b446b93da2fc452c423d847a01f403494d50d2a11ac25f9021290a09e42cc8487086e196414784c2897f0a44361423d82d601a434a846b290a08f2235c07d00d21a54a6a9487297101a63b3806884f30d041e089b300fa05ac1b28147028a00842bd8278825f0d041e0818b15f604ba226d02104b609341a083c1136605ac414883f030e559499380b717f9111e744843f98fe198c63c431d868205ac12a82b3063a57ca13cd6d3057209e41b04439a66e4c9c0f983b680d301a420841b386263632034cbd50dc601a40d9902104b64f44b6f8a09191106ce5ea81b28803043447f4361876a0ad420041b382d61b8c0d9823d0782103c50483ea856b0ed40f783ba847b16645f641b38dc60f040d991370b3106ce03e86e3068201a481089b312a20a4414a83c1036605ac11e855d0b7e131424388291406221c9618129264e0eec065867f0c0d08f611191912b8501a65ea836100fa0ad41b1835d036605ac034823d01020a3c07d84b50cb216642e089b32ace51644ae423d83660ad411e827b087209fc03e806906c2051c1b1835d06ca04b40b589b3087616d42cc85c12ace10fc1db81830eb6326a11ec07d056a0d741b2812d02d60a74235823d089221cc226423d856a01f40d9835d06ca08f42608487087726cc21d80208873121c91b93df004108f60b5829d1cf22fdc086848727be08f4010406986c20ad40a3807d06ba0d940d986e3136610ec01084870b6a01a41478b7f0986179c21c86490ca501a60d982b5136601f41b2835d0876008424381470dc6188c0a2816b0cb2196c36a80691cf2020425c89ad088e060c33f95ac80d3121c21d863d092a12fc41e806886c30ad403e83631cad0ad603e8361051e0a5c0d9808100fe0d8c1ae8365025a05ac0a58975004e0ad49088eaf12fa1fa436e881d0cb206ec3458d808fd3009c09692ab0b3206ec345d04518c21a2a36ed327076e41148ec861717d90ad60d9836100fe01f40a580270dc6188c43286d512ea3aac147808106ca05ac29f82b50a7a207425c84bd0aba06ec11185e303f201161e9822313de40b402242b58dc6188c0d9836100fe219436a89750a7e0ad4224812d08990ad6371807d0c4606cc1b0807f10ca1b544ba853f052e02045ea814b01665a842cc8945190d08f6311827b047a0ad4a9c443b8c463a1a1b0c36100b2112409686230dc632f4674897508de1b5429f844c86c301f41b181b30dc60d8421d84c303721302345c9f507d5182e2c28c3c887706cc1b0807d06c60d742db8bd513660d940b586e308e6121c21d8e8b09620a7413f864b0eb6457c9bc81e9025a182c492443b8366121c2398bd5025a05ac21d91810c160fae5188aa115c62f1c10083ea8c171bb441188210fbe1fa4502858516c62f5c619446baaca4b0221dc07d06c60d741b2816b0dc6457c325829d0f7635521b0c1b302d60d842cc84c2808b32440228bbc86c35bac2588bec8367182c1b0807d036610ec14a902127c2051c4b78083019e051c4ac80470922166c467443b8c160d842e083cf00fa06cc0b586e3087653cc3459021049a096c1ad88ed0dd647f221dc36100fa06cc0b58365028e0514023846b1dbe22d4233843b09ae35dc3448f8b0c4a08ec297829d180e3862235c361028a051c1e781b30c161b8c1b8890f03721b74766436180fa11ac1b0829520410d86235836110370954810436180fa11ac345860b2042096c1b0807d06b609340d9860b0dc626cc40d8bb51bdd206e2a984f51f16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd8c097825505990d8e40d812f87360114371812f0ece111c1b184db197a4f3434b871d086217f437a86c1052e0ce44188459199d11ae1118aaf14b22d642358b8e89b7111c1cd8045025e32f434b843108f75af436040bb817627b2235cba308d6026476d4447825e0e6c022831d20410f6e369820a879b166c309412f82d601f426d848904f204bc1ed83cd06c611ea1edc16b00fa136c1e3c27909120f1c61083db088d09e613c8bc489b70f341b292ea879b01f40b5876709120f342cc82232042254414a959e879b01f43b384890ece0e6c05c816b00fa01141e683c7136640844a8824d04b60a54148844d1842111c100884d062628f2223ca83159a31ec9d78c3a878f2a7410083c687b7080454c8661152504be0978756879b2abc52c8b8f13562e7205dc9d313f627244a68a1a81735234486876f017202ec14e80cd06df006c1414369825e36821a1c1e90e0509e65dd8661178104d634286870c52138203ec07d2d4a01141bd807d079a095409a836906864eac13c96a506de0bf40259286826b09e41ed836f02690f6e03e96a50a0601121b7c07d04aa02c4b5641358dc601f41e68279226e04d4464825506de16641ed829717ea408465e924508c200cc4ba811f0a7e111a1edc3db00f909e603e825504f20d048109311035e5ab225fc5e12b3109e603e825504f20b3605a80512d5909e640d807c826b01f412a92ea80fb1d9c03e40eb8dee3f6c341407d826a09e4075869527be4f6c166807c891b157c91f83390c0d116626096db098503ae06b80ea88772244342438f8066137c46142638d2e4df476b86ff0d821d7438e40eb84f204d437180450d2e1b041e082632b4603ac0dc94850ab6011c248838e868b26cc2da8344867f1b9ca6683f7131904e68b683c113660cfc371813884f3035c02286e3068226cc09a8279068a45b40cf824d01d6096c22c4279808a04d48b6824d01d626cc12d844d2b460d043718cbd04f110e65b7866716d9098e37183c1226e03aa09ac39b008a03ac4d981350bfa1a7418e9021025a1bb441187df0b0a30d43318c36826b011407584390e1a011421d8135204208f4131443b8dc60f040759137087217040b581352042096c14a82912a222e9499b93890f6631e45078ac7062621347dd4135808a10e422389b3028e05142bd836506821b8c37286a3026a10ea21cc04501d626cc21c9021049a096c11e8459888e11362eb85b918c21c5a131c66d04c510e637183c101d6103c21c44418c4650e221cc6e3008a32f41a08279a2be111c372972881d703ac13c841f808a0fa61e0822907f626cc1fc86970d8229c4ad1855527b6011c34b86c10b2a3ce41c7c4670fe109e602280eb063a09e4810431d85221c7213cc04501d609e44d983c104520fec34b8145028e15ec68e86830572008426d88c50e3909e602280eb07821b8c37a822909e20f4c34b85c512a209e4329902084f316640b5812d06ca32f49e682790dda20b43d98409063a270a13cc59904f20c766df862f1c9909e637688230fbe2f7a075c0eb15fd067e31486e50d4604d6220865481d701140759021047a0a540b58341026a23bc1e0819f087d098e3318c7e833f23bc131866d11de067c1e983b7076a4cdc15b8a0f0b32567cabf8901170e2fd20adc09f0316000436f40eb936604d40a381450af60d94096816b02b609e418e818b034e06bc1c785990dda208c415882d0fbe31c43a888030f660fa45f08209204e47942fa85fb1df24024b6482eb03c6146407543e987a60ec420485610412162a1c7c13502d60d040ad812d04f20c740c583650876111a18ec12d06820f044d983b707760f4c15c80210b6a1bb4411882d0fbe1ecc2048c7104122f8213cd30f1735056e09a816b0cda09e40d3818b02b616645078c6f0412368213cc15b06820f044d983b707760f4c15c80210b6a19b40cfca0f133e31ba0adc15b0316098a0adc341078226cc1dd82b9004216d41314135826a056c8b6825b06820f041e983b712ea568a09ac3410782056c1e983b702d6011409a8279063a067c810823d2ca2198c3388a97177e1e0c4ce817e833f0d041e083d3076e05e4096838f15124e243b08753033e05cc527815914f50e3e4e38a190ec24dc218ec16b008a270c510898f191a2a444c886ed02fe20ac24a88030bea171cb5f8bf484f30d041e0815b07a60edc336813502d6088c02289c304f24084148823d0366199c569427982f204b43b09389033e1ecc51b4135a66e05ac111813516ae27ac52b8bb10406350c0ac8ba0826b05ac0bc866d1386294c4f48761033e04d45cb41a59386268a0adc16b07821b8c0ad81a504f20c7433696f512e50c761118a211386274446c831319ea24346c641a5834a09e613c866d151225ca13cc9c312e506960d2866d232228420d2d191141d056e0b5822304f20c740ad866d14ae2ab45d88b8d040602643b081a519ea04b4a46902082b72ee44e18baf17121bb42a2815a863b27ac33689e884f305ac37183c123222ea4131c66d174908f61439614825f08241008a8a80d30a5c3644045863a0d044d9804500d209741314069808a05ac0978c8900fa05ac3718045078201a4ac4812f047a0d0437688230fbe0e3c1f4869b06c20ae433f8279083e4084226825b052a10e42248583187910e601786eb0b32) (ReplayFast.packedGroup 6 0x2b02308ca97153e0dec51d455b8cda2d1c59c8a4715ea08145a7817fa2f225cc2e383d32d7d02ee26d80b90176007c33186710ab605fc9ed871d18321844533417f8d663074536893f128205fc4fe460b961e4f6c58a455b97224f6c5c540bb8cc6007c26d80b9008a158405d855b0d2a4f6ca4a966b0845156e331855b0c161a5c38e86c1061e0cb429e8a390e5e2b3a305cb5315b9156e26d8045048a0e846d740bb89b602ec9ed8b53292a2ac205dcbc314aa182c34b82bb0176156a305cbc3074a2aaa2b0c6710cc6007c02285610c164f6c38e8a45166e1846187820523c9182e3598045167a239452588e102fe27922b0c04515f24f6c57940b9817201142b085f98cda2c443368a69271e302a2b0c561008a0e5633685f9072a316435186e505b630e21cad473153e1a8c9e089a70b8e29ec23983948bf32c7c2fac453090515869758c21008a4bac336964d152e51cc5ed40b9803e198c33880b90ac2308c9ed8bd08ac330ac2e78bcc817319c405c8c23008d02e633886630bca2d4c05c8047290a1a5c2b045e5808a2d2c58385cf8d2e5212182c0dd060a10ea26dc4db09e24bac26d85cf008a01acb268a972bba58e22e7ce9509b60114975806b09e216de331866d2c9a525456c458b8bbe1374ad9443981ae10e22b0ca9b15ba156e1228cf88aaf01145a7896b1695142e0228b4489d319b4aad44db81ae011497584db09d2142c33685568a1729d49c644e989b601149758b4f0cda2d1226dc04525d6136c98b869509d202e4285855794024e32285c14d0cc629cc6768c0f0846026454d44db866e011426d92eb0d924c5c29e86950dda20ac401850b166a27745db8a428a17198c5a544db81ae136a281c6ab1ef9136e02292eb09b628049c689dd16365b9452144db89b6036e3368a75271a140a02ec9a701b60172281c66d168e27845938b1f15d2291c9c185c7004a2d3a278c3e7274d13a619483c9283a2f2416e44dba5d60cdc38e9241262e1a5457241d5a7520752244c02914150e7e314839e890f18a46ab44858c52158223fc09113410e661e4839888d7202c3184459808a57fa226c5c117e50bce24c871281b30fa438b407581b20bcc03a4447832a27fa1d4c091075108be078822e888303fc4384423947e2a9caee89d4883f16f4a12917526f61b2c46d440d8566049c86841b387ce0aac6ac961f0fc21a7c0d993e688130acc0fe89bb130214d427443eb8566229451a895d1a610c9e1df83271076108a1f4c091012a16ca1edc83d0f9d0f1e30e8689124e1dc21e0c6830e361c1a1d7c46308b620fa1cdc6970ee10e4e1df83e704510e461f383bf0c3a53b478b842686d30f0c15988d486c7166c30840b5816a0154b56412b85720eac095803286bb16e42d84345819654a21a0c0a528a90cfe260804685b31a8c3b8425ba752051a0d9c52f0a5a1c120cfce9726d905ae26980e282b71bec37e847e82970acc1ed8710828f1aac35480e2828b014c16c413f8dca4f04380865503ee179209cc3ef2bd9036e43d85570bae564410e85ce8177243476986c48103531410285c7027e102203ec55d2d79011606d83c1068201141cd86e9050252748cb81192595016662284531835011606d804506820f044d986e302720164456814702b61b8c06d80450dca0d0409c89b300b222b436f81450b020d0406d86e3033d016606d8bd502d601f406d80450dca04e40a580590b32088ca4c92290c461a8c1c9943700a202ec1b4846a80b3036c3729499197a0d041e089b305b6175c2dc840d29d22f9463083af0eb600cc41480812b2201640848920829704e406d80450dca0d043718cbd088104e681080452b4608f406d411f8aca457206dc0db0dc64f440d9813900fa0f04956825b0736465c06d814b12ea047c242413987824ab412d839b06821b9c1fb94cd027204841c841b387821b8c02281b301b613c437a42798566121a0d9c1b30dc64f4406d4255814e143a0d9c34101b606cc12a96ad262240840578974836701f437180db078244dc1a08599036616dc8c88d6716d2317c0ac8a12836705ac111807d2b46408414a829112a2567c4e989c913da28b450d82050365097634b937d0aaa3022126cb5b0539054e960870481b7036c126815300fa0d14644424d82a60d0406d83cf22da0cfc03e825d068a0d8c8b6825d0dc656c420f40c7818e020a123c9bd008d054e06d824722da09741a0815300fa05ac1f54247848e036c8b6825b04ba09344d9844d07d2091c06d916d04b609344d9844d02d601f406d916d04ba09e41a08153291a166411183690175091e03e8c89048e17141ae80db22da0d040a995a30782096c12e807d02d61b8c243897502960edc08f94e3290a0f1a1aec07d1912091c2e280db22da0d04ad183c1090e0adc12d825d17ea25d434b83b70d820fec41c424787823f0a121c24704850d6e29a86fe8177088c05d42cd90da10dc8e2412f9586303404c8a7681b70e6c022812f01b60d74aa989b3028a051c2bd82cd0e3a10c434b88e70672222436042cd8dc626cc09782cd0736011406d8147079e0d740a2857b02b601f41b292eb0b3248a41ad8b551acd0d8e642835b9902198463d40db903604bc1cd804500fa05ac166902104ba096c14a835b01b6554c18e848917ea1664acf957f170e089a166c90b025f)) (q (ReplayFast.packedGroup 6 0x29821f0c3e101ae0e74765828107da58d4356833708211ab61ce8d2924364f1232fc39d15fd19767da8eb906e651847af8933022646aa329c53b0cbd1926016801904c9189e2978f8a8c171704305434ba8fe0f841df8a5b0695182e37093c48bcb112411f863a8bc758d40a68f4e8bab1874a1b45b78aaa14422b9c83d0a1909e6314897104f1158617488328abb28f409989d28aa7033c26985530c0d15465a686611691152e1a392fa8a7f014cb484503a2d2498428744e9901218c226bcc2f08a6316a265c34707ee4bea230c75b0b350fb61f6882f0e6e298c28180e2888b015c132436d92ba1a12182c6e706da3b5c97f83ff0aa9083e2b78305125500ae00b802b08da576a07bc69726e63b5c37f81f70aa9002606d80f701620024196971a81ef002407b855f0b95076e084890081ef002407b86710cc64bfc55c8add292a17920dec213043206f207bc139001219c4305866301ee07ec06d81db0c461a54a1b86c7061e571207bc671008e04e400486710c16198c02283a10d66138c06d81950b3243a480f86ed01ee20b43d981db0c463f7c34a94d52a861b1c877943709a60c3c3de851b0bc6152c87687d90fae17c43fc876b0d1e073c10782f9080d076e0ed8c82879b224436041bd837a4e6c04a84d318910ab62e180ad281d062605883d10b864cac36e81c88013062406d8009008a04e41d08e23227d062606d841f00124a4c156804503110ab6109860f2b0e134c3ee893b055a4eca0c4c0b107a2170c99581c9023656ecb50859a8013036c09c80450742002471193d08013166c20f80db0aba002426c918122ba118404784d70d5e06248b0413f84ca08d492b4009883e157424a8139008a0e842f780db2526135c31e8623027e43a41e682130432257447f90ef001242c21e6c41f0aba259209fc4d70c46107c94980db027e084c10c895d25b61a1426983ad856e1f7209fc0db078a107c26b81392526036c22280450742170c316813f079a5a8405683ad0ac212d4399891f025a19b49c68b2e879b01142e1846109760eb45ec92d8875b188c02284cb079a0a8a09fd61d274e1ab44d383ad027e2f9a26bc0450b6d062626c85d50bb2457405380e32dfe1b642bd81890a7d108e26b8032883f04e402283a115fd0f3631184cb22f609ec1504399aa4a11b20edc3c50cba1b640ed41a58b860f14a40865c827f12c4971919a8273011402e40d98b7a4f9406c405d803e036c09c81a5079a036c09c81a50652257c2e08653014a01741e59431003e15cc4aa883a80bb19c4316804702721544336805d168e58b49c98bce8273007c06d81a5027257ec211889104220f946ac41398ce2011c0d2855101b604e437688230fbe19b409f8b1127322c7a09fc6ed10461f7c09f93990dda208c3ef866d13f219244969426827f19b462c4139803e04e42748b4682731b9409c813f2c2a4a7c20f8287073113a63368626834b198c338801f01b613a419b931712d61b2434d871114e20f940d244e98cda16dc27884e88b6f18b42db4551803e036c316870d016250742e183cb0aa256f2386c70d0ce2198ca4b896b0e232adca4a8b068e1b1c3433684e989d22d3a386c0db0796170ca18866d0c5a0f9c38087030d46171c5a38b732c5a2f3c8c58bd28e0f134c297964086b722f41ad46fb8a6e14e438246dd823656ea2a8c217042202c4194941d27660ab407184d32af6561c2a888491aee52ca204c4092e351a7e0fb81ef10851a766bb8685057200ca345c95d02d5197626c956882d71a1434182b702d5076e2e184d9286e58045bb81da8cb30464a98465384360f2cade941c8c9327e409d8c0a8c23051c4c04001831616f498496bb000115862b0883e88470accab743cd86620f2c2e083d50436257c68786cd1e4a0f34a1280a52b790f362e0830501c607dc1e641a5866e0f2c98f8a17084d036e02280db0ce20694211860b838a011a211c1a50c161a5431196a91fbe50dc15285cb0abe1b1c1878b331f7a108a305c663003e06944da8c830abe16ec26c83952e1117e68fa86068ae7198c3368ca88acb0d3c12542b587860accb5680af015212140478825109e0ad45f3814709a61a1a220c3c3056657ccb568485011e02bc412884f0ae611021b0c2b306c101d69be8697286e1b6436980751dad158615c884e827f1a8c311813e838b1a5ca4741b3838a06cc7c3455b87a64e9a2abc3bf0b7e1bd436586d107ce452cb8b94e929c21c040f892c50cfe159410e811f0a0e1974213439589b25a5c0fe86d900e9069602280b9047e50bc0d288bb0cda198c3058b10847b179c26141a589b60694201823d0ac2156a11ec6710cc608f41ca8b46847b02e411e85e4834b069426dd12b0171069633886630cda069457a8af315da308c2b041a58172136c03581a5168d136e331866d0aad08f679b8c2329aa1a5414294b8834b1b9411e88f68173011406b92eb09b602e42fc83a1034917e605c92eb0bf2184432495dd144a283c2eb80252c7119262fc86112bba4bac05c8a250bfa283a308d2eb01722d14308964d004a175c59546118bfa2caa2fcc0b925d62a542fc8a97004a175c53f45f9952a221434e8697151e52143d340bb8e6e1b9c0a386ff27aa176c52e40b981ae011405d85f9017202ec02284db25d619b42ad94950c2251cc5f78bdb06f6) (ReplayFast.packedGroup 6 0x1fd40548567055d06ae3eb84d509a216ac04a85bb078600b400c834f035641141dd87f506660aac05482e30b6e16eca6f923f29651f5e2dd83e907290abe1e182df05c61444157887c831b0efc370818c830348a4a9581808f9f257442a4497ac6a125a3e3d3e103ed0c0e2d683028f831f0458f8483a53a112424142618c3a5a5c12882612cb2137c01947c18f822cbc5a08b1f0dda208c3ef9399034a2c423e0cb1f0dda208c3ef8a47274a2782182c30513c11e1e028811b035e05222eac3f70d250c1618289e30012277434b85d525fe10c42f3929c860b211c1824769a8be53123b3d393189d1d86018801d04c91316b2684c48ebb311c6228761157e0acc1bd8c410eba30fc1cd866718851d863b08b95077a1d845ca8c45027230fc9758045047e50bc58c4761988a011458c876118860c4c62387690ece19b461f47698d46199c62047678ee20a94975823f16f51d8662282bb1292311c34b93db18821d7461f861d0d824c3431a84f504151d763318c448eaf4cdc73e952b0b611d363ee87338bae0b6c18687028e631dd443487868e371d343e092808d8f14ec071404b8232012c363435f86be3b0a215c42b2c6e288a215c66308551c5e08c95ba8e2701140a646c7808a053a2a4c4eb0a92010a31dc5550e9118ceb02942e8c4b1b34a1b45fb98ae2f145a68a9d2662325a2f6c7f5120e17b22f4d0571d0907762de818b03b90ea6b6c959c824f0f2497d82b3130207f409384850dae0ee499e853510b645341d445e387920acc4c081fd024e4db429a8625229a09f21c7c191071d080e0998203286915fe2bf8c53270228a22bfc04516911576941895c8aa30c2c11d8d3085df0bbc02344fb8b563f6a262c551168511ee06b8139074111d60459294887748dc018967c87c33a0c767405d96ea01745b743bd868e59b402283e086d7157455243699146085c071436782ea18da08fc749023e17a21a4d30d18522ffa156c21b29fd02d630e9147056618ec1b496950169094e8a3840c83b73f8c899418d866e238c9e240dd87ee1c02063c017018d036604a80d92886037427080cf01be0f3206ec1db031a169406e82ad1cea510c04a825284d3044c7634253a8ea0c920edc0d90c6e19ec360418d8c3a18dc30e9443012a094c379818d03b5094ea21863500b62052119caa1285e292a0edc5b10afe0c920c6c5ab25d60364360867b0cfe025431a843700b6057e41283bc81bb036404a86c90d82479c29a867b0c6a18dc9ec805b01ba16e42d581db0c2903761b5835d049e23e206cd29d25d614a49ec80dd012a08e42b680d906ce08cca5d887d02be046c4c2415f8daa18741a4815f14e2569c0c6415f82be300a0c6c56d031a57540af88910d85063630e818c84674a74975805b0dc2025421b861d069215b425b82530dbe23f42bf85ad046608d412882690ee210ec35f81e7269a070c0cc80d70bc628f21b3c0950a524a749ec843706ce4a74975805b0c3a11d2129c253114d11d641286e1049e23f206cc05b26de51ec12880d886cf08e494e92eb055a0d9c25584750dd506360c688e714e10d9e14282331e6e5bca11cd29d0c3a22ca095c5230d8d037604a861d01ba0ab489488e70f8d0376294929d27b216ac975805b09f610dc30e871b055a025437080dd03d607d42ec952f097212dc09586c30d2a19fca6f920b273a226c11c42d5939a3d2211cc05b047e10dc04a86eb0472229c43e95810ed2567c7a481992c6a50bc4df412ba53a4bac02d861d0dc21afc37a868505aa0134412836702550ab690e86970a664a7436086c327b2178442c421385d21fea0fbc1cd0392046c50e4069abbe01a20bac213009a157c15697030e2501360ba8713009a016c00e821303ee15a455c84c483ef05d4389805700a6173410982b7003a07dc026805b047e024c23d94d5098a14f4538818317fa070c76a81fb18ea17ec3ff879106a62cca262c6330981116e2ac83cc83ef11ec218417584261b8411a8093253a187422d880102ea50ac2b68559056e0ebc53889b717fa07dcac093e508f6131435f930c898b1c7479b86ea82eb084c94e823501260ebc10992ff012608d494e845b047e0f4c1d886c10d321b2418781450fd6070c0968021272e13140ba84070f5a1e441ac8b50898b2f1c9878b9e842713142e083c529be1c4c00e805b00ae014c41b85cd160a086410980930dea11ec44888d2898b0adc38b84c528ae18749908430898b0adc38b8045046a1c4c81b844522f6007402685cd08f653542624717878a024c2e187170aaa1cc40c181cb0e251cc61e294de8e2f0ab497f96d90e2511ee33f847a8e2708d4022826484171a5c9be84310e3a4bfc08685290e261c5c10586d3170a3b5a38bc7bd0bc20fec90e471388624bfc294871d021a011434b96bd026a00c400e94430f7a09941fd80b9078a08a2204c3c307ce10242064711a6221b6cb4b470d88be515a1b0c3c30dc20e5430e970705664ffc242884f104a0c349888a3506c20c0cab946dd848a1b72385c2450c611b760228aea8d8f03c4174870a88fb03e48d087d10576138c07d42a78e8a1ee42c6852308fa0a9a27bc4f70de91ac6ada93e88d5f006472446adaafe511214cc4450531197e29786b087db190c9bf43e187c20d2e1ce834b25d50f861ce8dd70cbe0e741f0814d0436))) (q (q (ReplayFast.packedGroup 6 0x3721d0c02d09110e3e3e08b4c871b1a94b444371892a39821adc6d50781056e2ee815a81d71b4c075431d892a277a173c6e117b90b7e1f483da8427188c1b842078076081c10942db825a5b7a16bc61d27525a5c8a3887d06c25962093c1270bc5094e1e483e704a506c60d88b37034e0dec59e4247936e152a0d8c1a7167a2cec33383a5167103de76b919901ed069e59d81b1167a069c59b824705ae199c59c42d78c3a2cdc34b839b1f1a4ca46bb823b1cde18dc18e8640848f2cf40d38b370cce082c59c41b1834e2cdc3318b34834f2cf446593db034e2cd43368b38834f2cf40d38b390c361b94b7086a317fe14c4975929d1606195c25592e3050a1ad20d3c8cb27b62cf20b5c6a31aed03969e886cd02d502d6370861d06ce0f741d4406d84c202d2033c0450bf500462eb802501ca5644033887b00221cdc373873308c10046036804505ae06c4072959100ce21ec2eb85b90742004418590cf0506006c016859b0ad21d6c25b84bd0962230476e875717ee505416d8305030a5a9a008c04500da0e846e382d701ca56440d880670bae16e4123859b0ad212dc25e84b10eae4a74a0a80110df207bc16d83052d4e069a16dcf611cfe3d5c7ac8f3d08562aca008c1f9030a0c147978f611cfe3d640088f54848f011403683a105ae0394ac8824710f61cd416d95c101c50b6e35582d78bae0b6c1c68704848f175c2dc85290a5e19120d8c7130b72091c36a91bf036250c2123c0e52b2216e42eb94eb10f61ccc16d852f048e46fcb5a81b108fe1d6cac482d58dc22fd2123c6cf048e06c49fd424781ca564403382d50d9e56241e7873301ca56442dc85d70b66222438180672bbe1a7c1e881a785b601b4072959117ee1cdc3998a6481cb21ec2eb85b901ca091c10c81a7237e16cc36a873306b61d32123c71301c903b6076854882a7035c26281530afe04ec215415381ae58ca072cc6505be03942eb87050e061b548df81e510f6051a072c2df0bae1c0c36a91bf266e1c142dc85af0cfe20c4022815305ae01b407282190216040c07e83a1048e12541828ced1eba3d347a88e7f1e5e3d847ac80870a320b9c0f0858d00c90c16b1a80db14010b7e16b8305019a0b7a182c1e900da21ec2eb838f060a21da1c7c2db071b1b548df83b12e2a0b6a16bc06d10f6042416b81e90fd60e3416d809f043d0e360f4806d0bae0c1629a9161043d0b5e08485d70b721c0c38286d5060216bc29a82d682a701b42eb85b9009a0c1408481530786537a0a9ce1902a50c162eb85b9060a16cc2d786d50e060ec48e243058bae0c1438282db0daa46fc1d88770866706a460243058a6a1aac16b82df820601140368a6485af21ec2eb890110ee485c8df42d58ad6166a167c1470d2108e65989385150507d60fa8aa8841f138c05c41d5841e27740ea89e284670134105420f93c6120c4ec41d593b607544f2866d13c20c142fe820a83ab083c0ea89e0841f276c4f285fd0e85075633689e2837b0ef409c4199a446494c2134197832e147c2939118832f445c290912482bf0df40b24145808a0e82059d039080a43e2026c04d0ac61b2419680b3021201342df86e10c3a158c37a93a90c6a541c36081bd08ba0f34b8481e903ca0512059c61d009a16fc2b193a9292202cc19686352a0e1b0419c845d25fe0f343cf96d903e25c240a2c67f02bd02cea09804dad5601349d486c90ade187431a92eb047e1c7492081450b8216e4304860d25c2065c14a81d5047202cc1078ed5033208ca11cc365162d07569758295050e187431a83c70e3a51241d88045162e0b520cbc04d2482187431a8145262616e41e386c90c12170436193a90ade22440e7871d25d63cdc370819728920ec4b9a86eb071a0a240228b170471065e02686c90ade0514304861d1e4a490431a85c125c2183479b8491010657c40cb8eb91616437425089c0828b1b8430e86f5028a1a241d3804d24823cdc38e93130dbe1b0c9d486c90ade22441d581d508521baa157c9fb1d1a272211cc65d216107562ec85b2828b013430e8635248222ca026c61d275201340a294850c6a15a406c86992e0a1fac2dc861506721e7a0a2c239009b535498686990c3a18d492a92eb0d120b3c0268145050a08fc34b830f008a3c5c0a68dc7139a33b43a38f5b07da3d6208fc3e5279102a64db939c80eb02a403a81d4815302a408f42ab8dea1b441da411f8b761364a1496cb26765acc3448687071e063c36c869b112215542d780a3023d07d636e8b708153136405441ab8de21b7a054c5bb0356031437a93c5074e0eac2d992e50daa15f405487490a1e158c2af856723f25b04236804f05ae241c0fa85e10b2a02ce0cc959f139502a62dd80a90356031437a83ab0b664b942be82ab0ede0abc059860700aa158c2af8c9e85af4b9436c9436855f03fc2b386c8855714dc246848a8357024c2dd86cf0de21b443658b5d0b5e06ac155874883571b3c2dd85af16ba1b2c36886f1012606ac155c5630aaa53a489441ab8d9e55a405485bb0bf102a62dd83c30fae06ac5bb94df2d36305419682af05c60b7405482ab120e155436242af835616ec1e186f529be5a6c60a8b770fae0abc15582d70c750abe19686d10786305416f94ab01521e7c36141ab8fae0f0c2dd85ab09a206ac37a83c30da20cb482293e90776) (ReplayFast.packedGroup 6 0x3782134c2bb06ee09a4155828b1aa237e46cc8d72855737146e98bf71bb90a6e03a81d7033a03a4039871f0e8a00fc8f1872300be149c23a8333287a0bdc17c84070f5e1e740bd837704d20a6c1558dcb238e3522155c2ab055e0a2c6f042af87620a2c6b942ab851637e214dce111bc60ec46ba4253ac6a035c18241a38e0a4c342d086f4826f1c1439a8614818b0f2c1f28183023e071c0e488b726be26ea05ac1a314461b8405a80c5142502d605a89ed1462068c511804504a604dc157851d092d04de05a89ed0346288c37081371425068e51880b513da068c516826187ce1984111d3a70afd07c61f383cb08120acc8688981014a0ee40f88146834728c405a806b13d902d605a8a12834317949a340b5940e28c40088a1b080601140ea8599016a28c420189f3028a389205ac9c9044605349b140b19626292404c8aa4811b053405895bc80eb01d4411829a81170ad4220408789a61c1c3414085a8ee02e203ac085011a01d40438931072a251c043c08d00ea068405a8087011625b4044c0d70011021e044875f010e24d402288b9134a077443a40b580ea02d431681a3126902d6044875f010e55d404582ab134a21fa045c085072901d613092eb047e0b2c1648089010e02d43bf808b10c208fc1628045061e1e443af825f00ea22e449a89a506b20b6c43a4075849e097c044875f010a021c03a897711ae136447c89a52ad2222a03ac0890c3a1d7c05a8087009a18d438e870d00ea4bbc4d281b080eb01d443f42cb84c218743bf875f016a021c0458931113221841628953061e01343ae863525de1c74386887884c31dfc043808b04c20d84130877f016a0684043808b059241ec43080451172231c03a87c08593225c2b78089113a1d7c04389a5034a21aa130c77f016a021c04588a1126e21844b68075132102363e4877f016a0234043808b064e098416592eb11422184164899109de0c3c29e937313350b2e3c8877f047e0b2c022835311250986271836f047e09821b7c1a125d602e40ee896c84c3138c3c8804506a602144668261118d0c9e3e481a10a920dbc193841e86c3226483d856a864f256c00889468557011446340b5816a0a6e37681a0816b0d8441182ab016a0c9c1c980450ebe103414d4549811a021c98e440d837a068214dc089010e23344a589a50536220a1c9c1a112da259c09c4327834206f44c840b5808a208c3c8834b081a55dc3c880b500ea581c46340b58c3a02d437093c50112021c045851d064e510c1c985490b4a3ba21c9c3270cfe4c5a193c0b50a3a4bac30e94d50d061e0c867929d064e4e5c437924c816b01341c980b4881b581c46b42ab86c216a42cb85b7079202141f38409056610344dd81b5055516de0d0813913360114b0588e48597021c04582ca8b2f068409c85971142227441187c90b56225c97c889f002222aa2d5c6e1026d165e2d580450b2d16ae0d0813910461dfc043808b059608fc2d585b70efe022c04382cb047e068409c87c90f2202e497583cb0b7a24dc1aa818b25f204b40e3821b12fd16de411877f0116021c165823f034204e43c892eb06aa0694441813310b916ae975896c8b2f068409c88230efe021c0458597119916a61de836186c20dbe06b81a086c30dbc043808b06c222547fa8909076a1e042cbd60505950d8604285971212451c1b0806d1209165e0d080db03ba24122b7c045112515ae02288be834701b449b41a18346244c2b789b10ad6223c043808b0b2e22a443087850eca06822cbc97b0ade26c4042808d010e165c3b187cd13720e54008893d25ea261a2cbc1a3122615ac44781a18112021c0d0820110cd15be4bd856b111e068c489856f130e4bbc03a893d0ec61f34046808709de14f497f89b88adf25ec00889b88ad725ec2b588fb13e626e22b5c97b03460dcc044818b028a35d22aad0cd203a10148574533906219021f1c4f926450f5698882b3069e0ee41fd82ce86df0114458421384265a5a0d1c1a3008a231c42b9381128d0c9e046808724d23bfa0d1c1a313710a6e0c585bd07960214044808d010e022c9e294830da235bc6bc8cf10a66122433f80ff02021b120d1c045077e0f9c2d481a3111e062cab4809f077219fc38041a391ba022404381a312ad02b62e196410a2202b4211418d9a6e349435c8d3c81ab0cdc06a86c9077e52841f283e32602042cab58a71031a0c9c2aa859708ce14ac86b90dd0932011a06ac3bd07aa25ac19b86c90d8627c45c1856f0d36020c1b7829a81a7024c04a80d301aa59922b3ca6b171e081460d4553819a032c3104423812a108a2a4c6852e021a22298cbc5192e510454e4521842256e226acd290de913460f586c6891b0264785448990760eda23fd52b02be1b7a101c09904051186236805505c5018e031926a88bb56a49224439808a0e3a214c4390cda10a45b9443988ba10e40ac8c6288bb198c3338439085305645e943ed87a20114262813b07b50fa6b158a9287b72f6cb18963287a310ac5138a1f079f19b42bf43438bba0d0caf142ff908a038c38082ff0d890f367c18e9d02da3cfa1e3c5450ff90f0602281f68667075c29391ca83530ccc0d488f4876b461cb0343ab847e5342036d3a900d90cce0f28332874f16fc2a9434187a20d021afc1012d19057e091815e823b04741af40dd8dce)) (q (ReplayFast.packedGroup 6 0x1ce28f85230576171c074816700e6069c7d68fd10cfe3e9415f82bd1dce08c47c841a7834e3e9cb408fa8834f069c7e282738962493c0898fbe834f0a6c0bdc17b0cfe3e820bdc2bb057e0af477182311f1d01ce0b380e90a3e148c0d38273055205ec03990ac82f719fc0bd42a9880658ec2aa90d91c3612c413a8f39071233620bdc17b1dea0a6e21e827482f70254201963b057604041f1922f003a09d40bd901a84eb12c4a6b42738576439433f8f11209608c602983e2834f059c074851f0a26069c11890c704e6429c049830704ea042c080903d1e46101401f90fd23d23dd213ad22f241a53c487e42739cbe100c15f82bd1e46416c0478101245e43f4202903d03ce48f492342318462382201fc171007d09a608591628463148c28f81c30b8e08c421e867f012a100c33d826909f25a5413a8f15080a3be408581e7044e0db403e847084d30aec33f8403185209a415e827304ea3c542028ef90216079c10f93e502c509d61c08144822b296c08a8ef084e7025415d810107c650ac9178019209e498ca774269812a3c1408083e3245e006493185088463148c28f81c3087a19fc0608513033612ac245419b812e3bec15f909d25ba1c7c3aa819b04573d3c106c11928a1066e9eb8a5b1fd9027604b8efb057e00dc27184f52d2a427496e87210e5a02740ca944925463fb40cd8f4e8387445486081c31e3e0afc33f90a283870aec1f180530cfe415415e90a2834f059c07484030a3e148cb1d81a70386471c33d90bd21e6101481841c38962191c2ff41a7880658ec28f81a7038612c479c916902be19346cd85868387100cb1d91c70a46409428f903114b605147f08373070a19fc806881f2029069e201851f034e070c0a283852b8d05ee202817b21e5070e20191c7096201cc32694d7080a070c8b48e332579069e0d384b126a9069e8e3851f0a46069c85e840521e5069e20191c70a4605ec52d81450a463fbc8598373070a418c33f881f211105ee20282bb02f63c4c1f180530cfe413415e909482f70afc33f909482cf03a428f85230a32144c2e3816702f6083486d81a72b350836418814321c505ee05e80c30a2605ec87190c5222639743268647238e004c87d81e7080a40ea0bdc17b21d2432488d8e650c9a191c0eb90ff080a40fc0f3801283af0e040f9838913cd05ee0bd90db034f42fc72991c70cf643d4202903324464774931417b8c7a100c03786510c9a191c9719169092a05ec01e80770e3e1c9c8d987b7034e070c15041a786e6069c13a831320c9070e924847e834f035c33b417ba172435472391c7002643c40f384052055059e7d58fd71f9e3f1c418863d0ca23e5c0a091b30e3e4b749718fc08227129c02340e98806147c2918519017a144c15d8bf701d2044c7e78fc7087a4b8cb3e916910623f047cb84950c7a00f403b871f236605068e1867f1f45044e15d8bf70a3e148c28c80bd0a26044c86d90e3087a45a441892e32cfa125431e90d51b8e00f4098c0770e3e46cc8e1867f2121044e15d8bf70a3e148c28c8513052204c40a081130f761a540a1c8310926397401792bd02c9044e52d81fb06020aec5fb91c123d6059c08980ff038605c477780d71391050618082bb17ee148c28c85132b36007c829814101c603fc78e82c10cfe42820a0c2bb17ee414c03780cb0cfe42841608f1d2846209c19f413186020aec5fb81312066007cb3a413197ee04c40f387bb20761a54418413182be0c048e0816702c604241c381251b3a4b0ca994113a3d6059c0b18f731a6e19ec8ee40e98576100c5fb85191fae0aec2018bf70a3243a42e3851f224e025418085132cea185c81f80e901ae0aec022829120ba02d410481a7048a4bac64740e98a320aec5fb814521d101ce258916929ae42bc6ff802f2599018e00a8f9d210e49f483f400f80c6003c098845680c701d40a1844b0e1100fe14d81d7033a03a403987250ed608342f8871f0f6a1e848eb803f23c6100c3918ea30576017c0bd811325a2018c0a0822b04d235cc11882ab0cfe380428f84cf085a10ccb3e8dfc84631e8417a87ef07be08c46a842698f422fdc6be828b1ba60bd43f783df058a08c61b993368457075c074819d1d4601cc38f803f23c6100c392876b041a17c414d817b02264b4403182bb1c422fdc6fa4141857608ac5fb81411c4108ae6f082f12ce20f7c154852306e608ac1188dfd246e0aaa0a0c2bb17ee37ac16082911b75018e8eb82bb1c5a383c6c180631be20b041788dc305520a141188ddc80c701d40488e6b021a0bec1458ddd00c61fbc28982c503da038a089c07502f60a6c0ce80730e4a1dac0eb80e9041a1c7c3a28ea3007e478c02f8113057e0c448d693650b9205740a0827304d2360c1d88e4084e737946b88d991a9909a633f8e35076235ea0a0ce2d1bc619fc70e41138536075c0ce80e900e61c943b5820d0be23a8c01f91e308060aec0898e211bea2fdc716411383ae067407480730e4a1dac1068ea3007e478c20387af0fda1e743d687df0efe05ec14d85f10e421cb493887410e3e1fcc8d9874508060aec13482af022609cc71c8bf71c81044e03a819d007e044c0a1814124ca160c225936684e701d415d837924020b1c13992af0186174c2c9847708f24b3c08891db058b35ac5fb8d62855f37e46b9924b0762) (q (ReplayFast.packedGroup 6 0x3dd408c934c813b079c4294093860e19f4049810111d648340f6903d200248d47ba8051008a04640a740638576471485382bf057a3c8c82d8053008a04fa006c67b0cfe148c28f81c300de018c05e800d013902f633d867f017902767838efb1e22406401f822a80c710f415d8231236d00360608f11013a018c27a84d91e324b7438f80bd1df20034778812103da36643499336801b3c1477d92351e9e47a49518f15032a003205ec0950216079c1b6883080c73bec15d80631e324a7496e80b30e3e3d3c3aa8114813b02f4060809d0336018e25588b2802b01cc009800f0a3e148c29380bd0a260aec2e380e9017e005403190ef2246432c09881411e4e059c82181e7083a1bd427b8ce10b7a30a20a0c35f2c8605020b3c52721de00fc1618f7b041a417a0a0c6c3123104c687780950262410c08581e704d24834a0f8163087a4f9403e9168826304c40908119200e48d47bd413182ca0dcc1c2837d070e421c09886d90cae4d82098c0950dbe16443118681006a11c4855849524a1018e291852705765a0486186c300c658ec81c829b02ca149c291968121c20aecb1d903921860a6c037838502623c84118829c8263149c29190e1007e0b0c0988f7080c7144c03185272d02148c8709039073a4cdc7ff82bb053648d47b895191e420b0c098d45120b1018e307810b03ce503427b8576802b149c291801300e6171c28f80e9012a003c28982bb0262438489180150d660cdcb1d903900c63dc4a8c8f21008a0a4438b905922124b5406b922880c748d47ff81ed1189005603985270a4604c487091230026171c28f80e9017e144c15d8015083613dc0dc9368802b149c29190e1224604342e3851f01d2025405e85130f7647443de801500c60a4481c8771214a06ec82c829b007605a41b980d7194e4942098c5270a46004c03985c70a3e03a405f85132d0243bc09881408287108420d84f718520f5c9b44141ad02043404a814108420c8c20d92a510c613dcb4383450c3230a20a0c2bb08021b6c36986232a6504c698b828b028a3edc41840e9a25a439c0cb8e630962069a05fce712d02396a039c0130a3e148c29380731faa3f74b408fcc80e7004c28f80731fa2171c7e2851f04e501ce0098523057602540398fc91aba3ec40bd8fa717ee1cd435f841b09ee06e41a240739062004c05e85130b8e18f43288073007203a47cc927900ee1c7c8d991c3017d03a6b40801280e701ccb408fb480e710f415d96811aca3cd4a8c8ee700e63eb415f80bf8cfe3e92039c09505762fdc39a841b082a108414884f703f219fc27085a500e502cea28836524b501ce15d8a3317ee4a945518d4a8027003c28f85230a32149c05e80131fae3f3c7ec8fc7087a02cc799883100e600dc01e8ee51f8213f425695e4816714642938fd90a463f1c28f8fcf017a00e441880738c7a19447cb9169028212548d440138026148c28c911b0a3e449c21e8e650a4e44c4874883103ae59f4326864721fe420c7328a5b08fe400c1b991a30cfe42a2009c51f0a32144c15d801300e645a4248848b11a2438c72e864d0c8e4af423f40738a46146429390db0166447a009c5230a3201cc00990db0167566c8e38a5b21ea3ff40598373070a19fc83c91a3214102ce52d8ffd2452488c7b592352065004e03984950a3e146405e84ad0026438c86a843d106200f4b3e863d0262371a009c4ad092a147c28c80bd0186144c0a1863d0c9a191c32880131cba442c840847f007a0dccb378076802712b424a80950a26146428f81430ca2191c326863d02be296c8e380bd0cfe1a5435380b30d9e54ac0098373017e41cc83890611fce00f43d183d8817f0dcc05f8ff71fd600f48d48276817f032c1b9806f230a0cf405f908b212e405c84d40bf84ee1dcc8d987a50e3e0f6485a92dd21e102ce8e3815f0a26146428f81430ca203049618e371bd21dec6e840738a3e148c28c85270a2639a4875911f0286296c0af80b3200a192c7db922924463de491a9040801f147c29185190a4e144c2018073001e39a47ec90eb223e050c0af80b30c963edc0a240b38daa1b64a9583850cad003e039851f0a46149c074800f225e448c8b485230a4e003c89190ef0a3e44bc05e80c3057612542559111007a01dc38f91b301660464a8c8f2728a2417c16190cb0516421c94c87fa8167003c2938523224612ac28f912f087a43bc20182bb0b8e3dec05982311e4e00fc821810b03ce087c113856900fa4f940a2929d241e3edc1f640b38a4e003c05e84950a46448c2559111007a01dc39387b700de417c31780b321960c4c15e86750cf242ac31e80d726a102ce293905f017a125429191230956444401e80770e3e46cc28f912f21de030c1459087045a193c138400f8806148c29380bf017a030c15d85c72c76059c24a84b1096e438481c8197221200f403b871f0e4246cc3b687410536476c05990c305523dc401f81711e420d7c27c8231008a4a740ca81d520b20904122800f13ed0aa6145907f24520dcc3fd829120b10a6e29185c7032e149c00c811907c63dc401f8f2082cf147c29185270b8e059c87381971cc6069e76c92cc82cf148c29382bb22d2069c790923302cd069e293852322d2100cb1d9039007e3dc4022871702cf044c88440e980e6149c7ee85230a4e3f3428f96811fa9) (ReplayFast.packedGroup 6 0x31437083cb0dea1b5c8a581ad072103160f882230422032c2e180c4819707c41e5822304220fc4212852101be032c0688137066e0a2c14b83450452216c2cc96152dd249d41774223844608a606b81390dca0454039866b18ed088e09b811512350836a72870281d71c043829395073e03aa0e8c5372b6504de0f8821b0b8203140f883e704361704428895f03a2176c09b420b892a01ca0fcd4b308c107c61de8139022a29fc1de8139022a011459595dd141d075e9bd9431028e212c38041d1922a56e208ac04503a200441f383bf04520454351964d07da4e3208ac3e7077e07440088229008a1c0408a86e5013e02e4895964c83a31b841ee80110b32074402281d5829a34ea0e8c5ab00da011427880d914e6199c53a41c386ce0ea20ddd57f241906e60f49492834f064457e419b878624e44cb8901044a1ac41fa83b683331bb441187df06122c720cbc199032e318a0ccc19b0332132c635419b8336107c2bf4199958a01140cc8b24832f065cabb8ac4833731740088c6a833306641a9948b047e4bac63141998f3220b4376857e832f06640cb8c6883330aec06c8c6a832f15fc0228b250cda18cc631413181f214640984175973a035c0b3cb9d02ce2e6c0ba867316f105d65ce817502ce2e6c48192eb1082097c127866717262e645cf817b869e0b9a0bacb9f173a2e5c20f80111725059e0b38b9f02d355dc06c4167973a2e5c0b386631731059e48193db173d0366022839b01b24bac0ba814c81b357f4a2186972bfa18749d492eb0c6a1b040b3871d064a13d42948a03118a07cc06c41678c6a179c36041658d46186c1a383f706b64cfa03ac0750e61058e03a847c82bf01d4600414b80ea0bca032c07500c9052603a8bfa828701d40e8414180ea1f4209fc0750f8504c603a873c824f01d48d041258a761bf4b4c4123a82a02d208ac625232103765088045165e4e0461c4073802a01cc0448c85002a01cc044804501ba011c5988c7b1876071460b814b08a62b3412284e881bb011ca8a81150861024e35083210d850226049806b0111024e049808881830efc1f382ac8127024c09c80dd18f1024e1df89790999022604980c1008e07140448c788183024cb8180468127024c02380c10466030406ed2eb047e0114a178b2e8183011405f8b2f1596525463c40bf8d2e5214105409381260dec0a5843e8127132c975825105ae4a72039c0732aee005403980930cda0dec73d40a987ce07c41bd812681270054039957718f619841bd857e80e70054039809301522fac5d580bf01ba2b340608770822b187494e932927b103765d580dd0c3a471494e93292e09037656680c1854a58140ed40bf959a2eac0398c7b299219841e982228153005404980730152011c06080bf0cda1a8c73d40bfa5d608fc30e929d0d464ca416682a5017d030606e866d01822e945b383130cce31dcb0a82670ab61eac1bb40c1a5d618749868771047e4ca461482a5134e02fe1da87810cce44cc5d340a9802a2ad43368ac70cce4a74564845f0dca1a8c1a44093808e005404983e7077e4bac12794ff015202f6b0f83e70dc218749e293290b8a180410e825b0e0902a698f83af2539024e00a809318f6005433384f118ed024e049813904c1024e1ce86e711ed01ce0228b3116020114336866700e62cac596944d0dca0d22039c0450cce1a8c59640638b1e4d1a00aca15187a01149c08b328027004c2938519223d004e88e851b2249003e00782c10586377a007cda9057e36aa006c06f0a3e148c28982bb0b8e003c0098073002a003435f810d008a018c04980a921b212c413a85750062007430f82652d060a7a054c10d05760c040228bf7012a5a044449675245e07b480d969d1fe248d47ac81192a323c2c979814900ae412433f82c1211d024e0868301008a2fdc03790dd21ca0254444843d2cea48bc0f6969d203e3fcc91a967d1ebe0a7c08c951900ae4bcc0a440638d7e0aec5fb8421082a4c7c148828b073a018c04986ef1cbe36f4309867f123237b41608d1481272fdc08686bf0602105498f828b073a018c049885b004e4534323847e81274cdc20d8421021a01bc36a8093028613dc9b4857506ba08f2049d337207a400491a92291ee9018e99b841b0842043435f8301007e009c36a86cb02ca48a401780632062024c7fd406389ee02fc3049368804f216c963400d8a46171c289851f001a009cb408063022a19fc33d80c1017a02540b18a5b019602a208ac5230b8e147c013968100c619fc33d80c1017a0592074c6f1084e492205ec2bb0032048c09283e3017a1b7a060c6d5070e051499b8165005e02fc3798198817f16c42cc807d0b3502f66868de7057e37ea031c67f215a0aec8478ef5057a08c4824402780de009c86c96830541009e01f90bd00c6009c00c81110246049409081191ff63da405e8387244648d481840bd9ca20aec36f867d213e0afc78d810124665a449179101032a43cc94887590e464b72031c03f217a39448ed90f300c6296c0af926302ca3fec8188373070a0e1c83b923123463da484f94510cfa414436f82c322be3c6c8c485b2813b54c40a64093a46a3da2031c03f003a476c52d92631ff640c49188f691daa053a01fc4b10b35003628f852303860034863851300c6024c79182c320b6027481e8045007e))))) (q (q (q (ReplayFast.packedGroup 6 0x1fd2040c0112aee0dec1058bf48013027c0408011010a01143728009009a024c1c74009813e002404280890dca01140688b0f0bea2cfa068c09f0102021437280452c9a19ac2e78046813f020400881148013021404080090022011459840098102021400886e7008a027c00440c5808a2caa004c0091655027e02286e501020214026838f0022024e3338b2c810b021431986cb0dce02040088089010a024c004810a8127024c042808901020044a1786ed10461f7c04f8c132a3601ca04fc6ed10461f7c3178582812718cc042c085011202d409d8062810b020436980850d2e1a0c04985bf0ac6134ca0d81c506c60972049c0850d2e0204a4286e5010a1b4c34b86831062024c2bf80470486119c23b8e44810b1b940428bf4812702040088c5e811302040088c3b0102022402680110dca082c4eb87a70ce63142044c081002230ec0408011186a172c042c0810022082a040c6e70126107c0408089010a03ac61a40858126020437688230f221b9c042841f01120d4c11f80b9013e30d2044c0930c66021604980810dce107c372804516362c7406c8667071d020604986e5008a020435980c52c9a024c373841f018a1b9404080850cce322a042c0930dce107c06280810dda208c06880890fbe1614a8d812d00e620ac401877703f6208c3c8940b0109022637688230f22021404f8c1281031b9c049841f011200bc02287c1036203645958af10dda20ac41688030f66027c0408a428113024c373841f01a21bb441187910fbe0314044809f01090226609951b011103463738093083e03443698045025e03641c792fd026f1e443ef8583288e0d4a06cc74301b104be07580450d962cac085d38f27a229fa068c6e7012603ac20f86e51cf603162418093822a03ac08a80c50dce03445b28b6b16be042c5ba85450dce024c5ac8501013e2942049c6e701262dc42c7931b0ffe1ddc0fd839082171b9c5af809316e21b4c08540938dce1b942bf862d08a64e6433087e316ea201c318823f03ea06cc1d0832d01260a0c22c40d18dca15fc097819f192e0344097875d0da618d42248136833f04bc369819f0216323a0cfc12f18361d74062805927321f8c403870b0e862b42097c0c5022a067c09781a3013e29da0d1c9170169067e06293810169030636986d7018104de2c187e70f32581c062412f818a0454618812f12d21b4c36a813718da1a5c34184dd0e3a23149a584bf14f904de2c18c110daa1f8c3ef87cd0ffe203c87b87770992171cabc8a0c825f30442248453253a319a08ac6e50afe04543328072822b1b942bf86d318f601cc33493b701b23212085d3b701b103f60398acd17562a0c2a383130e5d032e3378072818b1b942bf8045018a0e3c0658661168503ae36986d5286e1bdc65f40cb818a01141c786e50da62c8446f81b101964bac94e88412652093c12f844916261f2c98d854509921ffc59885f30b8e069a065cb290afe16546c48c551611031602283a5018a03645a140c5808a2c84372857f0da61a5c34184c90cca2c240e292ff1626592429e95132731030697d86f9114902de3b0845c80d713c4017806b2b56105c05b80c10422051c38080c5013e317a062c1fb00d60e7401780b50182086c20b80b72b5608440a387050b8e032c06280eb16ea2dac5af87770ffe1f7c9f78b6481d701ac1ce802f016a030410d8417016e56ac10881470e0a171c06580c501d6462c60640eb80d600bc05a815903f60e742bf80c10436105c05b95ab0422051c38086cb0e0a171c06580c52446107421080eb0b7a177c0d181d7193a03f47d58fd90d6e325c6508adf27fa522a07ec0fd2702315a075c06b0182086c20b80b72b5608440a380ea81fb1514068c661191d0316017804516522bac0628b1281970cec07540c5808a06c41e3838e818302dc035841d082e56ac0608215028e1c0438286cb2281030605b961f044102de035839d244600bc05a8421008a08740859373016e2ca41c781b115d62c4c2a281590b323f5a05bc06b0842042c9b980fd042e56ac054802f008a02d49c0812f092d01ae05b92eb00d60a4cb08406b808a00bc05a80b7069652ecb79929d0afe01ac150833524460304354825b042208541a2859928c25ba458b40c18a664c3205bc02f0afe02dc1e496130652599c97b83ef07e23bb4081884b028e0ac414186411062074205bc02f0afe01ac0228bf52c22106405b8761050a0a4c6e386430182037c10a834509260fb426093cd1eb1030619a801f028e218c37d8640816f007cb08885f066a00bc0358adb018202dc07d8bac8183007c42f841906460cd4017857f018208ec6e3829f0c86031432087050df61fda062c06b17ea308400f802f028e19fc1088215068a13941f484af0919030600f84e70dae5c5a05ed17b088a33b2017c0bd018a4ea48c1855707ce00bc08a8929072102f6062802f07ce4c7ca708701017a09b41c8821709a102f606292eb017a1b8408a85c5278902f601783e7041a538498f80c5077e045406085dd150e038c10e8390805f00bc1c880c4805f032c10a821b0dae045405e802f0326452a05ec0bd018a0344975825f0da611a431a40bd818a032c10d81150179034606280cb077e264a065c0c501961b5c8a5819f261a0454b8b86e50722587c05e960310a616746c4892e8197) (ReplayFast.packedGroup 6 0x9c72184a719be395414685950cb62fd4582831c814b0becb29800b0dde140c8b488171e7253548e940298016011c25080970016011c37786e1093212740148e4719ca024623386af116a013c2b940298016011c24c8473012e1bbc37086cd0d961bc4371810d004e33746d98e4b051a1654af7860f0cb6373469781cd1b2a190c0ce873e804f043417d965300161b8436686cb0da21bc423384f50d0600a439a86bf17ee120441d8215208a109414580268103002c04082c10b3636f2040c00b0b3637b2005d6530015010e04080a68017125437786e10dc6029465c828b05220a5c055800b029a094c68f8d211a36331c01d80ef02de01dc0488d390e3e471c2cc91b31a5a3acc17a8373183e39f469984b10c29002e0528cb9052e02ac14584950dde1b8c0ca8043199a02b452d8cc90016339c08d81af0b3256ec66296a10bde02ec66e84c119ca185407693cf0a2a338a056ccb9052e0a2c0218cd3014a0a4466880ab0dde1b8436686cb0da21bc437186cf287e0724a2d80ad01fe332467385990176185405f865b0cae194c25683010f3e3374071839719b618bcb5a837516cd02fe37086e324ee337c321857f032e035c23d815916d902ee66986e10d9a1b2c25885690192337a021c195014a32e405582910516125437086cd0d96010c6c28d87017602b46a08d9f0b3202fc6b680c501e6367425885691b2e032632d8643085215fa062c11703b246ec96440bf8b3202b46a086e328b600ec1168195092a1bbc08d81af2b7633ccb508d95280e039c31784550e3e1c846cd91b30e5a13eca9b809b0c2a364c15d810d0ad2105496040bb8dde1bc468d81c702da296c6a04043814a32e405586ef0de205bc0b88043038e296c68c4043814a32e4055816f01de065414884950de21b8ca2d80ad1aca35142cc92c90e3e1c843aa872d0176046c0d795bb19de356c317804308aa35846af8603000201f205dc1950dde1bc437195311a7e04440be40ad8dde1bc43718a5b0cb102ae05a80090dc61b8404ec47b1449020666b8d8f0dde1bc4371808102e207b426a81190139029e6c786ef0de2335c040817123d61352052ccb902121b34368828b0842051405380ab2b4e02ec05287dc8157042436586d12daa507c0dd81e9072d029e210814502121b2c36891cf257e0e5a052c0a507d60cf2014c0df019e038436687350051029606f80cf08b5027e3708c89083e31f2040c0811aa5024637086e304a63462043c1090449020666b816f1b1d00a64448682802f12a47234009808a020400b80290012098c2628a97271e0f6a040d2eb047e01140148169285e020433381988053002401486a3261a021c8b48bfe810f0b6435193df289e51349da82350692118c0bd88008053035c0148045005e005c06d86a327be021c0238009285e1bb411f8823105a02e43c887b32c3a0adc04880f70ce6312a048c0db02ce532c5294029808a00bc00b80db005206c4b7d817f15e1021e00b8029010e585c376882b10060dec022802f01b602e411f80bf010250bc0d896fb1619021e24a892300e5005e00b81a500e6027c9758495002e170c04883c5012600a4043816b073205ac1c686230b864ddc1e28095014e1a2c2bc83fb111a1442043c495013e035c1e28091012a005c2e180290126023c01780a5010e0064b5d86ad0159021e1e280a70b864ddc04a8087069e554c1dd80ab01c9029e2e180a72a060722055c5c3028e19fc12a40878b864ddc2bd869d0d56021a04ac34d2e71021e2e193770af6021c04a85790159029624a809f01ae024c04880170b8600a4975808f078a00bca92846d243222d421b86af073e121c6bb80950af20dc49cd409f802e02441e28237011e01142e181cb2952099200bc0910126023c1e28009008a029411f8017046e027c370861d04be02ac0398673010102ae2da882511f9027e04883c5014a08dc047804522f611142e6809e814b024406b8029083e023c1e2804525d6027c2de86ed10461f7c0529511025a4e342c28b1a814b035c975809f005e024c04785bd01220f14004801b0e2a02940a282fc814b00bc31186a3078a16f438a96bb0cae09fc052409181225aac0c5809e814b453c0a282a28123061c0c58091012615ec052869d0d464f4410582d4814b029404881870316002404f8325253a1b848fe83b30599027e06b80290126027a052c18b01ae00a404992eb013f01cc20f96e6812b029c211828327362fdc083829c811f0acc1e2808f05c25c6c1958257013e1c4404a83d4813f0acc1e2808f05c2095cb8d832b0122027a047c3c5011e029405583d5013f061c0c182ce812700241314081a85e1f02014c0810052004403986730ce231e4042c6e12b61020601480092c7a170400886971dae4df404f86ff026a17741d885ed043257341e284648053035c04280db001200a49498081074e027c02280931895027e2df86970ac6477c1a1833905fd0216022861d009a004404987c10dda208c09b8c388053004426d8029010a0114026838f01270044044c67300e5021606d80c48053136c05c8081010a1cdc008800907ee00a4380408580220114026838f02ca024a014c3470012011432487610baa064c2c0867d0356533200bc029002e4ea41324081802200240408ed72c7a4df434b86ff0bba056c2d180c9019a)) (q (ReplayFast.packedGroup 6 0x2c00386f100fa0e7411d805a80fb010401f800b0036001c37086f10dc601f411d83fd070a00a4021815307a20b8c05d86bb014a2f1468f8db1080a5b5c0db8d848177002c6928d4f2dae06dc0b78d8a814b00ec25486bb22760bac65d407d807e002c00386f100b70b74021c6e100522b6a020c03f00160a8a00dc01b050e335a00dc00700521b840058cd5001e339435d8ca1135e1b8c26280f90de20a8c668801b2aaa091417182dd2b1608ec67183fd070a145466d8cc905d6077c0934017acaa36e2003c00b196e18f4007807d000e1adc35d8e690ca2387c0078e530942011c260800b2c8e1b843788287017200ec96492df0e42397439684372b1634441718041242a138c0ca93cd002d001e03e863d001e016c24a80a505da010c14380cf0016591c31e880d0f521ee439480772592001c05c8dc1102219446da4043814a0bb431e807d001e016c24a828104fe387c0218e2b101a1ea432887b90e52385caab80071021029631e807d001e016c24a827b050209fc371838f0016591c37080a5017202ec1518043100a1ea43c58729062e555ca0382bb007202f2021c495003e18f436586750cee002406d841f12aa1f740218a2e8177125400596470176033e33b867501931b8c23d40bb900a1e2c18c8403028902e66dc82871c3d029601d88e922761c9c1228a7880b71b8402380ab094212a47298e472432194423394af00b639a42718d11014a36e203ec00f0dc2339435d807d008e02ac24e8cdd19be119ca5792190ca2138c662805b19d63344052c2ed0f1101f6140800f19ca1aec31e86e100fa002465181392492335a03ecce7092a003c67286bb00161b8437886e30cee328440687b919ae0a1c668801b2aaa12b41718cdf2b1647cc67140298d9a002406b85512e39009e33083ce801f003c661401781721b8436586e3045e0b0c1b58adb27da348a007c59b002e002c3788779001d00763178d84803733443178cdc801f12542588027014a02ec00d86cd0d961b44367800f27da269c52f801d0502027a00ec027092a029405d801b0616007c00b800b0c1e1d6c08f82a305024922007c02701760c2c297801f002e1bbc3788029250a0324007810106be24641f180e30c1e0074b5d818500f903263708ae315ae19b457040298176029424a84b1004e269c00d400f8016003c67f8cf7057a33f200dc30b002e002c37086cd0d961bc432f82a300121c0c1bf823b05060b74344801b15b60f8c0078cff005233da05dc0a509621b8436686cb0caa1bfc20840a58c061662013c017004d027630185948103002c6fd8e311b2e47dc6864029998a08bc67e402780160a7200bc6cd0d9632e400b805b004e0a1c32d8029089258bc37186e1098a15fc0ab842a805332e400b82870d961b3402d80270cb600a400486cd0c4e1a0a01fc2871971005e65c86cd0d96005ca908cb9002e02043718287013a035c2bf809128a2053408c803e813b32e437082870dc6005c040801f047e1bbc36886f1249207fc2bf8dcf012214bca2880b3029a046c1a0848881031b8404083ec8137190c2bf40919a66190c690403f81ae007c37786e10d9a1b2c368828728a202cc32d839702360d042bf8dcf0a5e497418683ff01c5005e01f8cb900161b8437184b119ce381c72580f1007a4b7439087270e5a1e3400b8d39050e5144059814d1baa046415d819505d2359418a809b080634540a2802306e6204c6cf4017807a125437086e307da094c31e80171aca05b405a80090139005e0058e070dde1bc414381811baa0dcc00b40818d9a1b2ca90403f808e02fc0408047094e00fc6734081807e392a014c6e1086e13d423740278dc212ac90c401785d259bc474400b8016009c0668017001600a4a6b801d020900a60528017004e002c37086cd0d96196c5fa832d0d7e020466f8e53052600a40484081802e002c3708bf50d7e009c023849d01023392052c0270149005e0138017014b0a341458cd6802f029400586e1002e32ac5fa4017814a005c00580470dc22fd46e7832d0afe19c456940a5819252b2013c027001645a437780a50a0652bc28380bb2ca614ac49d86d105a628d205dc027001645a437780a50a0652bc283809701750326005916911a50296370800b08ce0322013c00b008e12842cd8e54802f002c02386e10d9a1b2c37182bb002e1d8414994b3050a536424780be802f0aec00b8027014a02ec00580cd8b36339a05dc0bb249e032600580470b3603162538e4a817702940058047017648cc05fc0bf1102337a05fc4990942337205dcd0d09423312052c28d052e029405d8d0300920f8a05dc6cb0d9a196c00586e117ea1afc34140a5821a002c12c4027814a009c040c2971c3d009e0528017004e002c023808119ca02b62508e52814b005c01382bb0016011c014943b0103002c02394af121d00a600586ef01f600a48b494af0a0d00a614b8e170016127402340278016011c37786e11a22009c68484670a0614346868437093e11b40278cc4804f002c2518046802f020404b82bb0016011c37786e10052009c048850308ce0294055801719b902ae25380a789463392052c6e100161bbc04b82bb010200a401380910a06119c02382971c26128c2cd8e648123011c37786e11ca6128c2548e430122337a013c00b008e1b8436686cb014a) (ReplayFast.packedGroup 6 0x313c5128b4502760b440bb4017800a455c00281fb00de002c37086cd0d9612f425a86c917c60fb40bb83d0801b002437786f10dc6003400b812d139a071c52d800e802f32e400b8047000a002c37786f10dc64f8414a87c7041e00d46928ced1a3e0a3c690867305d21e2200bc017004600d469c4023801a00141f08cb90016035c0744017801a32e400286e3097a005c0a68a1d0232003a00bc00b0d92002437086e31a4a34dc35d8040801f32e4002800b0d961b441f096f701d10036006800f002e166400480050dde1bc437186cf03ee34e40d785b101ae027a00bc00f000a1bbc37886e30f8e00342cc800f0dde1bc409681c7001a32e400b8495000a12cc25c80d7266e359472a8d9f1cda392c2c6815d0a461c6a007c005001e00d401184bd1a721b843718252804700342cc8cb9001a005e00586e11c0e399499c86c90d760324646400f801a002400286ef0dc21b8c023800f0b2a399400b93391c961d740d8804f0d5e11b40a880311a720b7c09e8a84802f128c732400f800a25bc37086e30b3e094c69c400d800a1bbc30a8613000f12f42cd4005802e001c00286cb1dad001e0068005001e001c2b4800b024a1b0a00dc00b0d85005e003800f000a15a4006852d0da21bc42f5400f819a00340078113002e49bc7254017801a001400585950c061b22007c0470dc2003c23380be801f011c00680170e1e003c252849b013a394a007c0470e1e003404e800e802f003400d8e55013a1654002800b0d8a1b84377802b008e00343028d970046394421b958b1dbe52cc0878d0d1a66005c3cf819d0101008e2f78e53000a002c6fd80f10dc2138c35984c90a2a15347dc87d3085a174200dc4a1008d003600d800d008e008c3878023001a011c00d80c5249e001a011c59b001b001c00296db006e003400380050abe1254011801b00be1acc00586e10dc639b47038e3b1caa03c417581e30a4604fc38f84c3242204ac03b806500ea375401c858d1b3e56ec9078d18806f003400380050ab215b424a801b0016007c361922f10ee35947368d9f1caa05bc03d82a70e3d003600d8007000a12ac00680371c96002c361830d0ab215b400f887714e2073c0f78e070abe1bbc36785b1185200f400586c325ba1c7c3a28d651cda367c72f8d7f02de147c8da815f06e610ec6ea40379c76001c2558e4b0016381c00d803d000a001c73681e30d961c0c367800b0d86157c24a86b30dde1b8437180f105d647bc0a182bb0a3e1a5405b88311b6e16bc3178c7c801b001400580070d8612ac2b4856d0046006c3598037001a382c7278e3f01e20bac96e87270f1a0c643ba8403151a368a01bc38126ea48ba006c0050d66001c00d856d0ad2002c3618037095615640068e2f1bee364c07892dd03ce456400f8727044e0da43c6840305ca0c62006c0050d66001c00d800b02aa12540f1803b007a381c07882eb227600340a1403b8956392a01bc4ab1c96002c703801f25ba48bc39391a71c7500d6371814c8047001400396db1c45006e00380052db6339a007ce431c8e127c66e4007800a002c3644005801e001400d86bb19810016005800705420014371838f0016003c6579647007e006c00386e10de2008c174803508060e74213831900ba0f4c3c58723259201dc01c803d06ae1e3c3cd837900f6361468d8d9528b6053405981892b5100d600d800f000e00fc657800500460ba49248373040e00dc01a80d7178900de37786e10de21b8c6c280d72c4e346ca2d80b3057602348f795a91b2900d6371838f006a002448e8c58806b02d41048c97190a004465640238016591c6e88d87006a008c03b871f0e4e1d143c687751b921b8c1c7924906e60e046a3816f10324e3405a40359b0e002c3788403084e594c01180770e4e1ca43c687db06324c0c3a580c31bb637642a7879f0dfa17bc55d40238dc21b8c01a8039007a00dc01d8d211b9a33ec6d3814f029a1e1c059896124210016005800f195e591c01f801b000e1b84371805b0086100c1ce841700ba029415d80051b920bac18c878b0e46501c03b80390045001637086e305d20c643c5872323aa4b24a038077000a00e403e8d1f1a5a19241ba81611a310296005964706361e2c39191d5280e01dc0028039004601f469683752446346203ec6e3029a48b40db8cef2a6e341a011c6e319f6008c69040438016001c14e805b000e1b84021807d0576492405980d72c4e348203ec05b000e010c007800b195e591c01f86e32492035cb138d21029a06540db8cfb006e1df4a03404380b6002c0078caf2c8e00fc00d82e900fa0c5c3c5872323aa010c137407d80b61b8c37082bb0c9201f4a289627196101f637080090192328a02dc00b000e0a82021c3732491010623d8ca2807f001c005829d092a1b8401f804119ba003c67294b3086a127466f4041801e029c01fc00f095200fc0558e46807f003c2548495015a1b84003800b129e486200dc00b196d001e003800f00161b84371803f1c06131401480410172006c12282bd194237a4189823b073a2eea00dc00b001e006cb2380070dc200fc5fa8495008202e496487270f1a0a1c70186f10dc6010c17182dd04760ff40a98e371a6e48940a681b71b3901060078e1f007f001c01f80411966002c01486e10dc613141228ca10d7632da020c041007e))) (q (q (ReplayFast.packedGroup 6 0xd601a971f2d2e110c01bc3c32d2e0acc01e4005806e0012000c0d701b60004020841e807f0774006402189b20032003c5af001900060de800101ae107a000c06100124a3c003862d001a0d1c1e285c10316069413580010b6a5c4c04a83bb07e61f742268c932d76072401085a70d024d7c07d8035007e0e2c14c400780c2002494783c50b8218b4003800d031600042da97130bb24c9c1a7882500b601fca92921f0e72131a030c0d701b5017e2de800c80b70f140c585b5012a016a000c18b2e260f148aa83ad0001017605a804516864e04626405bad7600ca027c3bf008500160028998809b0014207404b800a1642021c005226d01060028d0e807f0014479403d800a092201dc005037d00e60028cb4806f00149a04035800a1b7a018c0050de900beb31854b0566091c3cf8412805b16ec00640078b96001a015c0110019001e02380450056001c5268ae7271e2d82015c6ed10461f7c0048c4f2a3630940d28c7c805300243b38a2480470014ae8401d800a44fa00bc0050792103c006400fa7520e54036400d801a005c007808f1911005e0398029008a2cc400e8c7b159a09141a987950f9a008c6398017182e113c2a0866509da16242bf4029803a31ec0658c8480470014ad8800e803b55dc00b8015003a01ac1c8401d959a00746428bab0626005c60b80730a86125400780850c3a31cc2b88bcb1e2e381200ec00f02d218740e14017800a4f4400740138522349a007c00d016a01cc022800f001a2cc2007c0172bba003c2248017008a111c9a38c3a801f005c009800f001a2eac61d8201234a1eb400e8c7b009a32147dd93d31599007600b800f001a2eac1008045088e30ec8d2874f02e605540bb806f029a11447b383cd24423d9200bca83008a290400b930f14dd004e00e8013001a31ec006801d191201cc4a186650afd00760228023003a00a464287c1271e30e2014c00f008a00a45778bab271e059a014c073005219cc5b4402980e600ac01480070cde31ea015c0450ce62cc2014c0730ce600a4b0487ac805331cc10295771f762b32011ca8101122a0a00ec01501ba035c63980d707ee003c2a580fc80371a3435e4017826604ec537400f808a003c05a82390f2e1f945988a830266161461d401382d20052007c02f002900360048014801718ac01682b9069a0254b4a946a800f0dcc06d800910690016006800b0d86001c00680050dc21b34365800f0026012c7118d39051e195c1f64013800a005c14a8012802f003400284b5295a1bbc37086f107da012c26a4013801a001425a94ad097612f400586e107da0a3c0258dcf031a347c39d8d2e801f166c00680050dc21b343658016800f003400286e10d9a1b2c00780070026005e5fa8657051e388a009c00d0035001e006800b0d86003c6b2800b1c0e003473886e10d6e001c72a94ad0c7e15fc2148bce800f001c00780131b3e07ac0028103003e01bc37084af0a6e12cc071801707da0f447118177052a1d4c9c48030802f003436686cb2bd5004e006800f1ce2002c70386b7092a359403082ed000a03d40e98013095e12cc7258e650a36052427581631a29004e0058e07001a39c472a94ad0a4a18fca08857f00523752007c007001a001400586e1001e1b0ca568013002e125425d85990bde18141e8802b006a1adc011801d1b2900d600586e11a9e37ec214863f0afd008e01580050046354c6ae8d61051e1f546a340238dc20f441f68429004615fc31f8e4280570034002800b1c1a39a46b48e2b1b4a396c07c851703a60a3ca088dda803b00146ce8d971b1e145c217863f052a00743df402380c21adc17680050dde1bc437180f503a6052c7298d330a36058c1e0814c802f0034a56800b0d860b52009c1070c064aca007c005096a166a003c005001e001c002800f020e3594736801309660962009c00d1ce23954a568016801f003c011859b001a002c0028495097612d47218dfb1cb6357472c8e5300261adc176806103c203e40a084eb02c63432011c00f001a002c36286cb0dfe1b3436886cf1ce2381c6b28e6d1cca3954176852700c2078409886b90ff2321c52f88310c7a1a3a007c00d08e652b40078e711aca39b400bc58d0c7e065a007c599000a166c25d86ef0c2a003c239800d295a00141478dcf0afe1bb44158751002d003e006800b1c56354c7138e1f1c2637cc17681e101f2052a006c00519720a540118005001a002c25e86c9001e1b8465c86cd09761b2c25a8be307d900360068cb9000a00d4147802a806b008c0068005096612bc018c00b0d921b8470380311b79003e011800d1972001400586e1051e003c7038dbd005612cc25786c90063399472586bb0c5e3282015cdd50d9a1b2c72a865b0135003e2cc86cd001a32e43658005004612f425d84b517c600ac03486e30dc21314b17804b029a02d40078017234a1d3a007c00f277500ae0028cb9051e008c00686cd0d9634e425e84b509762f8c048857e804700ac023800d1972001400586ef0dc21bc4371829527c21f1c1719635006a125c68f8d2505860a3c011824d1ce500ae0068cb9000a1bbc37086f10dc6040c14a91710106031c9f0804f004658d438a81e5112215745fa402380161bc417186e11a3e34946978ced0c5e0b0c56a400d997200340fd8009000a01bc37086e308f6) (ReplayFast.packedGroup 6 0x1e54152871900361dc200cc23f002b091406c400b8012001c00f85450016020c280808c8017001c00f80090046002c02e80190029007e015809300b100661028545004a009a00ac08900b9002e00480990056008c00380930a3a002c05d85451a2615c494e84b71a2d002e30e802b0046001c28e80090132024c10280591a0a33d42a283131e2e265c64e8e04801300ac0118007008a02cc056809f013a002402f803a801302ac02280ad077a032c05b4007aaee01740158093008a008c00883c306f60acc003801f004e028c06480bb04fa5c6caf983ab0011001e9bd804c800b000400a83c3056607f41dc83c3010e00c2000c03f00820d1c98880012d5a001408d805700650016000971b2d5a0a44000971b05660f0c02094b72d5a0a4c1a380d3000a037c08483eb050a23c2002c0012d5a01041a39311007e048412b8032800301041a3931105660f0ca5b946d0a96034cabb805d007e011c00596770022001400c8049015e015405089b7005e0fac06086d90d0e001c297949b0002066c03c8e291c2a364471087c51c39001601f80410016011c1a3931105660f0ca5b80d3006604a409080051a6223c401a81a901bd00d614682892be500ce1a3931105660f0ca5b946d01a615ec1098d3106060012005c34726220acc1e194b701a6046c01e8051006615ec0058d310dd200d2023c041068e4c442a580d30706011c08d80510096029c109404780820d1c98880d300ea0acc01f83c3008e002c2428e76808f00fc1a3931107860acca36854b07020e0c01a8eaf0db215ec02a80a1136e00bc0608687000e02d410f852f0a72526c027959e808301040239565007e0acc06983c3011657cc13e805300161214412803300ea4c42045c041007e55dc02e8045239a0044045806d00e651cc03b4041808e00fc15996ad2e360104a498a3503e60a4c148811d01bd011e01f82b3078607f44c083b90a6a029415983c30772034c00480a9056626040fe85350786011c8a6802104f9002615994ab03fa02840048824814b5c6c8a6832b0152011a04ac06108a60272044c351010603149df817480ff00b4010850680bf02e409e809c80b3008c04a807f014a02fc044400180be1d740008059268d00e60d88039071d036e022808e81b34bac02e404f89821652011c3c500be00c200bc017009e036c015807700da008c06d804f0056020404c80450a3a036206dc60b004700ac0228029009e01740118081048a4e7c3cc80d108d50356122805c80f7198403d4023808a008c01589cc8007489c00140cb922e02d205fc2030169028e187832d0652019a006c00d00e300ac0144065812600a2006c01100ca06c410280d50196100c03480bf005200b4049800d00420e3c03a80a9000e0c4c36c80710d121a0c18382b9028e13cc01980a30a19032e03281b1040a004403480ad297a1d943d880290126032a06ac1b10806004403481790052024c1c78313001a02b40588545006f00dc7028ed31a01003601680210019032e7dd838e801b16cc00640c189ba0032054c18f0019029e2d6800c810f1694006407583220032038c57d0019013604980a8808f4a0c3e74041883206e201ec3c304f100460148093071e003e0068011001d00e62a280ac806f024c3dd804500ca02c40478205121a021ca968ef6804b1a8c37280250e02171c1e985f70e56102a007c3c3056600dcaf996ad184e03fc00780390c22051c1fc858b01c500e61fd803c801f00dc1e18c2703ba57cc18780450566003cb8f804100da00a403a8073266201f2007c00f00ba188c013403780720304023960f2d2e00dc26f8564808f0acc1e186db0c52424c0234039809a1acc01c404d8d66034c15986db0c52011e8bb8191049500e6069969709be00e42d28565262100ee05680a701b601dc1aa80930f2254f4052401d808a019200ac2b3078651e401d8743008a00ec1e9801d047e0054014807d0f2607744f7403b878600ea00ec3c9003a00ee026800c803b03841e483312aee100c05a859f01ca065400e80310196119c023803b038206d49f08ff8808f0cc485d80d5008e100c15d8f871e320a541438ec520ea01c42b040e581c222bc06a859f008e0f241989577018e053401880e51ece119c28281f9086a13fc7c382950bd1039601680ca81c30acc07083c9066248fc01f827c81c34e1c198855280030004b1f405d80020172058c0010161037e0008122816b000405a40dd800214c206dc0010acd019e000806681b3000424b40d7800215fa068c00109ad033e0009554819b00049fc405980020162065c00104850326000935c818f0004b1a40c58002273a061c00122c902fe00088de817b00045d940bb80022f1205cc001181902de0008b5e8167000455e40ad80022c4a055c0011821029e0008b8e814b0004616409f8002306a04ec00114d5026e0008a8a812b000454e4091800228f2047c00115ed02360008ac28113000456f408580022b42041c001155d02060008ae280ff000464b407d80022f1a03dc001195901de0008c2e80eb000464c40738002316a037c00114b101b60008aa080d30004552406580022922030c00114ed016e0008c56805300045a8400989be0032000c0090c6600240008028801300240228b230dda208c00083a30a1501061e1832f063e20ec01ec18f0771)) (q (ReplayFast.packedGroup 4 0xd4400c8003019e008c06693bd00b5001601180030032033402d93bd0046000c00c80cd0342016a001c003002200341a88023018a01bc0ba807d000e020c9a584490016017412293bc80070024002801b001a0d4401180030c923b0c00489cd01020c4c0098d2a80070054004800f001a008c036808126960c4c2248003001601da00dd2eb002a0034004800f00320174040801b01a201ec189844901ae36b403f862308010056004800d0022581402e8245010100460048004801f0034007823f00e6001c15a80150119003e007800d0046018403983530f2200ac3d6949f0eb9003e189808d001e0012006c023003a036c02280230022003403485c7062600a400f80710ed206c200fc045040a00ac0d8401ba696008c03640198046006400d801f0126020200fc04500ca024c4ca806d00c603544c5401b812601ca00cc0930009002e010861d005a18e403f850f004614fa004c02b0b32011401180c703a9001e015800701260024035839109e20174005802700b1002e0498045098900260158023000e024c022800900d20e3c04780b1036200e41898036801300240158023000e007c00580bd0136021418980190007000c1a9400b800e007c00480230a8a002c048806f0036017412283530f320254235401b86264bac11f835303b6) (q (ReplayFast.packedGroup 1 0x11400080c70b3234ea000c0170032000c21c80050576008c00c8003019a44840618001000e010c03380dd061e025cb8d40058032000c21c800500ba) (ReplayFast.packedGroup 0 0x118045029a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31728 : (runProg 6 (evenMask 217) (s31728,get4 s31728 0) p31728).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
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
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [30] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [36] [57, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 46] [60] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6187 := (m.poolC false [10, 20] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6251 := (m.poolC false [12, 23] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6291 := (m.poolC false [12, 54] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 23] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 30] [60] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6491 := (m.poolC false [20, 54] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6687 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h52 h54 h61 h64 h76 h84 h93 h106 h107 h116 h117 h118 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have good : Claims4 f s31728 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,(R Z7384 u44 44),(R u1 Z4 1)⟩,⟨Z770,(R (R Z4862 u76 76) u106 106),Z770,Z770⟩,⟨Z1604,(R Z5701 u63 63),Z1604,Z1604⟩,⟨Z2484,(R u61 Z6511 61),Z2484,Z2484⟩⟩,⟨⟨(R u84 Z186 84),Z4098,Z7618,(R u84 Z186 84)⟩,⟨(R u84 Z952 84),(R Z5033 u45 45),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1790,(R (R Z5830 u45 45) u124 124),Z1790,Z1790⟩,⟨(R u117 Z2764 117),Z6741,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4430 u106 106),Z7797,(R u71 Z364 71)⟩,⟨(R u71 Z1165 71),(R Z5355 u45 45),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1963,(R u61 Z6059 61),Z1963,Z1963⟩,⟨(R (R Z3259 u125 125) u128 128),Z6968,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z626,Z4654,Z626,Z626⟩,⟨Z1373,Z5593,Z1373,Z1373⟩,⟨(R (R Z2131 u106 106) u107 107),(R u61 (R Z6279 u44 44) 61),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3530,(R Z7192 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3858,(R Z7450 u28 28),(R u65 Z25 65)⟩,⟨(R Z806 u76 76),(R Z4891 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1649,Z5740,Z1649,Z1649⟩,⟨(R u121 Z2542 121),(R u61 (R Z6551 u28 28) 61),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z285,Z4231,Z7668,Z285⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5056 u63 63) u124 124),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u52 Z1828 52),(R Z5860 u124 124),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2860,(R Z6789 u44 44),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z424 65),Z4494,(R Z7827 u44 44),(R u65 Z424 65)⟩,⟨Z1212,(R (R Z5380 u106 106) u124 124),Z1212,Z1212⟩,⟨(R u7 Z1993 7),Z6118,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3352,Z7021,Z3352,Z3352⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4699,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1443 u76 76) u124 124),(R Z5622 u107 107),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨Z2323,(R u61 (R Z6335 u44 44) 61),Z2323,Z2323⟩,⟨Z3606,Z7231,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3974 u76 76),Z7482,(R u1 Z41 1)⟩,⟨Z869,(R Z4944 u45 45),Z869,Z869⟩,⟨(R u65 Z1701 65),(R Z5769 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u52 Z2620 52),(R u61 Z6599 61),(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4276 u106 106),(R Z7714 u44 44),(R u7 Z315 7)⟩,⟨Z1082,(R Z5274 u106 106),Z1082,Z1082⟩,⟨(R Z1867 u116 116),(R u61 Z5935 61),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z6856,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z461,(R Z4551 u63 63),Z461,Z461⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5405,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2041,Z6174,Z2041,Z2041⟩,⟨Z3413,Z7075,Z3413,Z3413⟩⟩,⟨⟨Z696,(R Z4739 u76 76),Z696,Z696⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5645 u124 124),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u126 Z2390 126),Z6398,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3651,Z7267,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4031 u76 76),Z7573,(R u7 (R u1 Z99 1) 7)⟩,⟨Z909,Z4996,Z909,Z909⟩,⟨Z1751,(R (R Z5800 u107 107) u124 124),Z1751,Z1751⟩,⟨(R u52 Z2667 52),(R u61 (R Z6659 u44 44) 61),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4309 u63 63),(R Z7753 u28 28),(R u71 Z332 71)⟩,⟨(R Z1127 u118 118),(R Z5311 u63 63),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1919,(R u61 Z6003 61),Z1919,Z1919⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6906,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4598 u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1325,(R Z5467 u106 106),Z1325,Z1325⟩,⟨Z2069,Z6214,Z2069,Z2069⟩,⟨Z3454,(R Z7134 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z723 7),(R Z4796 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1580 93),(R (R Z5678 u107 107) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2443,(R u61 Z6451 61),Z2443,Z2443⟩,⟨Z3710,Z7300,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3782,(R Z7407 u44 44),(R u1 Z13 1)⟩,⟨Z777,(R (R (R Z4867 u63 63) u76 76) u106 106),Z777,Z777⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5712 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2491,(R u61 (R Z6519 u44 44) 61),Z2491,Z2491⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4103,Z7636,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z999 84),Z5039,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1797,(R (R (R Z5837 u45 45) u63 63) u124 124),Z1797,Z1797⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6751,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),Z4447,Z7802,(R u71 Z368 71)⟩,⟨(R u71 Z1172 71),(R Z5361 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1972,Z6070,Z1972,Z1972⟩,⟨Z3317,(R Z6993 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z632,(R Z4670 u63 63),Z632,Z632⟩,⟨Z1379,Z5602,Z1379,Z1379⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),(R u61 Z6299 61),(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3546,Z7202,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3862,Z7461,(R u65 Z29 65)⟩,⟨(R Z810 u76 76),(R (R Z4896 u76 76) u124 124),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1657 u128 128),(R Z5745 u124 124),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R u61 (R Z6559 u28 28) 61),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z289,(R Z4247 u124 124),(R Z7678 u44 44),Z289⟩,⟨(R (R Z1049 u29 29) u53 53),(R Z5220 u124 124),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨(R u52 Z1837 52),(R Z5867 u63 63),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u117 Z2865 117),Z6813,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4510 u63 63),Z7834,(R u65 Z431 65)⟩,⟨(R u84 Z1219 84),(R (R Z5388 u107 107) u124 124),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2007 71),(R Z6130 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3359,Z7039,Z3359,Z3359⟩⟩,⟨⟨Z680,(R Z4705 u63 63),Z680,Z680⟩,⟨(R u93 Z1479 93),(R Z5629 u45 45),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2334,Z6354,Z2334,Z2334⟩,⟨Z3613,Z7242,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3990 u76 76),(R Z7524 u28 28),(R u65 Z62 65)⟩,⟨(R Z887 u20 20),(R Z4950 u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1712,(R Z5774 u106 106),Z1712,Z1712⟩,⟨Z2652,(R u61 Z6611 61),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z319 71),(R Z4284 u45 45),(R Z7723 u44 44),(R u71 Z319 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5287 u45 45),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1871,Z5962,Z1871,Z1871⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z6864,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4564 u106 106),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u121 Z1276 121),(R Z5410 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2052,(R u61 Z6183 61),Z2052,Z2052⟩,⟨Z3427,(R Z7103 u44 44),Z3427,Z3427⟩⟩,⟨⟨Z702,(R (R Z4749 u76 76) u124 124),Z702,Z702⟩,⟨(R u126 Z1541 126),(R Z5653 u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2406,Z6414,Z2406,Z2406⟩,⟨Z3672,(R Z7274 u44 44),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4046 u63 63) u76 76),(R Z7592 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z928,Z5009,Z928,Z928⟩,⟨(R Z1760 u106 106),(R Z5808 u107 107),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u52 Z2672 52),Z6686,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u7 Z336 7),Z4318,(R (R Z7759 u28 28) u44 44),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),Z5324,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1931,(R u61 Z6019 61),Z1931,Z1931⟩,⟨(R u121 Z3059 121),Z6920,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4616 u107 107) u124 124),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1336,(R (R Z5486 u45 45) u124 124),Z1336,Z1336⟩,⟨Z2073,Z6230,Z2073,Z2073⟩,⟨Z3471,Z7152,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z739 71),(R Z4832 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1584,(R Z5684 u45 45),Z1584,Z1584⟩,⟨Z2451,Z6474,Z2451,Z2451⟩,⟨Z3716,Z7329,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3799,(R Z7419 u44 44),(R u1 Z17 1)⟩,⟨Z787,(R (R Z4880 u45 45) u76 76),Z787,Z787⟩,⟨Z1634,(R (R Z5723 u107 107) u124 124),Z1634,Z1634⟩,⟨(R Z2501 u128 128),(R u61 (R Z6535 u28 28) 61),(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4118 u63 63),(R Z7647 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1007 84),Z5044,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1816 u107 107),(R Z5842 u63 63),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2849 u53 53) u63 63),Z6755,(R (R Z2849 u53 53) u63 63),(R (R Z2849 u53 53) u63 63)⟩⟩,⟨⟨Z387,(R Z4462 u124 124),(R Z7814 u44 44),Z387⟩,⟨Z1184,Z5370,Z1184,Z1184⟩,⟨(R Z1976 u118 118),Z6082,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3322,(R (R Z6997 u28 28) u44 44),Z3322,Z3322⟩⟩,⟨⟨(R u93 Z644 93),Z4683,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1390,(R Z5607 u63 63),Z1390,Z1390⟩,⟨(R (R (R Z2212 u41 41) u44 44) u59 59),(R u61 (R Z6311 u28 28) 61),(R (R (R Z2212 u41 41) u44 44) u59 59),(R (R (R Z2212 u41 41) u44 44) u59 59)⟩,⟨Z3564,(R Z7211 u44 44),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,Z7468,(R u65 Z33 65)⟩,⟨(R u1 Z823 1),(R (R (R Z4903 u63 63) u76 76) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1666 1),(R (R (R Z5759 u106 106) u107 107) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),Z6574,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩⟩,⟨⟨Z293,Z4263,(R (R Z7693 u28 28) u44 44),Z293⟩,⟨(R u117 Z1056 117),(R Z5246 u63 63),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1849,(R u61 Z5883 61),Z1849,Z1849⟩,⟨Z2876,(R Z6835 u44 44),Z2876,Z2876⟩⟩,⟨⟨Z450,(R Z4515 u106 106),(R Z7845 u44 44),Z450⟩,⟨Z1223,(R (R Z5395 u45 45) u124 124),Z1223,Z1223⟩,⟨(R u71 Z2016 71),(R u61 Z6139 61),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3378,Z7046,Z3378,Z3378⟩⟩,⟨⟨Z684,(R Z4723 u124 124),Z684,Z684⟩,⟨(R u93 Z1487 93),Z5635,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2344 u125 125),Z6366,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3618,(R Z7250 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4012 u76 76) u106 106),Z7546,(R u65 Z66 65)⟩,⟨Z897,(R Z4964 u124 124),Z897,Z897⟩,⟨Z1726,(R Z5780 u106 106),Z1726,Z1726⟩,⟨Z2658,Z6630,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z324 71),Z4294,(R Z7741 u28 28),(R u71 Z324 71)⟩,⟨Z1104,(R Z5296 u124 124),Z1104,Z1104⟩,⟨Z1899,Z5974,Z1899,Z1899⟩,⟨(R u121 Z2953 121),(R Z6874 u44 44),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z491 u106 106),(R Z4578 u106 106),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1288,(R (R Z5417 u63 63) u124 124),Z1288,Z1288⟩,⟨Z2057,(R u61 Z6191 61),Z2057,Z2057⟩,⟨Z3437,(R Z7118 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z707 7),(R Z4778 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1546 126),(R Z5662 u63 63),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2426 u63 63),Z6430,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3689,(R Z7279 u44 44),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z156,Z4062,Z7600,Z156⟩,⟨(R Z940 u20 20),(R Z5015 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1764 u106 106),(R Z5820 u45 45),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u52 Z2680 52),(R Z6698 u44 44),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u7 Z340 7),Z4342,Z7771,(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),Z5346,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6038,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z3206 126),(R Z6928 u44 44),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z557,(R Z4630 u45 45),Z557,Z557⟩,⟨Z1340,(R Z5497 u124 124),Z1340,Z1340⟩,⟨Z2077,(R u61 Z6247 61),Z2077,Z2077⟩,⟨Z3501,Z7157,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4839 u76 76) u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1589,(R Z5691 u124 124),Z1589,Z1589⟩,⟨Z2463,(R u61 Z6491 61),Z2463,Z2463⟩,⟨Z3724,(R Z7355 u28 28),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R Z7440 u44 44),(R u65 Z21 65)⟩,⟨Z799,(R Z4886 u76 76),Z799,Z799⟩,⟨Z1640,Z5733,Z1640,Z1640⟩,⟨(R Z2506 u128 128),(R u61 (R Z6543 u28 28) 61),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z267,(R Z4215 u106 106),(R Z7656 u44 44),Z267⟩,⟨(R u84 Z1017 84),(R Z5049 u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u52 Z1821 52),(R (R Z5852 u63 63) u124 124),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u117 Z2854 117),Z6780,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4478 u107 107),Z7822,(R u65 Z415 65)⟩,⟨(R Z1207 u20 20),(R Z5375 u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1986 7),Z6102,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3335,(R Z7012 u44 44),Z3335,Z3335⟩⟩,⟨⟨Z654,(R Z4690 u63 63),Z654,Z654⟩,⟨Z1421,(R Z5612 u106 106),Z1421,Z1421⟩,⟨(R (R (R (R Z2291 u76 76) u106 106) u107 107) u124 124),(R u61 Z6323 61),(R (R (R (R Z2291 u76 76) u106 106) u107 107) u124 124),(R (R (R (R Z2291 u76 76) u106 106) u107 107) u124 124)⟩,⟨Z3570,(R Z7223 u44 44),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3899,Z7473,(R u1 Z37 1)⟩,⟨(R u65 Z847 65),Z4932,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1694 65),(R (R Z5765 u45 45) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2611 u118 118),(R u61 Z6583 61),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z297,Z4271,Z7707,Z297⟩,⟨(R u117 (R u93 Z1067 93) 117),(R Z5256 u124 124),(R u117 (R u93 Z1067 93) 117),(R u117 (R u93 Z1067 93) 117)⟩,⟨Z1857,(R u61 (R Z5915 u28 28) 61),Z1857,Z1857⟩,⟨Z2888,(R (R Z6844 u28 28) u44 44),Z2888,Z2888⟩⟩,⟨⟨Z455,Z4535,Z455,Z455⟩,⟨(R u84 Z1227 84),Z5400,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u71 Z2022 71),(R Z6154 u44 44),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3385,(R Z7064 u44 44),Z3385,Z3385⟩⟩,⟨⟨Z690,(R (R Z4731 u63 63) u124 124),Z690,Z690⟩,⟨(R (R u93 Z1497 93) u125 125),Z5640,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u126 Z2377 126),Z6382,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3642,(R Z7256 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4022 u76 76),Z7551,(R u65 Z70 65)⟩,⟨(R u84 Z903 84),(R Z4989 u124 124),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1739,(R (R Z5787 u63 63) u106 106),Z1739,Z1739⟩,⟨(R Z2662 u116 116),Z6642,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4304,(R Z7748 u28 28),(R u71 Z328 71)⟩,⟨Z1114,Z5304,Z1114,Z1114⟩,⟨(R u117 Z1905 117),(R u61 (R Z5991 u28 28) 61),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2961 121),(R Z6897 u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z503,(R (R Z4586 u63 63) u106 106),Z503,Z503⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5441 u124 124),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2062,(R u61 Z6199 61),Z2062,Z2062⟩,⟨Z3445,(R Z7130 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4789 u76 76) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1574 u29 29),(R Z5669 u106 106),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2431,Z6438,Z2431,Z2431⟩,⟨Z3694,Z7286,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4083 u106 106),Z7613,(R Z165 u20 20)⟩,⟨(R u84 Z944 84),(R (R Z5020 u63 63) u106 106),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1779,(R Z5825 u45 45),Z1779,Z1779⟩,⟨(R u52 (R Z2692 u20 20) 52),Z6733,(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4362 u124 124),Z7781,(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),(R Z5351 u63 63),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1954,(R u61 Z6047 61),Z1954,Z1954⟩,⟨Z3255,(R Z6942 u44 44),Z3255,Z3255⟩⟩,⟨⟨Z599,(R Z4640 u45 45),Z599,Z599⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z5588 u106 106),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2081,Z6270,Z2081,Z2081⟩,⟨Z3521,Z7166,Z3521,Z3521⟩⟩,⟨⟨Z754,(R Z4856 u76 76),Z754,Z754⟩,⟨(R u93 Z1594 93),(R Z5696 u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2479 u44 44) u64 64),(R u61 Z6499 61),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3756,(R Z7373 u44 44),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,(R Z7388 u44 44),(R u1 Z5 1)⟩,⟨Z771,(R (R Z4863 u76 76) u106 106),Z771,Z771⟩,⟨Z1606,(R Z5705 u124 124),Z1606,Z1606⟩,⟨Z2485,Z6514,Z2485,Z2485⟩⟩,⟨⟨(R Z189 u76 76),Z4099,(R Z7623 u44 44),(R Z189 u76 76)⟩,⟨Z969,(R (R Z5034 u45 45) u124 124),Z969,Z969⟩,⟨Z1791,(R (R Z5831 u45 45) u63 63),Z1791,Z1791⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6743,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4432 u106 106),Z7798,(R u71 Z365 71)⟩,⟨(R u71 Z1167 71),Z5356,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1965,(R Z6062 u28 28),Z1965,Z1965⟩,⟨(R (R Z3260 u125 125) u128 128),Z6975,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u93 Z628 93),Z4655,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1374,Z5595,Z1374,Z1374⟩,⟨(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),(R u61 Z6291 61),(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58)⟩,⟨Z3531,Z7194,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3859,(R Z7452 u28 28),(R u65 Z26 65)⟩,⟨(R Z807 u76 76),(R (R Z4892 u76 76) u124 124),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1654 u128 128),(R Z5741 u124 124),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6554 u28 28) u44 44),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z286,Z4234,(R Z7669 u44 44),Z286⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5198 u106 106),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u52 Z1830 52),(R Z5861 u63 63),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u117 Z2862 117),(R Z6802 u44 44),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4502,(R Z7829 u44 44),(R u65 Z427 65)⟩,⟨(R u84 Z1213 84),(R (R Z5381 u63 63) u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1995 7),Z6122,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3353,(R Z7023 u44 44),Z3353,Z3353⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4702 u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u93 Z1475 93),(R (R Z5623 u107 107) u124 124),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2325,Z6338,Z2325,Z2325⟩,⟨Z3609,Z7233,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3976 u76 76),(R Z7485 u44 44),(R u1 Z42 1)⟩,⟨Z873,Z4946,Z873,Z873⟩,⟨(R u65 Z1703 65),(R Z5771 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2623 52),Z6602,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4278 u107 107),Z7717,(R u7 Z316 7)⟩,⟨Z1088,(R (R Z5275 u106 106) u124 124),Z1088,Z1088⟩,⟨(R Z1868 u116 116),(R u61 (R Z5939 u44 44) 61),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6858,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z462,(R (R Z4554 u106 106) u107 107),Z462,Z462⟩,⟨(R u121 Z1270 121),(R Z5406 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2042,(R u61 Z6175 61),Z2042,Z2042⟩,⟨Z3415,(R Z7078 u44 44),Z3415,Z3415⟩⟩,⟨⟨Z699,(R Z4745 u76 76),Z699,Z699⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5646 u63 63),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u126 Z2394 126),(R u61 Z6399 61),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3661,Z7269,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4038 u76 76),Z7581,(R u7 (R u1 Z100 1) 7)⟩,⟨Z910,Z4999,Z910,Z910⟩,⟨Z1754,(R Z5802 u107 107),Z1754,Z1754⟩,⟨(R u52 Z2668 52),Z6670,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4310 u63 63),(R Z7754 u28 28),(R u71 Z333 71)⟩,⟨(R Z1128 u118 118),(R (R Z5312 u63 63) u124 124),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1924,Z6006,Z1924,Z1924⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6910,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4602 u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1326,(R Z5470 u106 106),Z1326,Z1326⟩,⟨Z2070,(R u61 Z6215 61),Z2070,Z2070⟩,⟨Z3455,(R Z7141 u44 44),Z3455,Z3455⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4797 u76 76) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1581 93),(R Z5680 u45 45),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2448 u107 107),(R u61 (R Z6455 u28 28) 61),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3712,(R Z7303 u44 44),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3783,(R Z7413 u28 28),(R u1 Z14 1)⟩,⟨Z779,(R (R Z4873 u76 76) u107 107),Z779,Z779⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5714 u106 106),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2493,Z6522,Z2493,Z2493⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4111,Z7638,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1001 84),(R Z5040 u124 124),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1813 u107 107),Z5838,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6752,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z369 71),Z4450,Z7803,(R u71 Z369 71)⟩,⟨(R u71 Z1174 71),(R Z5362 u63 63),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z1973 u118 118),(R u61 Z6071 61),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3318,(R Z6994 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u93 Z635 93),Z4674,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1385,Z5603,Z1385,Z1385⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6306,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3547,Z7203,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3863,Z7463,(R u65 Z30 65)⟩,⟨Z811,(R (R Z4897 u63 63) u76 76),Z811,Z811⟩,⟨(R Z1658 u128 128),(R Z5746 u63 63),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6566 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z290,(R Z4251 u63 63),(R Z7684 u44 44),Z290⟩,⟨(R u93 Z1051 93),Z5242,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1845,(R (R Z5868 u63 63) u124 124),Z1845,Z1845⟩,⟨(R u117 Z2866 117),(R Z6814 u44 44),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z436,(R Z4511 u63 63),Z7836,Z436⟩,⟨(R u84 Z1220 84),(R Z5391 u45 45),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2010 71),(R u61 (R Z6131 u28 28) 61),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3372,Z7040,Z3372,Z3372⟩⟩,⟨⟨Z681,(R Z4706 u63 63),Z681,Z681⟩,⟨(R u93 Z1481 93),(R (R Z5630 u45 45) u124 124),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2336,Z6358,Z2336,Z2336⟩,⟨Z3614,Z7243,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3998 u76 76),(R (R Z7527 u28 28) u44 44),(R u65 Z63 65)⟩,⟨(R u84 Z891 84),(R Z4951 u63 63),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1717,(R Z5776 u106 106),Z1717,Z1717⟩,⟨Z2655,(R Z6614 u44 44),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z320 71),Z4288,(R Z7729 u44 44),(R u71 Z320 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5289 u45 45),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1893 u45 45),(R u61 Z5963 61),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u121 Z2949 121),(R Z6865 u44 44),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4567 u106 106),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u121 Z1277 121),(R Z5411 u63 63),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2053,Z6186,Z2053,Z2053⟩,⟨Z3428,Z7104,Z3428,Z3428⟩⟩,⟨⟨Z703,(R (R Z4750 u63 63) u76 76),Z703,Z703⟩,⟨(R u126 Z1542 126),(R Z5655 u45 45),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2408,(R u61 Z6415 61),Z2408,Z2408⟩,⟨Z3674,Z7275,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4055,(R (R Z7593 u28 28) u44 44),(R u71 (R u65 Z126 65) 71)⟩,⟨Z932,(R Z5010 u124 124),Z932,Z932⟩,⟨Z1761,(R (R Z5810 u63 63) u107 107),Z1761,Z1761⟩,⟨(R u52 Z2674 52),(R u61 Z6687 61),(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4330 u106 106),(R Z7762 u28 28),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),(R Z5325 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1937,Z6026,Z1937,Z1937⟩,⟨(R (R Z3069 u107 107) u124 124),(R Z6922 u28 28),(R (R Z3069 u107 107) u124 124),(R (R Z3069 u107 107) u124 124)⟩⟩,⟨⟨Z547,(R (R Z4618 u63 63) u107 107),Z547,Z547⟩,⟨Z1337,(R Z5492 u124 124),Z1337,Z1337⟩,⟨Z2074,(R u61 Z6231 61),Z2074,Z2074⟩,⟨Z3472,Z7153,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z740 71),(R Z4835 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1585,(R (R Z5685 u45 45) u124 124),Z1585,Z1585⟩,⟨(R Z2452 u107 107),(R u61 Z6475 61),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3718,Z7338,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3800,Z7420,(R u1 Z18 1)⟩,⟨Z788,(R (R (R Z4881 u45 45) u76 76) u124 124),Z788,Z788⟩,⟨Z1635,(R Z5726 u45 45),Z1635,Z1635⟩,⟨(R Z2503 u128 128),(R Z6538 u28 28),(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4191,(R (R Z7648 u28 28) u44 44),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1008 84),(R Z5045 u124 124),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1817 u107 107),Z5844,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2850 u63 63),Z6757,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4463 u124 124),Z7818,(R u1 Z389 1)⟩,⟨Z1197,(R Z5371 u124 124),Z1197,Z1197⟩,⟨Z1977,(R u61 Z6083 61),Z1977,Z1977⟩,⟨Z3326,Z7002,Z3326,Z3326⟩⟩,⟨⟨Z647,(R Z4686 u124 124),Z647,Z647⟩,⟨Z1391,(R (R Z5609 u45 45) u106 106),Z1391,Z1391⟩,⟨(R (R (R Z2213 u41 41) u44 44) u59 59),Z6314,(R (R (R Z2213 u41 41) u44 44) u59 59),(R (R (R Z2213 u41 41) u44 44) u59 59)⟩,⟨Z3566,(R Z7217 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,Z7469,(R u65 Z34 65)⟩,⟨(R u65 Z840 65),Z4921,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1672 1),(R (R (R Z5760 u63 63) u106 106) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2596,Z6578,Z2596,Z2596⟩⟩,⟨⟨Z294,Z4264,Z7698,Z294⟩,⟨(R u117 (R u93 Z1058 93) 117),(R Z5248 u106 106),(R u117 (R u93 Z1058 93) 117),(R u117 (R u93 Z1058 93) 117)⟩,⟨Z1851,(R u61 Z5899 61),Z1851,Z1851⟩,⟨Z2878,(R Z6840 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z452,(R Z4518 u107 107),Z452,Z452⟩,⟨Z1224,(R (R Z5396 u45 45) u63 63),Z1224,Z1224⟩,⟨(R u71 Z2018 71),Z6142,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3380,Z7048,Z3380,Z3380⟩⟩,⟨⟨Z685,(R Z4724 u124 124),Z685,Z685⟩,⟨(R u93 Z1490 93),(R Z5636 u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2345 u125 125),Z6370,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3619,(R Z7252 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4014 u76 76) u107 107),Z7547,(R u65 Z67 65)⟩,⟨Z899,Z4985,Z899,Z899⟩,⟨Z1729,(R (R Z5781 u106 106) u124 124),Z1729,Z1729⟩,⟨Z2659,Z6634,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z325 71),Z4295,(R Z7742 u28 28),(R u71 Z325 71)⟩,⟨Z1105,Z5298,Z1105,Z1105⟩,⟨(R u117 Z1900 117),Z5978,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2955 121),(R Z6878 u44 44),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R Z4579 u106 106),(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z5431,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2058,(R Z6194 u28 28),Z2058,Z2058⟩,⟨Z3439,(R Z7124 u44 44),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4782 u76 76) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1553,(R (R Z5663 u106 106) u107 107),Z1553,Z1553⟩,⟨(R (R Z2427 u45 45) u63 63),(R u61 Z6431 61),(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,⟨Z3690,Z7280,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4078,Z7607,(R Z162 u20 20)⟩,⟨(R Z941 u20 20),(R Z5016 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1765,(R (R Z5821 u45 45) u124 124),Z1765,Z1765⟩,⟨(R u52 Z2683 52),(R u61 (R Z6699 u44 44) 61),(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u7 Z341 7),Z4346,Z7776,(R u7 Z341 7)⟩,⟨(R u7 Z1145 7),Z5347,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6042,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z3209 126),(R Z6936 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4631 u45 45),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1341,Z5500,Z1341,Z1341⟩,⟨Z2078,(R u61 Z6251 61),Z2078,Z2078⟩,⟨Z3503,Z7158,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4847 u76 76) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u93 Z1590 93),(R Z5692 u63 63),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6494 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3750,(R (R Z7358 u28 28) u44 44),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R Z7446 u28 28),(R u65 Z22 65)⟩,⟨Z800,(R (R Z4887 u76 76) u124 124),Z800,Z800⟩,⟨Z1643,(R Z5736 u124 124),Z1643,Z1643⟩,⟨(R u121 Z2535 121),(R Z6546 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z268,(R Z4218 u107 107),Z7662,Z268⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5050 u63 63),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1822,Z5854,Z1822,Z1822⟩,⟨(R u117 Z2855 117),(R Z6783 u28 28),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4482 u45 45),(R Z7823 u44 44),(R u65 Z418 65)⟩,⟨(R Z1208 u20 20),(R Z5376 u106 106),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u7 Z1987 7),Z6110,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3337,Z7016,Z3337,Z3337⟩⟩,⟨⟨Z657,(R Z4691 u63 63),Z657,Z657⟩,⟨(R u84 Z1422 84),(R Z5614 u106 106),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R (R Z2292 u76 76) u106 106) u107 107) u124 124),Z6326,(R (R (R (R Z2292 u76 76) u106 106) u107 107) u124 124),(R (R (R (R Z2292 u76 76) u106 106) u107 107) u124 124)⟩,⟨Z3572,Z7224,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3911,Z7474,(R u1 Z38 1)⟩,⟨(R u65 Z849 65),Z4934,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1695 65),(R (R (R Z5766 u45 45) u106 106) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6586 u44 44),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨Z298,Z4272,(R Z7708 u44 44),Z298⟩,⟨Z1076,(R Z5257 u63 63),Z1076,Z1076⟩,⟨Z1859,(R u61 Z5919 61),Z1859,Z1859⟩,⟨(R u52 Z2897 52),(R Z6845 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z456,(R Z4546 u124 124),Z456,Z456⟩,⟨Z1228,(R Z5401 u124 124),Z1228,Z1228⟩,⟨(R u71 Z2023 71),(R u61 (R Z6155 u44 44) 61),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3386,Z7069,Z3386,Z3386⟩⟩,⟨⟨Z691,(R (R Z4732 u63 63) u124 124),Z691,Z691⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5641 u124 124),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u126 Z2382 126),(R u61 Z6383 61),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3644,Z7258,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4026 u76 76),(R Z7553 u44 44),(R u65 Z71 65)⟩,⟨(R u84 Z904 84),(R Z4990 u63 63),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1741,(R (R (R Z5788 u63 63) u106 106) u124 124),Z1741,Z1741⟩,⟨(R Z2663 u116 116),Z6650,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4306 u124 124),(R Z7749 u28 28),(R u71 Z329 71)⟩,⟨Z1119,(R Z5305 u124 124),Z1119,Z1119⟩,⟨(R u117 Z1909 117),Z5994,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2962 121),Z6902,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z514,(R (R Z4587 u63 63) u106 106),Z514,Z514⟩,⟨Z1316,(R Z5445 u107 107),Z1316,Z1316⟩,⟨Z2064,Z6202,Z2064,Z2064⟩,⟨Z3446,(R Z7131 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4791 u45 45) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1576 u29 29) u63 63),(R (R Z5670 u106 106) u124 124),(R (R Z1576 u29 29) u63 63),(R (R Z1576 u29 29) u63 63)⟩,⟨Z2435,Z6446,Z2435,Z2435⟩,⟨Z3696,(R Z7287 u44 44),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4084 u106 106),(R Z7614 u44 44),(R Z166 u20 20)⟩,⟨(R u84 Z947 84),(R Z5026 u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1782,(R (R Z5826 u45 45) u124 124),Z1782,Z1782⟩,⟨(R u117 Z2757 117),Z6735,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4363 u124 124),Z7782,(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),Z5352,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1955,Z6050,Z1955,Z1955⟩,⟨Z3256,(R Z6955 u44 44),Z3256,Z3256⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4643 u45 45) u124 124),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z5589 u107 107),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨Z2082,(R u61 Z6271 61),Z2082,Z2082⟩,⟨Z3522,(R Z7169 u44 44),Z3522,Z3522⟩⟩,⟨⟨Z758,(R (R Z4857 u76 76) u124 124),Z758,Z758⟩,⟨(R u93 Z1595 93),(R Z5697 u63 63),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6506,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3757,Z7377,Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3763,Z7391,(R u1 Z6 1)⟩,⟨Z774,(R (R Z4865 u76 76) u106 106),Z774,Z774⟩,⟨Z1614,(R Z5706 u63 63),Z1614,Z1614⟩,⟨Z2487,(R u61 Z6515 61),Z2487,Z2487⟩⟩,⟨⟨Z194,Z4100,Z7624,Z194⟩,⟨(R u84 Z997 84),(R (R Z5035 u45 45) u63 63),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1792,(R (R Z5835 u45 45) u124 124),Z1792,Z1792⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z6744 u44 44),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4439 u45 45),(R Z7799 u44 44),(R u71 Z366 71)⟩,⟨(R u71 Z1169 71),Z5357,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1968,(R u61 (R Z6063 u28 28) 61),Z1968,Z1968⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6978 u44 44),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z629,(R Z4666 u124 124),Z629,Z629⟩,⟨Z1375,(R Z5596 u124 124),Z1375,Z1375⟩,⟨(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),Z6294,(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58)⟩,⟨Z3533,Z7195,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3860,Z7454,(R u65 Z27 65)⟩,⟨Z808,(R (R Z4893 u63 63) u76 76),Z808,Z808⟩,⟨(R Z1655 u128 128),(R Z5742 u63 63),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 Z2547 121),(R u61 (R (R Z6555 u28 28) u44 44) 61),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z287,Z4235,Z7672,Z287⟩,⟨Z1023,(R Z5206 u124 124),Z1023,Z1023⟩,⟨Z1831,(R (R Z5862 u63 63) u124 124),Z1831,Z1831⟩,⟨(R u117 Z2863 117),(R Z6808 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4506 u124 124),Z7831,(R u65 Z428 65)⟩,⟨(R u84 Z1215 84),(R Z5385 u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u7 Z1996 7),Z6126,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3355,Z7024,Z3355,Z3355⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4703 u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u93 Z1476 93),(R Z5626 u45 45),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2330,Z6346,Z2330,Z2330⟩,⟨Z3610,(R Z7234 u44 44),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3986 u76 76),(R Z7508 u44 44),(R u1 Z43 1)⟩,⟨Z882,Z4947,Z882,Z882⟩,⟨(R u65 Z1704 65),(R (R Z5772 u106 106) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,(R u61 Z6603 61),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z317 7),(R Z4282 u45 45),Z7718,(R u7 Z317 7)⟩,⟨(R Z1097 u30 30),(R Z5280 u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1869 u116 116),Z5954,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z6859 u44 44),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z472,(R (R Z4558 u45 45) u106 106),Z472,Z472⟩,⟨(R u121 Z1271 121),(R Z5407 u63 63),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2044,Z6178,Z2044,Z2044⟩,⟨Z3422,(R Z7085 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z700,(R Z4746 u76 76),Z700,Z700⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5650 u124 124),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R Z2396 u106 106),(R u61 Z6407 61),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3663,Z7272,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4042 u76 76) u124 124),Z7583,(R u7 (R u1 Z101 1) 7)⟩,⟨Z915,(R Z5001 u63 63),Z915,Z915⟩,⟨Z1757,(R Z5804 u107 107),Z1757,Z1757⟩,⟨(R u52 Z2669 52),(R Z6674 u44 44),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z334,(R Z4311 u63 63),(R (R Z7755 u28 28) u44 44),Z334⟩,⟨Z1129,Z5315,Z1129,Z1129⟩,⟨Z1925,Z6010,Z1925,Z1925⟩,⟨(R u121 Z3055 121),Z6912,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4610 u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1328,(R (R Z5471 u106 106) u124 124),Z1328,Z1328⟩,⟨Z2071,(R Z6218 u44 44),Z2071,Z2071⟩,⟨Z3456,Z7147,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4798 u63 63) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u93 Z1582 93),(R Z5681 u45 45),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2449 u107 107),(R u61 Z6459 61),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3713,Z7325,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3793,Z7416,(R u1 Z15 1)⟩,⟨Z780,(R (R (R Z4874 u76 76) u107 107) u124 124),Z780,Z780⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5715 u106 106) u124 124),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2495,Z6530,Z2495,Z2495⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4114 u124 124),(R Z7639 u44 44),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1002 84),(R Z5041 u63 63),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1814,Z5840,Z1814,Z1814⟩,⟨Z2825,Z6753,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z370 71),Z4451,(R Z7808 u44 44),(R u71 Z370 71)⟩,⟨(R u71 Z1175 71),Z5367,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1974 u118 118),Z6074,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3319,(R Z6995 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z638,Z4675,Z638,Z638⟩,⟨Z1388,Z5605,Z1388,Z1388⟩,⟨Z2207,(R u61 Z6307 61),Z2207,Z2207⟩,⟨Z3550,Z7204,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,(R Z7464 u44 44),(R u65 Z31 65)⟩,⟨(R u1 Z814 1),(R (R Z4901 u76 76) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,(R Z5750 u124 124),Z1659,Z1659⟩,⟨Z2560,(R u61 (R Z6567 u28 28) 61),Z2560,Z2560⟩⟩,⟨⟨Z291,Z4254,(R Z7690 u28 28),Z291⟩,⟨(R u117 Z1053 117),Z5244,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1846,(R (R Z5872 u63 63) u124 124),Z1846,Z1846⟩,⟨Z2868,Z6815,Z2868,Z2868⟩⟩,⟨⟨Z440,(R Z4512 u63 63),(R Z7837 u44 44),Z440⟩,⟨(R u84 Z1221 84),(R Z5392 u45 45),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u71 Z2012 71),Z6134,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3373,Z7042,Z3373,Z3373⟩⟩,⟨⟨Z682,(R Z4707 u63 63),Z682,Z682⟩,⟨(R u93 Z1484 93),(R (R Z5631 u45 45) u63 63),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2339,(R u61 Z6359 61),Z2339,Z2339⟩,⟨Z3615,(R Z7244 u44 44),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4002 u76 76),Z7532,(R u65 Z64 65)⟩,⟨(R u84 Z892 84),Z4960,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1723,(R (R Z5777 u106 106) u124 124),Z1723,Z1723⟩,⟨Z2656,(R u61 (R Z6615 u44 44) 61),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z321 71),Z4291,(R Z7735 u28 28),(R u71 Z321 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5290 u45 45) u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1896 u45 45) u53 53),Z5970,(R (R Z1896 u45 45) u53 53),(R (R Z1896 u45 45) u53 53)⟩,⟨(R u121 Z2951 121),Z6866,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R Z4570 u106 106),(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5415 u124 124),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2054,(R u61 Z6187 61),Z2054,Z2054⟩,⟨Z3430,(R Z7108 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z704,(R Z4768 u76 76),Z704,Z704⟩,⟨(R u126 Z1544 126),Z5658,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2423 u45 45),Z6418,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3675,Z7277,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4058,(R Z7594 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z935,(R Z5011 u63 63),Z935,Z935⟩,⟨(R Z1762 u106 106),(R (R Z5814 u107 107) u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u52 Z2677 52),(R Z6690 u44 44),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4334 u107 107),(R (R Z7763 u28 28) u44 44),(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),Z5340,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R u61 Z6031 61),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),Z6925,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z548,(R Z4627 u45 45),Z548,Z548⟩,⟨Z1338,Z5494,Z1338,Z1338⟩,⟨Z2075,Z6234,Z2075,Z2075⟩,⟨Z3489,(R Z7154 u44 44),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4836 u76 76) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1586,(R (R Z5686 u45 45) u63 63),Z1586,Z1586⟩,⟨(R Z2453 u107 107),(R Z6478 u44 44),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3719,(R Z7339 u44 44),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3820,Z7427,(R u65 Z19 65)⟩,⟨Z794,(R (R (R Z4882 u45 45) u63 63) u76 76),Z794,Z794⟩,⟨Z1637,(R Z5729 u45 45),Z1637,Z1637⟩,⟨(R Z2504 u128 128),(R u61 (R Z6539 u28 28) 61),(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4203,Z7653,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1010 84),(R Z5046 u63 63),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1818,(R Z5846 u63 63),Z1818,Z1818⟩,⟨(R u117 Z2852 117),(R Z6760 u44 44),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4466 u63 63),(R Z7819 u44 44),(R u1 Z392 1)⟩,⟨(R Z1203 u20 20),(R Z5372 u63 63),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1981 7),(R Z6086 u44 44),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3328,(R Z7005 u44 44),Z3328,Z3328⟩⟩,⟨⟨Z652,(R Z4688 u124 124),Z652,Z652⟩,⟨Z1392,(R Z5610 u106 106),Z1392,Z1392⟩,⟨(R (R (R Z2289 u106 106) u107 107) u124 124),Z6318,(R (R (R Z2289 u106 106) u107 107) u124 124),(R (R (R Z2289 u106 106) u107 107) u124 124)⟩,⟨Z3568,Z7220,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z35,Z3881,(R Z7470 u44 44),Z35⟩,⟨(R u65 Z843 65),(R Z4927 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),(R (R Z5762 u45 45) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2607 u116 116) u118 118),(R u61 Z6579 61),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨Z295,Z4266,Z7700,Z295⟩,⟨(R u117 Z1062 117),(R Z5250 u45 45),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1853,(R u61 Z5907 61),Z1853,Z1853⟩,⟨(R u52 Z2884 52),(R Z6841 u28 28),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨Z453,(R Z4523 u45 45),Z453,Z453⟩,⟨(R u84 Z1225 84),Z5397,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2019 71),(R u61 Z6143 61),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3382,(R Z7049 u44 44),Z3382,Z3382⟩⟩,⟨⟨Z687,(R Z4726 u63 63),Z687,Z687⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5637 u63 63),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R Z2346 u125 125),Z6374,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3620,(R (R Z7253 u28 28) u44 44),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4018 u45 45) u76 76),(R Z7548 u44 44),(R u65 Z68 65)⟩,⟨(R u84 Z901 84),Z4986,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1735,(R (R Z5782 u63 63) u106 106),Z1735,Z1735⟩,⟨(R Z2660 u116 116),(R Z6638 u44 44),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4302,(R Z7743 u28 28),(R u71 Z326 71)⟩,⟨Z1107,(R Z5301 u124 124),Z1107,Z1107⟩,⟨Z1902,Z5986,Z1902,Z1902⟩,⟨(R u121 Z2956 121),(R Z6880 u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z493,(R (R Z4582 u106 106) u124 124),Z493,Z493⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z5437,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2059,(R u61 (R Z6195 u28 28) 61),Z2059,Z2059⟩,⟨Z3441,(R Z7128 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4783 u63 63) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1558,(R Z5666 u106 106),Z1558,Z1558⟩,⟨Z2429,(R Z6434 u44 44),Z2429,Z2429⟩,⟨Z3691,Z7282,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z163,Z4079,(R Z7608 u44 44),Z163⟩,⟨(R Z942 u20 20),(R Z5018 u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1770,(R (R Z5822 u45 45) u63 63),Z1770,Z1770⟩,⟨(R u52 (R Z2689 u20 20) 52),(R Z6727 u44 44),(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨(R u7 Z342 7),Z4350,Z7777,(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),Z5349,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1951,(R u61 Z6043 61),Z1951,Z1951⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z6939,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4632 u45 45),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1358,(R Z5506 u124 124),Z1358,Z1358⟩,⟨Z2079,(R u61 (R Z6255 u28 28) 61),Z2079,Z2079⟩,⟨Z3505,(R Z7159 u44 44),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4848 u63 63) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u93 Z1591 93),Z5693,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R u61 (R Z6495 u28 28) 61),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3753,Z7370,Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R Z7447 u28 28),(R u65 Z23 65)⟩,⟨Z804,(R (R Z4888 u63 63) u76 76),Z804,Z804⟩,⟨Z1644,(R Z5737 u63 63),Z1644,Z1644⟩,⟨(R u121 (R u117 Z2538 117) 121),(R u61 (R Z6547 u28 28) 61),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z269,(R Z4223 u45 45),(R Z7663 u44 44),Z269⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5054 u124 124),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u52 Z1824 52),(R Z5855 u124 124),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2856,Z6785,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z421 65),(R Z4484 u45 45),Z7824,(R u65 Z421 65)⟩,⟨(R u84 Z1209 84),(R Z5377 u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1990 7),(R u61 Z6111 61),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3339,Z7017,Z3339,Z3339⟩⟩,⟨⟨Z663,Z4697,Z663,Z663⟩,⟨(R u84 Z1425 84),(R (R Z5615 u106 106) u124 124),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u124 124),Z6330,(R (R (R Z2293 u76 76) u107 107) u124 124),(R (R (R Z2293 u76 76) u107 107) u124 124)⟩,⟨Z3575,Z7226,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3935 u106 106),(R Z7475 u44 44),(R u1 Z39 1)⟩,⟨Z859,(R Z4935 u124 124),Z859,Z859⟩,⟨(R u65 Z1698 65),(R (R (R Z5767 u45 45) u63 63) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,(R u61 (R Z6587 u44 44) 61),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z306 7),(R Z4274 u106 106),Z7712,(R u7 Z306 7)⟩,⟨Z1077,(R Z5266 u124 124),Z1077,Z1077⟩,⟨Z1862,(R u61 Z5923 61),Z1862,Z1862⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6847 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z459,(R Z4547 u124 124),Z459,Z459⟩,⟨Z1232,(R Z5402 u63 63),Z1232,Z1232⟩,⟨Z2030,Z6166,Z2030,Z2030⟩,⟨Z3388,(R Z7072 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z692,(R Z4734 u76 76),Z692,Z692⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5642 u63 63),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u126 Z2384 126),(R Z6386 u44 44),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3645,Z7265,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,(R Z4027 u76 76),(R Z7557 u44 44),Z88⟩,⟨(R u84 Z905 84),Z4991,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1744,(R (R Z5791 u45 45) u107 107),Z1744,Z1744⟩,⟨(R Z2664 u116 116),Z6654,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4307 u124 124),(R (R Z7750 u28 28) u44 44),(R u71 Z330 71)⟩,⟨(R Z1124 u118 118),(R Z5306 u63 63),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u117 Z1911 117),Z5998,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2963 121),Z6903,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z515,(R (R Z4590 u45 45) u107 107),Z515,Z515⟩,⟨Z1317,(R Z5452 u124 124),Z1317,Z1317⟩,⟨Z2067,Z6206,Z2067,Z2067⟩,⟨Z3449,(R Z7132 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z720 7),(R Z4793 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1577 u29 29) u63 63),(R (R Z5671 u63 63) u106 106),(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨Z2437,(R u61 Z6447 61),Z2437,Z2437⟩,⟨Z3707,(R Z7289 u44 44),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4086 u107 107),Z7615,(R u84 Z179 84)⟩,⟨(R u84 Z948 84),(R (R Z5027 u107 107) u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1787,(R (R Z5827 u45 45) u63 63),Z1787,Z1787⟩,⟨(R u117 Z2758 117),Z6737,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4366 u63 63),(R Z7783 u44 44),(R u71 Z362 71)⟩,⟨(R u71 Z1161 71),(R Z5353 u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1957,Z6054,Z1957,Z1957⟩,⟨Z3257,Z6964,Z3257,Z3257⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4646 u45 45) u63 63),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1370,(R Z5590 u45 45),Z1370,Z1370⟩,⟨(R u121 Z2126 121),(R u61 Z6275 61),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3524,Z7181,Z3524,Z3524⟩⟩,⟨⟨Z762,(R (R Z4858 u63 63) u76 76),Z762,Z762⟩,⟨Z1597,Z5699,Z1597,Z1597⟩,⟨Z2481,(R u61 Z6507 61),Z2481,Z2481⟩,⟨Z3758,Z7378,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3780,(R Z7394 u44 44),(R u1 Z7 1)⟩,⟨Z775,(R (R (R Z4866 u76 76) u106 106) u124 124),Z775,Z775⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5707 u63 63) u124 124),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2489,(R Z6518 u44 44),Z2489,Z2489⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4102,(R Z7629 u44 44),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z998 84),Z5036,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1794,(R (R Z5836 u45 45) u63 63),Z1794,Z1794⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6745,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),Z4446,Z7800,(R u71 Z367 71)⟩,⟨(R u71 Z1171 71),Z5358,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1971 u118 118),Z6066,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z3263 u125 125),(R Z6988 u44 44),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u93 Z631 93),(R Z4667 u124 124),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1377,(R Z5597 u63 63),Z1377,Z1377⟩,⟨(R (R (R Z2160 u41 41) u44 44) u58 58),Z6298,(R (R (R Z2160 u41 41) u44 44) u58 58),(R (R (R Z2160 u41 41) u44 44) u58 58)⟩,⟨Z3545,(R Z7198 u44 44),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3861,(R Z7457 u44 44),(R u65 Z28 65)⟩,⟨(R Z809 u76 76),(R Z4895 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1656 u128 128),Z5744,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u121 Z2548 121),(R Z6558 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z288,(R Z4246 u124 124),(R Z7674 u44 44),Z288⟩,⟨(R Z1044 u29 29),(R Z5207 u63 63),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u52 Z1834 52),(R Z5866 u124 124),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u117 Z2864 117),Z6811,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4509 u63 63),(R Z7833 u44 44),(R u65 Z430 65)⟩,⟨Z1217,(R Z5387 u107 107),Z1217,Z1217⟩,⟨(R u7 Z1997 7),(R u61 Z6127 61),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3357,(R Z7033 u44 44),Z3357,Z3357⟩⟩,⟨⟨Z679,(R Z4704 u124 124),Z679,Z679⟩,⟨(R u93 Z1478 93),(R Z5627 u45 45),(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨Z2332,Z6350,Z2332,Z2332⟩,⟨Z3611,Z7241,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3988 u76 76),(R Z7518 u44 44),(R u1 Z44 1)⟩,⟨Z884,Z4949,Z884,Z884⟩,⟨Z1706,(R (R Z5773 u63 63) u106 106),Z1706,Z1706⟩,⟨Z2651,Z6610,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z318 71),(R Z4283 u45 45),(R Z7719 u44 44),(R u71 Z318 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5286 u45 45),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1870 u116 116),Z5958,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6860,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z483,(R (R Z4559 u45 45) u106 106),Z483,Z483⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5409,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2047,Z6182,Z2047,Z2047⟩,⟨Z3425,Z7100,Z3425,Z3425⟩⟩,⟨⟨Z701,(R Z4748 u76 76),Z701,Z701⟩,⟨(R u126 Z1539 126),(R (R Z5652 u63 63) u124 124),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2401,(R u61 (R Z6411 u28 28) 61),Z2401,Z2401⟩,⟨Z3670,Z7273,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4043 u76 76) u124 124),(R Z7590 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z917,Z5007,Z917,Z917⟩,⟨(R Z1759 u106 106),(R (R Z5805 u107 107) u124 124),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u52 Z2671 52),(R u61 (R Z6675 u44 44) 61),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4312 u63 63),(R Z7758 u28 28),(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),Z5321,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1928,(R Z6014 u44 44),Z1928,Z1928⟩,⟨(R u121 Z3057 121),(R Z6913 u44 44),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4614 u107 107) u124 124),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1331,(R Z5482 u45 45),Z1331,Z1331⟩,⟨Z2072,(R u61 (R Z6219 u44 44) 61),Z2072,Z2072⟩,⟨Z3469,(R Z7148 u44 44),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z736 71),(R Z4826 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u93 Z1583 93),(R Z5682 u45 45),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2450 u107 107),Z6466,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3715,Z7327,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3795,Z7418,(R u1 Z16 1)⟩,⟨Z782,(R (R Z4877 u45 45) u76 76),Z782,Z782⟩,⟨Z1633,(R (R Z5716 u63 63) u106 106),Z1633,Z1633⟩,⟨Z2498,(R u61 Z6531 61),Z2498,Z2498⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4115 u124 124),(R Z7645 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1004 84),Z5042,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1815 u107 107),(R Z5841 u124 124),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2848 u53 53),(R Z6754 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z386,Z4458,Z7809,Z386⟩,⟨Z1182,Z5368,Z1182,Z1182⟩,⟨(R Z1975 u118 118),(R u61 Z6075 61),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3321,(R Z6996 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u93 Z641 93),Z4681,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1389,(R Z5606 u124 124),Z1389,Z1389⟩,⟨(R (R (R Z2210 u41 41) u44 44) u59 59),(R Z6310 u28 28),(R (R (R Z2210 u41 41) u44 44) u59 59),(R (R (R Z2210 u41 41) u44 44) u59 59)⟩,⟨Z3563,Z7208,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,Z7465,(R u65 Z32 65)⟩,⟨(R u1 Z817 1),(R (R Z4902 u63 63) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1663 1),(R (R Z5752 u63 63) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u52 Z2576 52),Z6570,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨Z292,Z4262,(R Z7691 u28 28),Z292⟩,⟨(R u93 Z1054 93),(R Z5245 u124 124),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1848,(R u61 Z5875 61),Z1848,Z1848⟩,⟨Z2869,(R Z6825 u44 44),Z2869,Z2869⟩⟩,⟨⟨Z444,(R Z4514 u106 106),(R Z7839 u44 44),Z444⟩,⟨Z1222,(R Z5394 u45 45),Z1222,Z1222⟩,⟨(R u71 Z2013 71),Z6138,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3375,(R Z7043 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z683,(R Z4721 u124 124),Z683,Z683⟩,⟨(R u93 Z1485 93),Z5632,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2342 u125 125),(R u61 (R Z6363 u28 28) 61),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3616,(R Z7249 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4010 u76 76) u106 106),(R Z7535 u44 44),(R u65 Z65 65)⟩,⟨(R u84 Z894 84),Z4963,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1724,(R (R Z5778 u63 63) u106 106),Z1724,Z1724⟩,⟨Z2657,Z6618,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z322 71),Z4292,(R (R Z7737 u28 28) u44 44),(R u71 Z322 71)⟩,⟨Z1103,Z5293,Z1103,Z1103⟩,⟨(R (R Z1897 u45 45) u53 53),(R u61 Z5971 61),(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨(R u121 Z2952 121),(R Z6870 u44 44),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z4571 u106 106),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5416 u63 63),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2055,Z6190,Z2055,Z2055⟩,⟨Z3433,(R Z7114 u44 44),Z3433,Z3433⟩⟩,⟨⟨Z705,(R (R Z4774 u76 76) u106 106),Z705,Z705⟩,⟨(R u126 Z1545 126),(R Z5661 u124 124),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2425 u45 45) u63 63),Z6422,(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,⟨Z3677,Z7278,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z141,Z4060,(R Z7596 u28 28),Z141⟩,⟨(R Z938 u20 20),(R (R Z5013 u45 45) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1763 u106 106),(R Z5817 u45 45),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u52 Z2678 52),(R u61 (R Z6691 u44 44) 61),(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4338 u45 45),(R (R Z7765 u28 28) u44 44),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),(R Z5344 u45 45),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6034,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z3205 126),Z6927,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z551,(R Z4628 u45 45),Z551,Z551⟩,⟨Z1339,Z5496,Z1339,Z1339⟩,⟨Z2076,Z6246,Z2076,Z2076⟩,⟨Z3498,Z7155,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4837 u63 63) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1588,Z5690,Z1588,Z1588⟩,⟨Z2454,(R u61 (R Z6479 u44 44) 61),Z2454,Z2454⟩,⟨Z3722,Z7346,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R Z7430 u44 44),(R u65 Z20 65)⟩,⟨Z798,(R Z4883 u76 76),Z798,Z798⟩,⟨Z1638,(R (R Z5730 u45 45) u124 124),Z1638,Z1638⟩,⟨(R Z2505 u128 128),(R Z6542 u28 28),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z247,Z4211,Z7655,Z247⟩,⟨(R u84 Z1013 84),Z5048,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1819,(R Z5850 u124 124),Z1819,Z1819⟩,⟨(R u117 Z2853 117),(R Z6775 u44 44),(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4474 u106 106),Z7820,(R u1 Z398 1)⟩,⟨(R Z1205 u20 20),(R (R Z5374 u45 45) u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1984 7),(R u61 (R Z6087 u44 44) 61),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3333,Z7009,Z3333,Z3333⟩⟩,⟨⟨Z653,(R Z4689 u63 63),Z653,Z653⟩,⟨Z1393,(R Z5611 u106 106),Z1393,Z1393⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6322,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3569,Z7222,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3895 u76 76),Z7471,(R u1 Z36 1)⟩,⟨(R u65 Z845 65),Z4931,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),(R (R Z5763 u45 45) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6582,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨Z296,Z4270,(R Z7701 u44 44),Z296⟩,⟨(R u117 (R u93 Z1064 93) 117),Z5253,(R u117 (R u93 Z1064 93) 117),(R u117 (R u93 Z1064 93) 117)⟩,⟨Z1855,(R u61 Z5911 61),Z1855,Z1855⟩,⟨(R u52 Z2885 52),(R Z6843 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z454,Z4531,Z454,Z454⟩,⟨(R u84 Z1226 84),Z5398,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u71 Z2021 71),Z6150,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3384,(R Z7058 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z689,(R (R Z4730 u63 63) u124 124),Z689,Z689⟩,⟨(R (R u93 Z1496 93) u125 125),Z5638,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R Z2347 u125 125),Z6378,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3633,(R Z7254 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4019 u45 45) u76 76),Z7549,(R u65 Z69 65)⟩,⟨(R u84 Z902 84),Z4988,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1736,(R (R Z5786 u106 106) u124 124),Z1736,Z1736⟩,⟨(R Z2661 u116 116),(R u61 (R Z6639 u44 44) 61),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4303,(R (R Z7744 u28 28) u44 44),(R u71 Z327 71)⟩,⟨Z1108,(R Z5302 u63 63),Z1108,Z1108⟩,⟨(R u117 Z1903 117),(R Z5990 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2957 121),(R Z6891 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z497,(R (R Z4583 u106 106) u124 124),Z497,Z497⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z5440,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z2061,Z6198,Z2061,Z2061⟩,⟨Z3443,(R Z7129 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z714 7),(R Z4787 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1559,(R Z5667 u106 106),Z1559,Z1559⟩,⟨Z2430,(R u61 (R Z6435 u44 44) 61),Z2430,Z2430⟩,⟨Z3692,(R Z7283 u44 44),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4082 u106 106),Z7612,(R Z164 u20 20)⟩,⟨Z943,(R (R Z5019 u106 106) u124 124),Z943,Z943⟩,⟨Z1773,(R Z5823 u45 45),Z1773,Z1773⟩,⟨(R u52 (R Z2691 u20 20) 52),Z6728,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩⟩,⟨⟨(R u7 Z343 7),Z4358,(R Z7778 u44 44),(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),(R Z5350 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1952,Z6046,Z1952,Z1952⟩,⟨Z3254,Z6941,Z3254,Z3254⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4639 u45 45),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z5587,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2080,Z6266,Z2080,Z2080⟩,⟨Z3517,(R Z7163 u44 44),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z751 71),(R Z4853 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u93 Z1592 93),Z5695,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6498,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3755,Z7372,Z3755,Z3755⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R (R Z7449 u28 28) u44 44),(R u65 Z24 65)⟩,⟨(R Z805 u76 76),(R Z4889 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1646,Z5738,Z1646,Z1646⟩,⟨(R u121 Z2541 121),(R Z6550 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z270,Z4227,Z7667,Z270⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5055 u63 63),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1825,(R Z5856 u63 63),Z1825,Z1825⟩,⟨Z2859,Z6786,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z422 65),Z4490,Z7826,(R u65 Z422 65)⟩,⟨Z1210,(R Z5379 u106 106),Z1210,Z1210⟩,⟨(R u7 Z1992 7),Z6114,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3351,(R Z7018 u44 44),Z3351,Z3351⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4698,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u84 Z1431 84),(R (R Z5616 u63 63) u106 106),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z6334 u44 44),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z3579,Z7227,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3967 u124 124),(R Z7479 u44 44),(R u1 Z40 1)⟩,⟨Z864,(R Z4936 u63 63),Z864,Z864⟩,⟨(R u65 Z1700 65),(R Z5768 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2619 52),Z6590,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u7 Z313 7),(R Z4275 u106 106),Z7713,(R u7 Z313 7)⟩,⟨Z1079,(R Z5270 u106 106),Z1079,Z1079⟩,⟨(R Z1865 u116 116),(R u61 Z5931 61),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2914,(R Z6852 u44 44),Z2914,Z2914⟩⟩,⟨⟨Z460,(R Z4549 u63 63),Z460,Z460⟩,⟨(R u121 Z1265 121),Z5403,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2032,Z6170,Z2032,Z2032⟩,⟨Z3390,Z7074,Z3390,Z3390⟩⟩,⟨⟨Z693,(R Z4735 u76 76),Z693,Z693⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5644,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u126 Z2388 126),(R u61 (R Z6387 u44 44) 61),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3649,Z7266,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4030 u76 76),(R Z7563 u44 44),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z906 84),(R Z4993 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1750,(R (R (R Z5794 u45 45) u107 107) u124 124),Z1750,Z1750⟩,⟨Z2665,(R Z6658 u44 44),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z331 71),(R Z4308 u124 124),(R Z7751 u28 28),(R u71 Z331 71)⟩,⟨(R Z1126 u118 118),(R Z5310 u124 124),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u117 Z1914 117),Z6002,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6905,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z531,(R Z4594 u107 107),Z531,Z531⟩,⟨Z1322,(R Z5462 u124 124),Z1322,Z1322⟩,⟨Z2068,Z6210,Z2068,Z2068⟩,⟨Z3452,(R (R Z7133 u28 28) u44 44),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z722 7),(R Z4794 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1579 u29 29) u63 63),(R Z5675 u107 107),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨Z2441,Z6450,Z2441,Z2441⟩,⟨Z3708,(R Z7297 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4091 u45 45),Z7617,(R u84 Z183 84)⟩,⟨(R u84 Z950 84),(R Z5030 u45 45),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1788,(R Z5829 u45 45),Z1788,Z1788⟩,⟨(R u117 Z2761 117),(R Z6738 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z363 71),Z4422,(R Z7787 u44 44),(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),(R Z5354 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1961,Z6058,Z1961,Z1961⟩,⟨(R (R Z3258 u125 125) u128 128),Z6965,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),Z4651,(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1372,Z5591,Z1372,Z1372⟩,⟨(R u121 Z2128 121),(R Z6278 u44 44),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3528,Z7189,Z3528,Z3528⟩⟩,⟨⟨Z764,(R (R (R Z4860 u45 45) u76 76) u106 106),Z764,Z764⟩,⟨Z1598,(R Z5700 u124 124),Z1598,Z1598⟩,⟨Z2482,Z6510,Z2482,Z2482⟩,⟨Z3759,Z7382,Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31728 ok31728)
