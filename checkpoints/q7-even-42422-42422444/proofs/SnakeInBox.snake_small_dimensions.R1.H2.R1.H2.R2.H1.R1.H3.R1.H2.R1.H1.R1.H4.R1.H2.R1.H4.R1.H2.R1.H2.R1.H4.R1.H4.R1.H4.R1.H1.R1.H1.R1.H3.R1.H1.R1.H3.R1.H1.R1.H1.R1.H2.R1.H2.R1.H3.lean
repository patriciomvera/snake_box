import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s30812 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 810742494416699416) (lf 57349) (lf 57349)) (node (lf 105563922088092) (lf 8456700000) (lf 105563922088092) (lf 105563922088092)) (node (lf 13758931139) (lf 828759098526138390) (lf 13758931139) (lf 13758931139)) (lf 16040911055)) (node (node (lf 352267) (lf 8486367050803601473564) (lf 352267) (lf 352267)) (node (lf 96768164659336) (lf 1103478676064174106) (lf 96768164659336) (lf 96768164659336)) (node (lf 8707854109071898132676) (lf 855771897110446112) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 69826438225983)) (node (node (lf 1543675923) (lf 98964100350004) (lf 1543675923) (lf 1543675923)) (node (lf 11216124835161333661712) (lf 1103496271471706186) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14966907031) (lf 999913478834339920) (lf 14966907031) (lf 14966907031)) (lf 3326247)) (node (node (lf 981886983818403986) (lf 102263038083130) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 102816283967642) (lf 7674521151578461880332) (lf 102816283967642) (lf 102816283967642)) (lf 1099008066820014244) (lf 810733703893778460))) (node (node (node (lf 1597573) (lf 8456159256) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 1103472077786349576) (lf 15235113123) (lf 15235113123)) (node (lf 15503777987) (lf 7453376400973216923670) (lf 15503777987) (lf 15503777987)) (lf 132507057660081)) (node (node (lf 112711552835717) (lf 8855473069064303984668) (lf 112711552835717) (lf 112711552835717)) (node (lf 1417261) (lf 1103478676735262756) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 7674737337554715590692) (lf 7449862223) (lf 7449862223)) (lf 3326211)) (node (node (lf 29138736029715) (lf 102262634922038) (lf 29138736029715) (lf 29138736029715)) (node (lf 132504104607889) (lf 6493929528659879837704) (lf 132504104607889) (lf 132504104607889)) (node (lf 999920078253867162) (lf 8781650087062056714310) (lf 999920078253867162) (lf 999920078253867162)) (lf 3227973)) (node (node (lf 88521223348365) (lf 1035933475465379904) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691405471) (lf 882782499758440460) (lf 106115691405471) (lf 106115691405471)) (lf 1108016365720846534) (lf 119855827861558))) (node (node (node (lf 2483200005) (lf 8053751832) (lf 2483200005) (lf 2483200005)) (node (lf 11611185285) (lf 1103475376589717516) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 8781442897289941483546) (lf 1663051) (lf 1663051)) (lf 2007267)) (node (node (lf 1433745) (lf 864785694911365164) (lf 1433745) (lf 1433745)) (node (lf 1062946280693907596) (lf 1103490771766001706) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12396716473473078771728) (lf 828759099868315690) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3244303)) (node (node (lf 810733704834072708) (lf 131948912312374) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3557179412) (lf 828755799051681800) (lf 3557179412) (lf 3557179412)) (lf 12913288357382577569822) (lf 3293521)) (node (node (lf 6375596059) (lf 119854821228628) (lf 6375596059) (lf 6375596059)) (node (lf 106115691323553) (lf 7010528441314304147476) (lf 106115691323553) (lf 106115691323553)) (lf 16040878283) (lf 6443139079))) (node (node (node (lf 319495) (lf 131949851967512) (lf 319495) (lf 319495)) (node (lf 11745419427) (lf 1103496267847827476) (lf 11745419427) (lf 11745419427)) (node (lf 44535388921869) (lf 747685506053357600) (lf 44535388921869) (lf 44535388921869)) (lf 8523800679)) (node (node (lf 5435957257) (lf 98964502659124) (lf 5435957257) (lf 5435957257)) (node (lf 12819243183) (lf 134705074077790) (lf 12819243183) (lf 12819243183)) (node (lf 46734814781461) (lf 855780693203468336) (lf 46734814781461) (lf 46734814781461)) (lf 3244315)) (node (node (lf 50031738724379) (lf 8486367067296275890234) (lf 50031738724379) (lf 50031738724379)) (node (lf 531458844581478422) (lf 6124985642184786214924) (lf 531458844581478422) (lf 531458844581478422)) (lf 15369789603) (lf 3162487)) (node (node (lf 53328528793625) (lf 8486529214475047567450) (lf 53328528793625) (lf 53328528793625)) (node (lf 5570617411) (lf 828750302432985110) (lf 5570617411) (lf 5570617411)) (lf 15906676941) (lf 1080990363466727526)))) (node (node (node (node (lf 548869) (lf 94566456066072) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 1080989262948466788) (lf 2617548835) (lf 2617548835)) (node (lf 13758931077) (lf 7674638250666331865110) (lf 13758931077) (lf 13758931077)) (lf 62129856913489)) (node (node (lf 80999653353768227677749252) (lf 1080949679992766492) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 1103473178908606496) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 891800694129475616) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 69826371108926)) (node (node (lf 1812127763) (lf 1026919679140855860) (lf 1812127763) (lf 1812127763)) (node (lf 12953460911) (lf 134705073422430) (lf 12953460911) (lf 12953460911)) (node (lf 1794139) (lf 130854232637544) (lf 1794139) (lf 1794139)) (lf 3178801)) (node (node (lf 18143888236557) (lf 1035933474257272896) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356244527) (lf 7010483400919983849484) (lf 35738356244527) (lf 35738356244527)) (lf 57731273252903) (lf 94564442800139))) (node (node (node (lf 1335443) (lf 1035930175722176536) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 134702523547656) (lf 55528894275619) (lf 55528894275619)) (node (lf 15503843527) (lf 7674755344256643710998) (lf 15503843527) (lf 15503843527)) (lf 1085498367919390896)) (node (node (lf 918828891648401540) (lf 810742496564248620) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941055082509) (lf 1103496268921569316) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 828759099599880230) (lf 16040730831) (lf 16040730831)) (lf 3227913)) (node (node (lf 46731190542357) (lf 1035933474257109046) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959857203) (lf 828747002958528520) (lf 3959857203) (lf 3959857203)) (lf 14832853197) (lf 3227975)) (node (node (lf 720662262378037388) (lf 112158239785036) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 864796144299262110) (lf 6493929535256949604372) (lf 864796144299262110) (lf 864796144299262110)) (lf 1108016365720617126) (lf 131948911968267))) (node (node (node (lf 10000343173) (lf 126450683084824) (lf 10000343173) (lf 10000343173)) (node (lf 15369281669) (lf 1103496267310956556) (lf 15369281669) (lf 15369281669)) (node (lf 120410416455883) (lf 101165405372442) (lf 120410416455883) (lf 120410416455883)) (lf 2023635)) (node (node (lf 1695879) (lf 94566053740588) (lf 1695879) (lf 1695879)) (node (lf 3288719403) (lf 1103489672657010736) (lf 3288719403) (lf 3288719403)) (node (lf 16174948557) (lf 936849888971980842) (lf 16174948557) (lf 16174948557)) (lf 3178773)) (node (node (lf 30238650343447) (lf 1080989262411497526) (lf 30238650343447) (lf 30238650343447)) (node (lf 101716973740181) (lf 936849886690279432) (lf 101716973740181) (lf 101716973740181)) (lf 53332689952801) (lf 3277151)) (node (node (lf 10805829787) (lf 1035953265466703956) (lf 10805829787) (lf 10805829787)) (node (lf 141300197695665) (lf 7674638249566820237332) (lf 141300197695665) (lf 141300197695665)) (lf 130857723248842) (lf 119855828107354))) (node (node (node (lf 1368199) (lf 774704905868115996) (lf 1368199) (lf 1368199)) (node (lf 11879637157) (lf 1103469879702585366) (lf 11879637157) (lf 11879637157)) (node (lf 43985633099788) (lf 7674638256163890004000) (lf 43985633099788) (lf 43985633099788)) (lf 2023655)) (node (node (lf 9731940489) (lf 864790092555223092) (lf 9731940489) (lf 9731940489)) (node (lf 16040452267) (lf 1103490773108179006) (lf 16040452267) (lf 16040452267)) (node (lf 5704810516) (lf 891817192172601406) (lf 5704810516) (lf 5704810516)) (lf 3178785)) (node (node (lf 102815008792731) (lf 102262635135034) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576050203) (lf 7010429357724455305228) (lf 34638576050203) (lf 34638576050203)) (lf 1859779) (lf 9060679691)) (node (node (lf 53328528777233) (lf 1035947769116541018) (lf 53328528777233) (lf 53328528777233)) (node (lf 13624729795) (lf 6272631657866327261206) (lf 13624729795) (lf 13624729795)) (lf 69826572574823) (lf 131950456012912)))) (node (node (node (node (lf 548875) (lf 102258474139672) (lf 548875) (lf 548875)) (node (lf 11208532131) (lf 1080990362862747750) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 891813891356016662) (lf 1630279) (lf 1630279)) (lf 62129789796432)) (node (node (lf 86321394720901) (lf 981870488727535644) (lf 86321394720901) (lf 86321394720901)) (node (lf 102816082665643) (lf 1103489671583268896) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465223) (lf 828753601907441700) (lf 5436465223) (lf 5436465223)) (lf 3187075)) (node (node (lf 14161191059) (lf 1035926878798266420) (lf 14161191059) (lf 14161191059)) (node (lf 11879686289) (lf 6272523563778688778248) (lf 11879686289) (lf 11879686289)) (node (lf 51683154018330) (lf 891817186803892286) (lf 51683154018330) (lf 51683154018330)) (lf 3309873)) (node (node (lf 17594132414476) (lf 981890279936835648) (lf 17594132414476) (lf 17594132414476)) (node (lf 69823350956063) (lf 765688909446594572) (lf 69823350956063) (lf 69823350956063)) (lf 4353927054535982366758) (lf 918833285130780683))) (node (node (node (lf 1089541) (lf 1026926274868150296) (lf 1089541) (lf 1089541)) (node (lf 10773348927598900822020) (lf 1103492968507588616) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1712327) (lf 828750302701420570) (lf 1712327) (lf 1712327)) (lf 974947)) (node (node (lf 385041) (lf 918828887084285996) (lf 385041) (lf 385041)) (node (lf 97318390292645) (lf 134702523793446) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972615) (lf 891813892429758502) (lf 14966972615) (lf 14966972615)) (lf 3178765)) (node (node (lf 83418980732527781374738436) (lf 112158239719478) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12550840499) (lf 7305631303900850290696) (lf 12550840499) (lf 12550840499)) (lf 1826911) (lf 3162443)) (node (node (lf 990879889489035404) (lf 8855464088253328293964) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 35738356162593) (lf 828747003763834900) (lf 35738356162593) (lf 35738356162593)) (lf 66528037642341) (lf 8456159243))) (node (node (node (lf 13221601413) (lf 1035953265466703896) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 1103472078591655956) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14698520779) (lf 7453376403172240179226) (lf 14698520779) (lf 14698520779)) (lf 1728691)) (node (node (lf 927837191354318982) (lf 1026915281094344748) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3154468903) (lf 1103503966308384816) (lf 3154468903) (lf 3154468903)) (node (lf 1080978823360118928) (lf 7674737340853250474026) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3162391)) (node (node (lf 86871553228934) (lf 126451891093558) (lf 86871553228934) (lf 86871553228934)) (node (lf 1098979476296319124) (lf 7674701293364533772296) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 6510215200) (lf 3178857)) (node (node (lf 10671579287) (lf 1080990361923141716) (lf 10671579287) (lf 10671579287)) (node (lf 1153027620231119024) (lf 7305766418486741418004) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 130857051963562) (lf 9060679776))) (node (node (node (lf 9739988966106397196292) (lf 837755296490635292) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879637129) (lf 1103486372377247766) (lf 11879637129) (lf 11879637129)) (node (lf 130306155323595) (lf 891813892027105312) (lf 130306155323595) (lf 130306155323595)) (lf 991336)) (node (node (lf 10805715081) (lf 918833288083767348) (lf 10805715081) (lf 10805715081)) (node (lf 1450033) (lf 1103496271069052996) (lf 1450033) (lf 1450033)) (node (lf 1827015) (lf 104465953521726) (lf 1827015) (lf 1827015)) (lf 3178789)) (node (node (lf 120409073885339) (lf 102263037886522) (lf 120409073885339) (lf 120409073885339)) (node (lf 32438948806682) (lf 7674512144379207122956) (lf 32438948806682) (lf 32438948806682)) (lf 57181383442500) (lf 9060139032)) (node (node (lf 87045020344130017658339344) (lf 119855224127578) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1613893) (lf 7674584207470803320854) (lf 1613893) (lf 1613893)) (lf 69826438291503) (lf 8456699915)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125351036895256) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 1103463281693196296) (lf 11476983971) (lf 11476983971)) (node (lf 1468229558850871302) (lf 1071957876451164182) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 132507192107185)) (node (node (lf 112710479126669) (lf 85770363469852) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745452195) (lf 134700912672800) (lf 11745452195) (lf 11745452195)) (node (lf 6375989323) (lf 855785095276511268) (lf 6375989323) (lf 6375989323)) (lf 3252619)) (node (node (lf 12013756563) (lf 102260219002934) (lf 12013756563) (lf 12013756563)) (node (lf 132503030833297) (lf 7010429355525432049672) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610245066955) (lf 8191264204709729747014) (lf 122610245066955) (lf 122610245066955)) (lf 3244351)) (node (node (lf 88521223397517) (lf 8486529200181396406336) (lf 88521223397517) (lf 88521223397517)) (node (lf 96111964126363120197550110) (lf 891813890684928012) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 135805726941383) (lf 98965107179572))) (node (node (node (lf 4630585349) (lf 105561572507672) (lf 4630585349) (lf 4630585349)) (node (lf 99517413499043) (lf 1103512759717183496) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027366537) (lf 7674593216869081333786) (lf 14027366537) (lf 14027366537)) (lf 811059)) (node (node (lf 647215) (lf 837764096744439852) (lf 647215) (lf 647215)) (node (lf 97318390243469) (lf 134701315325990) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 101166210678822) (lf 1712209) (lf 1712209)) (lf 3293453)) (node (node (lf 810733704834072708) (lf 8456405046) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12550824083) (lf 6493992579054663139336) (lf 12550824083) (lf 12550824083)) (lf 69825498701855) (lf 3178833)) (node (node (lf 4228128799) (lf 1035940072535146572) (lf 4228128799) (lf 4228128799)) (node (lf 4362469408) (lf 7674566191972782178324) (lf 4362469408) (lf 4362469408)) (lf 16040960227) (lf 105562176995392))) (node (node (node (lf 7231862348606289805445) (lf 1080990361923141656) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10847144907794593103878) (lf 134702523645972) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698504387) (lf 7010501426313609642016) (lf 14698504387) (lf 14698504387)) (lf 2023543)) (node (node (lf 3288473613) (lf 1080958477025542188) (lf 3288473613) (lf 3288473613)) (node (lf 7449468967) (lf 134703329247300) (lf 7449468967) (lf 7449468967)) (node (lf 1728707) (lf 909828291610361904) (lf 1728707) (lf 1728707)) (lf 3293463)) (node (node (lf 18143619751945) (lf 8456699958) (lf 18143619751945) (lf 18143619751945)) (node (lf 279253416822489110) (lf 5534689831825006821388) (lf 279253416822489110) (lf 279253416822489110)) (lf 13060754226330580041762) (lf 3162479)) (node (node (lf 14966579351) (lf 131949851967572) (lf 14966579351) (lf 14966579351)) (node (lf 1597507) (lf 8781541973183208931348) (lf 1597507) (lf 1597507)) (lf 1941677) (lf 1080989263955099748))) (node (node (node (lf 1122437) (lf 7084387479601361141788) (lf 1122437) (lf 1122437)) (node (lf 12416491657) (lf 1103496267982045206) (lf 12416491657) (lf 12416491657)) (node (lf 114912724033677) (lf 1071957877122252832) (lf 114912724033677) (lf 114912724033677)) (lf 2007277)) (node (node (lf 14027071633) (lf 98964100251700) (lf 14027071633) (lf 14027071633)) (node (lf 62126769446929) (lf 1103496271203270726) (lf 62126769446929) (lf 62126769446929)) (node (lf 1630359) (lf 108864000032838) (lf 1630359) (lf 1630359)) (lf 3211559)) (node (node (lf 120409073868947) (lf 8855473085556978401338) (lf 120409073868947) (lf 120409073868947)) (node (lf 102816351084699) (lf 6051207673089068548108) (lf 102816351084699) (lf 102816351084699)) (lf 1099008066820260036) (lf 8053260295)) (node (node (lf 106113677910173) (lf 125352782102624) (lf 106113677910173) (lf 106113677910173)) (node (lf 11953868503918561476612) (lf 8781397859094644441110) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 16175194343) (lf 1035913683047514136))))) (node (node (node (node (node (lf 90117) (lf 94561624227864) (lf 90117) (lf 90117)) (node (lf 105563922088080) (lf 8855473108646722584676) (lf 105563922088080) (lf 105563922088080)) (node (lf 15369543875) (lf 7231916392896497319958) (lf 15369543875) (lf 15369543875)) (lf 16040911023)) (node (node (lf 614411) (lf 864776898415689756) (lf 614411) (lf 614411)) (node (lf 101166211170440) (lf 1103492969715548186) (lf 101166211170440) (lf 101166211170440)) (node (lf 8117504253868195217548) (lf 882793494874718240) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 69826908110942)) (node (node (lf 1812111379) (lf 98964503003188) (lf 1812111379) (lf 1812111379)) (node (lf 11879702701) (lf 134703731245130) (lf 11879702701) (lf 11879702701)) (node (lf 16577716375) (lf 114361558171728) (lf 16577716375) (lf 16577716375)) (lf 3162411)) (node (node (lf 981886983952621714) (lf 918839885153534016) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 855786745484361882) (lf 828747003226963980) (lf 855786745484361882) (lf 855786745484361882)) (lf 1892455) (lf 85770967351324))) (node (node (node (lf 1204359) (lf 864793387331960856) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 1103473177297993736) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1695943) (lf 7674737329858134196246) (lf 1695943) (lf 1695943)) (lf 141303419117745)) (node (node (lf 112711552966797) (lf 1035913684256079900) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055131685) (lf 134702523777060) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 8781541981979301953572) (lf 14027448523) (lf 14027448523)) (lf 3350935)) (node (node (lf 46730922074131) (lf 105558753935414) (lf 46730922074131) (lf 46730922074131)) (node (lf 8855301943827497320592) (lf 828744803935240200) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 999920078253801626) (lf 8191291228506517274698) (lf 999920078253801626) (lf 999920078253801626)) (lf 3342661)) (node (node (lf 121506840682645) (lf 1035933475868033088) (lf 121506840682645) (lf 121506840682645)) (node (lf 864796144299262110) (lf 7453376395475658784780) (lf 864796144299262110) (lf 864796144299262110)) (lf 1108016365720846502) (lf 125353386082358))) (node (node (node (lf 4630683653) (lf 8456405016) (lf 4630683653) (lf 4630683653)) (node (lf 15369347237) (lf 1103478675124649996) (lf 15369347237) (lf 15369347237)) (node (lf 99739700883462732043010058) (lf 855785094605422618) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2007251)) (node (node (lf 1695889) (lf 918828890037256236) (lf 1695889) (lf 1695889)) (node (lf 1062944631225090188) (lf 134701583761450) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027448525) (lf 792726999885283370) (lf 14027448525) (lf 14027448525)) (lf 3260687)) (node (node (lf 98966516703364) (lf 8053850166) (lf 98966516703364) (lf 98966516703364)) (node (lf 29140413874196) (lf 855785093397463048) (lf 29140413874196) (lf 29140413874196)) (lf 14967070927) (lf 3342673)) (node (node (lf 4228112407) (lf 125351037239380) (lf 4228112407) (lf 4228112407)) (node (lf 141300197744817) (lf 7305676346494193844244) (lf 141300197744817) (lf 141300197744817)) (lf 16040878251) (lf 6443139083))) (node (node (node (lf 581639) (lf 8456699928) (lf 581639) (lf 581639)) (node (lf 15503515811) (lf 1103503964429336596) (lf 15503515811) (lf 15503515811)) (node (lf 42336231399437) (lf 828755800662294560) (lf 42336231399437) (lf 42336231399437)) (lf 8523800631)) (node (node (lf 3288604689) (lf 837768493180338228) (lf 3288604689) (lf 3288604689)) (node (lf 16040468655) (lf 16443179112) (lf 16040468655) (lf 16040468655)) (node (lf 5704925252) (lf 7453376415266868084784) (lf 5704925252) (lf 5704925252)) (lf 3277083)) (node (node (lf 85231410240267290920763402) (lf 864793391090106426) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953526453) (lf 6272559594774731063308) (lf 12953526453) (lf 12953526453)) (lf 1892579) (lf 3252619)) (node (node (lf 53330676293663) (lf 1026940569861783642) (lf 53330676293663) (lf 53330676293663)) (node (lf 13356277955) (lf 7305631311597431685142) (lf 13356277955) (lf 13356277955)) (lf 15906676909) (lf 126452897874022)))) (node (node (node (node (lf 548871) (lf 1080962874132037656) (lf 548871) (lf 548871)) (node (lf 2885984291) (lf 1080989263351119972) (lf 2885984291) (lf 2885984291)) (node (lf 15369543813) (lf 8781442895090918227990) (lf 15369543813) (lf 15369543813)) (lf 62129856913457)) (node (node (lf 81000833945388945089052676) (lf 85769960718364) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90067113590792198824411146) (lf 1103478676466827296) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854109071898083468) (lf 8781541979780278698016) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 17248952513)) (node (node (lf 10134659219) (lf 1026919679543509044) (lf 10134659219) (lf 10134659219)) (node (lf 16174686383) (lf 134706147213416) (lf 16174686383) (lf 16174686383)) (node (lf 52232909840411) (lf 882809987549134910) (lf 52232909840411) (lf 52232909840411)) (lf 3211569)) (node (node (lf 15944730714125) (lf 1080969471202066496) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823350956091) (lf 720652913172807692) (lf 69823350956091) (lf 69823350956091)) (lf 61029808365607) (lf 1080958476085461003))) (node (node (node (lf 1597587) (lf 1080966172666970136) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 1103486371437723656) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027382981) (lf 8191264178321450680342) (lf 14027382981) (lf 14027382981)) (lf 9445818464107209818288)) (node (node (lf 918828892453732493) (lf 810742498980167724) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 26391299309604) (lf 134701181108260) (lf 26391299309604) (lf 26391299309604)) (node (lf 13893198023) (lf 7010555472807673069606) (lf 13893198023) (lf 13893198023)) (lf 3260681)) (node (node (lf 46732801155093) (lf 105561169854518) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187619) (lf 6125039683181291503624) (lf 3557187619) (lf 3557187619)) (lf 14832853149) (lf 3260743)) (node (node (lf 990879889489084564) (lf 981896877006602316) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 105565935485086) (lf 828744804740546580) (lf 105565935485086) (lf 105565935485086)) (lf 62129454243941) (lf 9060679734))) (node (node (node (lf 11074084997) (lf 131948912312344) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499013) (lf 134699570495500) (lf 99517413499013) (lf 99517413499013)) (node (lf 13893214411) (lf 1071957876719599642) (lf 13893214411) (lf 13893214411)) (lf 2023603)) (node (node (lf 1433759) (lf 981879284820557868) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 1103490772168654896) (lf 3288719399) (lf 3288719399)) (node (lf 14027432081) (lf 7305766430581369323562) (lf 14027432081) (lf 14027432081)) (lf 3195157)) (node (node (lf 84022336846697872777953286) (lf 125352379449398) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 99517816152213) (lf 999900281473581064) (lf 99517816152213) (lf 99517816152213)) (lf 6510329936) (lf 3318163)) (node (node (lf 10805829783) (lf 1080989262411497556) (lf 10805829783) (lf 10805829783)) (node (lf 141300197695649) (lf 855785094202769428) (lf 141300197695649) (lf 141300197695649)) (lf 130857723248810) (lf 119854821228555))) (node (node (node (lf 1630343) (lf 8855247889082935050268) (lf 1630343) (lf 1630343)) (node (lf 12416508069) (lf 1103473178237517846) (lf 12416508069) (lf 12416508069)) (node (lf 43985633050636) (lf 8781442900588476366880) (lf 43985633050636) (lf 43985633050636)) (lf 8121139304)) (node (node (lf 10805715085) (lf 918833285667848244) (lf 10805715085) (lf 10805715085)) (node (lf 12819226791) (lf 1103503967247908926) (lf 12819226791) (lf 12819226791)) (node (lf 1827027) (lf 909831590682116158) (lf 1827027) (lf 1827027)) (lf 3211553)) (node (node (lf 120407194837147) (lf 102263037788218) (lf 120407194837147) (lf 120407194837147)) (node (lf 34088820293674) (lf 7231790286609372577804) (lf 34088820293674) (lf 34088820293674)) (lf 1859747) (lf 85770966892568)) (node (node (lf 53330676293661) (lf 1035947769519194202) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161633475) (lf 6493992586751244533782) (lf 14161633475) (lf 14161633475)) (lf 62129856897071) (lf 131949449314315)))) (node (node (node (node (lf 286739) (lf 105557411676184) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 126452293894246) (lf 11476967587) (lf 11476967587)) (node (lf 1468216364241534982) (lf 936849887629803542) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 62129789796400)) (node (node (lf 95117487743109) (lf 1026906483659112476) (lf 95117487743109) (lf 95117487743109)) (node (lf 11745468587) (lf 1103490771094913056) (lf 11745468587) (lf 11745468587)) (node (lf 6376005711) (lf 828755800930730020) (lf 6376005711) (lf 6376005711)) (lf 3195139)) (node (node (lf 10403111059) (lf 1080962874669400116) (lf 10403111059) (lf 10403111059)) (node (lf 16174686381) (lf 6493884492663606050824) (lf 16174686381) (lf 16174686381)) (node (lf 50033282596890) (lf 936853183077679166) (lf 50033282596890) (lf 50033282596890)) (lf 3326257)) (node (node (lf 15944663597068) (lf 1026926274868412480) (lf 15944663597068) (lf 15944663597068)) (node (lf 69823216705591) (lf 828759097855049740) (lf 69823216705591) (lf 69823216705591)) (lf 131407143526599) (lf 98965106884660))) (node (node (node (lf 872488965) (lf 1035933474257109016) (lf 872488965) (lf 872488965)) (node (lf 11611185315) (lf 1103496267042521096) (lf 11611185315) (lf 11611185315)) (node (lf 14027382921) (lf 7010483408616565243930) (lf 14027382921) (lf 14027382921)) (lf 974931)) (node (node (lf 647185) (lf 94566053494828) (lf 647185) (lf 647185)) (node (lf 97318390292621) (lf 1103486373450989606) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714439) (lf 909828290939273254) (lf 16040714439) (lf 16040714439)) (lf 3195149)) (node (node (lf 83418980840616371656237060) (lf 6443139126) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12148170915) (lf 7674566185375712411656) (lf 12148170915) (lf 12148170915)) (lf 53332690034767) (lf 3195211)) (node (node (lf 1302559) (lf 1026932873280389196) (lf 1302559) (lf 1302559)) (node (lf 4362584112) (lf 7010456383720266088468) (lf 4362584112) (lf 4362584112)) (lf 1621357445551800420) (lf 102263642062906))) (node (node (node (lf 11074183301) (lf 1080989262411497496) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 1103473178103300116) (lf 1368103) (lf 1368103)) (node (lf 120410416439491) (lf 7674737332057157451802) (lf 120410416439491) (lf 120410416439491)) (lf 1108019663920054450)) (node (node (lf 1187857) (lf 1026915281496997932) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 134701986414640) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 8781541985277836836906) (lf 1728595) (lf 1728595)) (lf 3211543)) (node (node (lf 18143619768341) (lf 126452293746742) (lf 18143619768341) (lf 18143619768341)) (node (lf 1098977826827436180) (lf 8191210127429340741640) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1859683) (lf 3228009)) (node (node (lf 12819095707) (lf 126451891093588) (lf 12819095707) (lf 12819095707)) (node (lf 1153027620231119008) (lf 7453340371076686266388) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 1974509) (lf 8053850123))) (node (node (node (lf 1188959098322862084) (lf 864776894657511452) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12416508041) (lf 1103489670912180246) (lf 12416508041) (lf 12416508041)) (node (lf 114912724082829) (lf 936849888300892192) (lf 114912724082829) (lf 114912724082829)) (lf 2105589)) (node (node (lf 11879456905) (lf 918833288486420532) (lf 11879456905) (lf 11879456905)) (node (lf 35737416622125) (lf 1103503967650562116) (lf 35737416622125) (lf 35737416622125)) (node (lf 2023647) (lf 936856486981271620) (lf 2023647) (lf 2023647)) (lf 3195173)) (node (node (lf 102815008776339) (lf 8855464078357723643962) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911276715) (lf 8191020978444014092300) (lf 105015911276715) (lf 105015911276715)) (lf 57181383442468) (lf 9060384792)) (node (node (lf 87046200935750735069642768) (lf 1035953265466703968) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 46734412128323) (lf 6494001593950499291158) (lf 46734412128323) (lf 46734412128323)) (lf 13503584177088541540398) (lf 774704900767711256)))) (node (node (node (node (lf 1106053) (lf 126450682740760) (lf 1106053) (lf 1106053)) (node (lf 12013854883) (lf 1103464381204840456) (lf 12013854883) (lf 12013854883)) (node (lf 12027736546106338197510) (lf 7305766419586253045782) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 141303419363537)) (node (node (lf 112711552868493) (lf 8486529180390187106332) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550791339) (lf 1103512761327796256) (lf 12550791339) (lf 12550791339)) (node (lf 7449731147) (lf 891813892295540772) (lf 7449731147) (lf 7449731147)) (lf 3260675)) (node (node (lf 14161240211) (lf 102261024309302) (lf 14161240211) (lf 14161240211)) (node (lf 12953460881) (lf 7674512142180183867400) (lf 12953460881) (lf 12953460881)) (node (lf 122610245001371) (lf 8781560015069509140550) (lf 122610245001371) (lf 122610245001371)) (lf 3350935)) (node (node (lf 86322065875085) (lf 1026926276210622528) (lf 86322065875085) (lf 86322065875085)) (node (lf 96114251527134608856825886) (lf 936849886958714892) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 135805726941351) (lf 98964099989515))) (node (node (node (lf 1409392645) (lf 1080976068271767576) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565667) (lf 1103463281961631756) (lf 125905692565667) (lf 125905692565667)) (node (lf 1613961) (lf 8781397861293667696666) (lf 1613961) (lf 1613961)) (lf 679987)) (node (node (lf 81605370723245044590002182) (lf 837764097147093036) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130304007577741) (lf 1103512761730449446) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192781) (lf 1071957877524906022) (lf 62128917192781) (lf 62128917192781)) (lf 3326221)) (node (node (lf 85771907383428) (lf 119854821228598) (lf 85771907383428) (lf 85771907383428)) (node (lf 837768498751226002) (lf 828752500516749320) (lf 837768498751226002) (lf 837768498751226002)) (lf 12913153249393756454942) (lf 3211601)) (node (node (lf 6375612447) (lf 1035940072937799756) (lf 6375612447) (lf 6375612447)) (node (lf 106115691389105) (lf 720657311219318804) (lf 106115691389105) (lf 106115691389105)) (lf 16040960203) (lf 1026932871938015243))) (node (node (node (lf 1105927) (lf 126451891093528) (lf 1105927) (lf 1105927)) (node (lf 10847144912192639614982) (lf 1103486372243030036) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 981897982156300482) (lf 738678306798600224) (lf 981897982156300482) (lf 981897982156300482)) (lf 8523817079)) (node (node (lf 5435957261) (lf 94566456688684) (lf 5435957261) (lf 5435957261)) (node (lf 7449600047) (lf 134703463465030) (lf 7449600047) (lf 7449600047)) (node (lf 1728659) (lf 936849889374634032) (lf 1728659) (lf 1728659)) (lf 3326231)) (node (node (lf 13745371906056) (lf 864793388674187322) (lf 13745371906056) (lf 13745371906056)) (node (lf 531458844581576742) (lf 5682263784414951669772) (lf 531458844581576742) (lf 531458844581576742)) (lf 15504023779) (lf 3285391)) (node (node (lf 14966841503) (lf 8456699988) (lf 14966841503) (lf 14966841503)) (node (lf 4765294659) (lf 8191291198819703324692) (lf 4765294659) (lf 4765294659)) (lf 16175177957) (lf 1080989262411497483))) (node (node (node (lf 1187977) (lf 837755300651417628) (lf 1187977) (lf 1187977)) (node (lf 12416589961) (lf 134700241584150) (lf 12416589961) (lf 12416589961)) (node (lf 121510062301325) (lf 7305766425083811184672) (lf 121510062301325) (lf 121510062301325)) (lf 2007261)) (node (node (lf 14027202705) (lf 98964502904884) (lf 14027202705) (lf 14027202705)) (node (lf 11215908654132681342992) (lf 1103503967784779846) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 2023575) (lf 1071965575314260038) (lf 2023575) (lf 2023575)) (lf 3227943)) (node (node (lf 837756402579759250) (lf 1035930176930496570) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 104466155454634) (lf 6272568601973985820684) (lf 104466155454634) (lf 104466155454634)) (lf 1099008066820260004) (lf 9060679704)) (node (node (lf 106113677893777) (lf 1080990361923141728) (lf 106113677893777) (lf 106113677893777)) (node (lf 11953940561512599404548) (lf 6494019608349008805910) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 16175194319) (lf 1080949679992307736))))) (node (node (node (node (node (lf 155653) (lf 94563637493784) (lf 155653) (lf 155653)) (node (lf 105563922071696) (lf 1035953266674679908) (lf 105563922071696) (lf 105563922071696)) (node (lf 125907840311491) (lf 7305703369191469744150) (lf 125907840311491) (lf 125907840311491)) (lf 1080995317645164718)) (node (node (lf 1155085) (lf 864776898818342940) (lf 1155085) (lf 1155085)) (node (lf 101166882275464) (lf 134700510019610) (lf 101166882275464) (lf 101166882275464)) (node (lf 8707800064226900869260) (lf 7453376406470775062560) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 69826908110910)) (node (node (lf 3422724115) (lf 8486529193584326639668) (lf 3422724115) (lf 3422724115)) (node (lf 106114751783085) (lf 134704133898320) (lf 106114751783085) (lf 106114751783085)) (node (lf 16577519767) (lf 1071971072872398928) (lf 16577519767) (lf 16577519767)) (lf 3195179)) (node (node (lf 1286173) (lf 105559559405632) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 7010456379322219577356) (lf 1564735) (lf 1564735)) (lf 61029942616135) (lf 85769960259595))) (node (node (node (lf 1335431) (lf 102261024309272) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 1103475376321282056) (lf 1351717) (lf 1351717)) (node (lf 1892551) (lf 8191246163922941165590) (lf 1892551) (lf 1892551)) (lf 1153054011731837136)) (node (node (lf 774704907479523460) (lf 1080949680529866780) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26941055131661) (lf 1103489671851704356) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448519) (lf 828755801064947750) (lf 14027448519) (lf 14027448519)) (lf 3178761)) (node (node (lf 46732801122323) (lf 105559559241782) (lf 46732801122323) (lf 46732801122323)) (node (lf 1466419) (lf 7674521149379438624776) (lf 1466419) (lf 1466419)) (lf 990912328639266970) (lf 3162439)) (node (node (lf 121506840682637) (lf 1080969471739166784) (lf 121506840682637) (lf 121506840682637)) (node (lf 105565935583406) (lf 7674737324360576057356) (lf 105565935583406) (lf 105565935583406)) (lf 1071983720075411622) (lf 126452897726518))) (node (node (node (lf 4630814725) (lf 119854821228568) (lf 4630814725) (lf 4630814725)) (node (lf 12148056197) (lf 134702523580428) (lf 12148056197) (lf 12148056197)) (node (lf 12175202411205714526218) (lf 891813891624452122) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 2007219)) (node (node (lf 1302663) (lf 94564443127852) (lf 1302663) (lf 1302663)) (node (lf 1062946280693858444) (lf 134702523875376) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132505178595533) (lf 855785095679164458) (lf 132505178595533) (lf 132505178595533)) (lf 3293455)) (node (node (lf 1237015) (lf 8456503350) (lf 1237015) (lf 1237015)) (node (lf 3557064724) (lf 882806691161735176) (lf 3557064724) (lf 3557064724)) (lf 14967070879) (lf 3162463)) (node (node (lf 6375596055) (lf 8053850196) (lf 6375596055) (lf 6375596055)) (node (lf 141300197744801) (lf 7674611227969055965204) (lf 141300197744801) (lf 141300197744801)) (lf 16040681643) (lf 9060679764))) (node (node (node (lf 1122439) (lf 6641602571436743295004) (lf 1122439) (lf 1122439)) (node (lf 15503581351) (lf 134700107366420) (lf 15503581351) (lf 15503581351)) (node (lf 44535388872717) (lf 828759099197227040) (lf 44535388872717) (lf 44535388872717)) (lf 7986798647)) (node (node (lf 5436088337) (lf 837768494790950964) (lf 5436088337) (lf 5436088337)) (node (lf 11745452199) (lf 134706147819630) (lf 11745452199) (lf 11745452199)) (node (lf 5704925204) (lf 7674737344151785357360) (lf 5704925204) (lf 5704925204)) (lf 3293467)) (node (node (lf 85232590831888008332066826) (lf 864793391492759610) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12886417588) (lf 6493920523659648335884) (lf 12886417588) (lf 12886417588)) (lf 15504007363) (lf 3187075)) (node (node (lf 35736342732825) (lf 1026940570264436826) (lf 35736342732825) (lf 35736342732825)) (node (lf 13624713411) (lf 7674566193072293806102) (lf 13624713411) (lf 13624713411)) (lf 15906480301) (lf 126451891093515)))) (node (node (node (node (lf 155659) (lf 98964099989528) (lf 155659) (lf 155659)) (node (lf 2886000675) (lf 125352782266468) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311429) (lf 855785094336987158) (lf 125907840311429) (lf 125907840311429)) (lf 62129856716849)) (node (node (lf 81000834017446539126980612) (lf 85770363371548) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10994466657705893576714) (lf 134702523744288) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1695823) (lf 909815092638990368) (lf 1695823) (lf 1695823)) (lf 17248944320)) (node (node (lf 10403094675) (lf 8855473082258443518004) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607919) (lf 5460866824533992112136) (lf 132504104607919) (lf 132504104607919)) (node (lf 51683154083914) (lf 7453376422963449479230) (lf 51683154083914) (lf 51683154083914)) (lf 3244337)) (node (node (lf 18143888187405) (lf 105561170018368) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356211759) (lf 738667311682322444) (lf 35738356211759) (lf 35738356211759)) (lf 61029808136231) (lf 94566053412875))) (node (node (node (lf 1597603) (lf 102262634922008) (lf 1597603) (lf 1597603)) (node (lf 10773132750418740527108) (lf 1103489669972656136) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1630405) (lf 936831192845123606) (lf 1630405) (lf 1630405)) (lf 1153054011731607728)) (node (node (lf 918828892453707908) (lf 837764092583657516) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 24741830492172) (lf 1103512761596231716) (lf 24741830492172) (lf 24741830492172)) (node (lf 14966972619) (lf 855785095410728998) (lf 14966972619) (lf 14966972619)) (lf 3293449)) (node (node (lf 46732801187861) (lf 105561572507702) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959873587) (lf 828750301493461000) (lf 3959873587) (lf 3959873587)) (lf 14832738461) (lf 3293511)) (node (node (lf 990879889489084556) (lf 112158239883340) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 105015844126878) (lf 7674521155976508391444) (lf 105015844126878) (lf 105015844126878)) (lf 66527500755045) (lf 8053506059))) (node (node (node (lf 10000375941) (lf 8053850136) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565637) (lf 1103464382010146836) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410282221763) (lf 8191210137324945391642) (lf 120410282221763) (lf 120410282221763)) (lf 1859795)) (node (node (lf 1695903) (lf 94566053838892) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 1103492971191943216) (lf 4228259887) (lf 4228259887)) (node (lf 132505178579089) (lf 855777394668585002) (lf 132505178579089) (lf 132505178579089)) (lf 3227925)) (node (node (lf 10256524826167014998022) (lf 125352782102582) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 101716973625493) (lf 101164197412872) (lf 101716973625493) (lf 101716973625493)) (lf 6510329888) (lf 3342687)) (node (node (lf 12819112095) (lf 125352379449428) (lf 12819112095) (lf 12819112095)) (node (lf 141300197630113) (lf 891813891221798932) (lf 141300197630113) (lf 141300197630113)) (lf 130857723052202) (lf 125351037239307))) (node (node (node (lf 1122313) (lf 810733702887145500) (lf 1122313) (lf 1122313)) (node (lf 11208532105) (lf 1103478675795738646) (lf 11208532105) (lf 11208532105)) (node (lf 114912724082885) (lf 855785095008075808) (lf 114912724082885) (lf 114912724082885)) (lf 8121139304)) (node (node (lf 11879456909) (lf 8412634130898297126964) (lf 11879456909) (lf 11879456909)) (node (lf 16040452263) (lf 134702925938750) (lf 16040452263) (lf 16040452263)) (node (lf 1728711) (lf 936853188446388286) (lf 1728711) (lf 1728711)) (lf 3244321)) (node (node (lf 102814874558611) (lf 981886981401952314) (lf 102814874558611) (lf 102814874558611)) (node (lf 34088820293658) (lf 7305577262904345001996) (lf 34088820293658) (lf 34088820293658)) (lf 1876069) (lf 94567060045848)) (node (node (lf 53330676293657) (lf 1080983765390327898) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235375299) (lf 828752501456273430) (lf 15235375299) (lf 15235375299)) (lf 69826572574767) (lf 131950456062064)))) (node (node (node (node (lf 548883) (lf 112155286749208) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 131949852033136) (lf 12013838499) (lf 12013838499)) (node (lf 12027736546106338197510) (lf 999900282413105174) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 62129789599792)) (node (node (lf 112709673787525) (lf 1035913683048071196) (lf 112709673787525) (lf 112709673787525)) (node (lf 11611234467) (lf 1103496268653133856) (lf 11611234467) (lf 11611234467)) (node (lf 7449747535) (lf 765702103586127908) (lf 7449747535) (lf 7449747535)) (lf 3219847)) (node (node (lf 12013723795) (lf 1080962875072053300) (lf 12013723795) (lf 12013723795)) (node (lf 106114751766673) (lf 6493920521460625080328) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610379350171) (lf 7453376426261984362564) (lf 122610379350171) (lf 122610379350171)) (lf 3162431)) (node (node (lf 17594132365324) (lf 105561170116672) (lf 17594132365324) (lf 17594132365324)) (node (lf 69823216672815) (lf 792710507210866700) (lf 69823216672815) (lf 69823216672815)) (lf 131407143526567) (lf 98962489376779))) (node (node (node (lf 1409359877) (lf 1080969471201902616) (lf 1409359877) (lf 1409359877)) (node (lf 12148056227) (lf 1103503963624030216) (lf 12148056227) (lf 12148056227)) (node (lf 1630345) (lf 828752501724708890) (lf 1630345) (lf 1630345)) (lf 974899)) (node (node (lf 385055) (lf 94566456148012) (lf 385055) (lf 385055)) (node (lf 95119232770189) (lf 1103490771497566246) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 936849888703545382) (lf 16040845519) (lf 16040845519)) (lf 3244301)) (node (node (lf 99516339626131) (lf 126450682986550) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170899) (lf 720650714149552136) (lf 12148170899) (lf 12148170899)) (lf 69825498701915) (lf 3260747)) (node (node (lf 2214846491) (lf 1026932873683042380) (lf 2214846491) (lf 2214846491)) (node (lf 4362584096) (lf 828750302298767380) (lf 4362584096) (lf 4362584096)) (lf 1621361844068098150) (lf 102262634921995))) (node (node (node (lf 13221666949) (lf 125352379449368) (lf 13221666949) (lf 13221666949)) (node (lf 56628540203047) (lf 1103475377126588436) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893198019) (lf 8781541976481743814682) (lf 13893198019) (lf 13893198019)) (lf 2007269)) (node (node (lf 1140957193) (lf 1035922480349102124) (lf 1140957193) (lf 1140957193)) (node (lf 7449468971) (lf 1103512762401538096) (lf 7449468971) (lf 7449468971)) (node (lf 6107603027) (lf 855785096081817648) (lf 6107603027) (lf 6107603027)) (lf 3227927)) (node (node (lf 13745439023113) (lf 131949449314358) (lf 13745439023113) (lf 13745439023113)) (node (lf 1098979476296204436) (lf 855758702970912776) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 6913040483) (lf 3309929)) (node (node (lf 14966579355) (lf 126452293746772) (lf 14966579355) (lf 14966579355)) (node (lf 1153027620231053472) (lf 8191210134026410508308) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 1941733) (lf 9060728928))) (node (node (node (lf 1188963496369373188) (lf 85769960472604) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12416589989) (lf 1103490770423824406) (lf 12416589989) (lf 12416589989)) (node (lf 112713566560397) (lf 999900283084193824) (lf 112713566560397) (lf 112713566560397)) (lf 2105581)) (node (node (lf 14026940553) (lf 98962489638964) (lf 14026940553) (lf 14026940553)) (node (lf 62126769446959) (lf 134703328591940) (lf 62126769446959) (lf 62126769446959)) (node (lf 1826967) (lf 909835988728627270) (lf 1826967) (lf 1826967)) (lf 3227941)) (node (node (lf 120407194820755) (lf 1026922977675739194) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911276699) (lf 666609717644263436) (lf 105015911276699) (lf 105015911276699)) (lf 55531914428452) (lf 125353386082328)) (node (node (lf 87046201075363972919820304) (lf 1080989262411497568) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55531042086981) (lf 828753600967917590) (lf 55531042086981) (lf 55531042086981)) (lf 13503521126143398363182) (lf 85765531074584)))) (node (node (node (node (lf 1204357) (lf 131948911968280) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 1103466580228128776) (lf 15235080355) (lf 15235080355)) (node (lf 13893165251) (lf 7453340372176197894166) (lf 13893165251) (lf 13893165251)) (lf 141303419363505)) (node (node (lf 95118293049477) (lf 8855464061865049227292) (lf 95118293049477) (lf 95118293049477)) (node (lf 12550758563) (lf 1103473179177041956) (lf 12550758563) (lf 12550758563)) (node (lf 6375989319) (lf 7305766427282834440228) (lf 6375989319) (lf 6375989319)) (lf 3285391)) (node (node (lf 7748434236364146507923) (lf 1026922976333217846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174817457) (lf 666607518621007880) (lf 16174817457) (lf 16174817457)) (node (lf 120410684874907) (lf 8191291226307494019142) (lf 120410684874907) (lf 120410684874907)) (lf 3178821)) (node (node (lf 121506572230805) (lf 1026926276613275712) (lf 121506572230805) (lf 121506572230805)) (node (lf 96114251522628260181950494) (lf 7305766414088694906892) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 131407143297191) (lf 112159246352438))) (node (node (node (lf 2483134469) (lf 112158239719448) (lf 2483134469) (lf 2483134469)) (node (lf 125906229436579) (lf 1103466580496564236) (lf 125906229436579) (lf 125906229436579)) (node (lf 1712265) (lf 6494019610548032061466) (lf 1712265) (lf 1712265)) (lf 64877763379250)) (node (node (lf 1187975) (lf 864785692092792876) (lf 1187975) (lf 1187975)) (node (lf 130303739076749) (lf 1103478677137915946) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396644407632502292496) (lf 7674701309857208188966) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3162383)) (node (node (lf 98966516703378) (lf 119855223881782) (lf 98966516703378) (lf 98966516703378)) (node (lf 1482805) (lf 828753600028393480) (lf 1482805) (lf 1482805)) (lf 105785658228184424664121374) (lf 3244369)) (node (node (lf 2080595991) (lf 1080976068808933452) (lf 2080595991) (lf 2080595991)) (node (lf 106115691389089) (lf 6493992585651732906004) (lf 106115691389089) (lf 106115691389089)) (lf 16040960171) (lf 112159246712908))) (node (node (node (lf 73735) (lf 126452293746712) (lf 73735) (lf 73735)) (node (lf 10847144912193109417990) (lf 1103489670777962516) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1679437) (lf 828753601639006240) (lf 1679437) (lf 1679437)) (lf 8121147495)) (node (node (lf 2214731785) (lf 1080962874132054068) (lf 2214731785) (lf 2214731785)) (node (lf 11879702699) (lf 134703731900490) (lf 11879702699) (lf 11879702699)) (node (lf 14698569923) (lf 999900284157935664) (lf 14698569923) (lf 14698569923)) (lf 3162395)) (node (node (lf 17593863929864) (lf 864793389479493690) (lf 17593863929864) (lf 17593863929864)) (node (lf 531458844581576726) (lf 5903624713299868942348) (lf 531458844581576726) (lf 531458844581576726)) (lf 1876195) (lf 3309935)) (node (node (lf 8191210140627843104918) (lf 1035947767908532314) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5033730115) (lf 6493947550754970746902) (lf 5033730115) (lf 5033730115)) (lf 16175177933) (lf 125352379449355))) (node (node (node (lf 106507) (lf 837755301054070812) (lf 106507) (lf 106507)) (node (lf 828759099600830600) (lf 1103512760656707606) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 130306155323533) (lf 7674701306558673305632) (lf 130306155323533) (lf 130306155323533)) (lf 1941725)) (node (node (lf 7674638256168252833928) (lf 981883682867068980) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11216124826914795126800) (lf 134703462809670) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14967005383) (lf 936859785516154954) (lf 14967005383) (lf 14967005383)) (lf 3260711)) (node (node (lf 981871590655615122) (lf 1035930177333149754) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 104466155454618) (lf 6493929530858903093260) (lf 104466155454618) (lf 104466155454618)) (lf 1099004218327990436) (lf 8053260299)) (node (node (lf 864779649745649808) (lf 126451891093600) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 11953940565910645915652) (lf 7305676347593705472022) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16175194287) (lf 85769960259608))))) (node (node (node (node (node (lf 286725) (lf 94566053412888) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 1035953267077333092) (lf 1335331) (lf 1335331)) (node (lf 15369609413) (lf 7453277321781414592534) (lf 15369609413) (lf 15369609413)) (lf 1974385)) (node (node (lf 42334217805837) (lf 918820093944234012) (lf 42334217805837) (lf 42334217805837)) (node (lf 101166882259080) (lf 1103472079396962336) (lf 101166882259080) (lf 101166882259080)) (node (lf 8707854109071898132620) (lf 7674737335355692335136) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 69826907979838)) (node (node (lf 5570207763) (lf 8855464075059188760628) (lf 5570207763) (lf 5570207763)) (node (lf 132503030849709) (lf 1103512764549021776) (lf 132503030849709) (lf 132503030849709)) (node (lf 1108007568218308758) (lf 122058139566174) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3309867)) (node (node (lf 18143888236565) (lf 1026926274868314176) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356244535) (lf 828750301761896460) (lf 35738356244535) (lf 35738356244535)) (lf 61029942616103) (lf 918828887084204043))) (node (node (node (lf 1597575) (lf 1026922976333217816) (lf 1597575) (lf 1597575)) (node (lf 29140078338083) (lf 1103478674856214536) (lf 29140078338083) (lf 29140078338083)) (node (lf 15503777987) (lf 8781541974282720559126) (lf 15503777987) (lf 15503777987)) (lf 1153054011731837104)) (node (node (lf 918820095555379332) (lf 85770363666460) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 24741897609229) (lf 1103490771363348516) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966989007) (lf 7010528451209908797478) (lf 14966989007) (lf 14966989007)) (lf 3211529)) (node (node (lf 29139004497941) (lf 1026926274868150326) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691421747) (lf 675614717875765256) (lf 3691421747) (lf 3691421747)) (lf 999919527894007962) (lf 3211591)) (node (node (lf 121506572181645) (lf 105561572966464) (lf 121506572181645) (lf 121506572181645)) (node (lf 105565935583390) (lf 8781541968785162420236) (lf 105565935583390) (lf 105565935583390)) (lf 1108012517094375590) (lf 131950455947318))) (node (node (node (lf 9463472261) (lf 125351037239320) (lf 9463472261) (lf 9463472261)) (node (lf 15369412773) (lf 1103490769752735756) (lf 15369412773) (lf 15369412773)) (node (lf 12175256455500754599946) (lf 936849887898239002) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2023651)) (node (node (lf 1433735) (lf 1080958476085788716) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 1103486374122078256) (lf 1433647) (lf 1433647)) (node (lf 16174948559) (lf 891813892698193962) (lf 16174948559) (lf 16174948559)) (lf 3326223)) (node (node (lf 30238247673875) (lf 1035953265466703926) (lf 30238247673875) (lf 30238247673875)) (node (lf 101716973740197) (lf 891813890416492552) (lf 101716973740197) (lf 101716973740197)) (lf 122610177917086) (lf 3244383)) (node (node (lf 6375858207) (lf 8456503380) (lf 6375858207) (lf 6375858207)) (node (lf 106115288670369) (lf 7010555462912068419604) (lf 106115288670369) (lf 106115288670369)) (lf 15235375275) (lf 8053751819))) (node (node (node (lf 1237127) (lf 774704903452196892) (lf 1237127) (lf 1237127)) (node (lf 1035923583015338118) (lf 1103512760522489876) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 43985633099844) (lf 7010555469509138186272) (lf 43985633099844) (lf 43985633099844)) (lf 13798732086666477748278)) (node (node (lf 5436219409) (lf 864790090139303988) (lf 5436219409) (lf 5436219409)) (node (lf 12819226795) (lf 1103489673596534846) (lf 12819226795) (lf 12819226795)) (node (lf 46734747664404) (lf 8781541988576371720240) (lf 46734747664404) (lf 46734747664404)) (lf 3326235)) (node (node (lf 85232590957989897410068490) (lf 918836586618650682) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1531963) (lf 828743704692031500) (lf 1531963) (lf 1531963)) (lf 15504007331) (lf 3219847)) (node (node (lf 53328528777241) (lf 8855473103149164445786) (lf 53328528777241) (lf 53328528777241)) (node (lf 15235326147) (lf 720658410730946582) (lf 15235326147) (lf 15235326147)) (lf 1957999) (lf 126452293746699)))) (node (node (node (node (lf 286731) (lf 98964502642712) (lf 286731) (lf 286731)) (node (lf 3615787041520735256611) (lf 1080990362460094566) (lf 3615787041520735256611) (lf 3615787041520735256611)) (node (lf 1026932878448541828) (lf 882806692101259286) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 62129454063665)) (node (node (lf 81000834017453136398098442) (lf 8486484144393913319452) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 10994520702000933650442) (lf 1103486373048336416) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436465227) (lf 8781587015776552484896) (lf 5436465227) (lf 5436465227)) (lf 3162371)) (node (node (lf 12013707411) (lf 1035926878395613236) (lf 12013707411) (lf 12013707411)) (node (lf 12953460909) (lf 6051162634893771505672) (lf 12953460909) (lf 12953460909)) (node (lf 51683154083866) (lf 7674737351848366751806) (lf 51683154083866) (lf 51683154083866)) (lf 3260721)) (node (node (lf 17594132414484) (lf 105561572671552) (lf 17594132414484) (lf 17594132414484)) (node (lf 69823350956087) (lf 828753600296828940) (lf 69823350956087) (lf 69823350956087)) (lf 4058752127208773959718) (lf 98965106638900))) (node (node (node (lf 873787397950718084) (lf 102263037575192) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10773348923200854310916) (lf 1103490769484300296) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13356277897) (lf 8781587010278994346006) (lf 13356277897) (lf 13356277897)) (lf 1153054011597390000)) (node (node (lf 253969) (lf 864785690750533676) (lf 253969) (lf 253969)) (node (lf 26391299260428) (lf 1103478676869480486) (lf 26391299260428) (lf 26391299260428)) (node (lf 16040714443) (lf 882806693175001126) (lf 16040714443) (lf 16040714443)) (lf 3326217)) (node (node (lf 83417800140907063963435012) (lf 1035940071326974006) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959840803) (lf 7010483398720960593928) (lf 3959840803) (lf 3959840803)) (lf 121510666272924) (lf 3342663)) (node (node (lf 990878240020267148) (lf 8486529206778466173004) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1581121) (lf 675621314945531924) (lf 1581121) (lf 1581121)) (lf 66528037642343) (lf 9060728886))) (node (node (node (lf 11074117765) (lf 8456503320) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436549) (lf 1103469879568367636) (lf 125906229436549) (lf 125906229436549)) (node (lf 13758980291) (lf 882790196339834906) (lf 13758980291) (lf 13758980291)) (lf 1859763)) (node (node (lf 1695919) (lf 8486529189186280128556) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 1103496269726875696) (lf 7449485359) (lf 7449485359)) (node (lf 16174948497) (lf 7453376411968333201450) (lf 16174948497) (lf 16174948497)) (lf 3277077)) (node (node (lf 10256632915856606773254) (lf 1080990361923141686) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1098979476296319140) (lf 1071957875511640072) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 53332622835744) (lf 3162467)) (node (node (lf 14966595743) (lf 125352782102612) (lf 14966595743) (lf 14966595743)) (node (lf 869299194036617376) (lf 936849887495585812) (lf 869299194036617376) (lf 869299194036617376)) (lf 129757540335786) (lf 126452897726560))) (node (node (node (lf 9739988966106397196292) (lf 810733703289798684) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416589991) (lf 134702523662358) (lf 12416589991) (lf 12416589991)) (node (lf 121510062301387) (lf 882806692772347936) (lf 121510062301387) (lf 121510062301387)) (lf 991350)) (node (node (lf 14026940557) (lf 8486421107193269551156) (lf 14026940557) (lf 14026940557)) (node (lf 16040583343) (lf 1103490773510832196) (lf 16040583343) (lf 16040583343)) (node (lf 1728663) (lf 999903583229689918) (lf 1728663) (lf 1728663)) (lf 3277089)) (node (node (lf 120407060603027) (lf 102262635233338) (lf 120407060603027) (lf 120407060603027)) (node (lf 34088820228122) (lf 7453151215494289850380) (lf 34088820228122) (lf 34088820228122)) (lf 57731139018789) (lf 98965106622488)) (node (node (lf 53330676293649) (lf 1080983765792981082) (lf 53330676293649) (lf 53330676293649)) (node (lf 8338874188302428700867) (lf 7305649325995941199894) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 69826438291535) (lf 9060728952)))) (node (node (node (node (lf 548899) (lf 6442893336) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 1103458883646619656) (lf 15235063971) (lf 15235063971)) (node (lf 1468229558381068294) (lf 101165136936982) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 62129386946608)) (node (node (lf 95118293082253) (lf 85769960816668) (lf 95118293082253) (lf 95118293082253)) (node (lf 12550774955) (lf 1103503965234642976) (lf 12550774955) (lf 12550774955)) (node (lf 5302214727) (lf 792723701350400036) (lf 5302214727) (lf 5302214727)) (lf 3227907)) (node (node (lf 14161207443) (lf 98964503199796) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607917) (lf 828743704423596040) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510733373595) (lf 7674755370644922777670) (lf 121510733373595) (lf 121510733373595)) (lf 3211583)) (node (node (lf 88521223397525) (lf 105561572769856) (lf 88521223397525) (lf 88521223397525)) (node (lf 69823216672799) (lf 855785093665898508) (lf 69823216672799) (lf 69823216672799)) (lf 127008828350631) (lf 1080962874132037643))) (node (node (node (lf 2483101701) (lf 105561169854488) (lf 2483101701) (lf 2483101701)) (node (lf 15369281699) (lf 134699302060040) (lf 15369281699) (lf 15369281699)) (node (lf 1712325) (lf 828753601236353050) (lf 1712325) (lf 1712325)) (lf 811091)) (node (node (lf 647199) (lf 7084387488397454164012) (lf 647199) (lf 647199)) (node (lf 130303739125901) (lf 1103496269055787046) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092566125297862) (lf 999900283486847014) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3260685)) (node (node (lf 99516339626117) (lf 8053751862) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550824099) (lf 6272631650169745866760) (lf 12550824099) (lf 12550824099)) (lf 69825498701903) (lf 3342667)) (node (node (lf 2214846487) (lf 8855473095452583051340) (lf 2214846487) (lf 2214846487)) (node (lf 35738289045536) (lf 7010483405318030360596) (lf 35738289045536) (lf 35738289045536)) (lf 1621361844068098148) (lf 105562176946240))) (node (node (node (lf 13221798021) (lf 125352782102552) (lf 13221798021) (lf 13221798021)) (node (lf 10846928735012479320070) (lf 1103478675661520916) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14698537163) (lf 828752502127362080) (lf 14698537163) (lf 14698537163)) (lf 2007221)) (node (node (lf 2214731789) (lf 1080958476622889004) (lf 2214731789) (lf 2214731789)) (node (lf 4228243495) (lf 134702926594110) (lf 4228243495) (lf 4228243495)) (node (lf 1794259) (lf 891813893100847152) (lf 1794259) (lf 1794259)) (lf 3277079)) (node (node (lf 18143619768329) (lf 131949851967542) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638307581975) (lf 882780300735184904) (lf 34638307581975) (lf 34638307581975)) (lf 6778806307) (lf 3342697)) (node (node (lf 12819095703) (lf 131949449314388) (lf 12819095703) (lf 12819095703)) (node (lf 1153027619828400288) (lf 7453376399873705295892) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 1941709) (lf 1035953267681312868))) (node (node (node (lf 1188963496839159814) (lf 85770363125788) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11879620745) (lf 1103492969447112726) (lf 11879620745) (lf 11879620745)) (node (lf 121509793849485) (lf 101165808025632) (lf 121509793849485) (lf 121509793849485)) (lf 2105565)) (node (node (lf 11879587985) (lf 1080962874132299828) (lf 11879587985) (lf 11879587985)) (node (lf 62126769446957) (lf 1103492972668338246) (lf 62126769446957) (lf 62126769446957)) (node (lf 2023623) (lf 936857586492899398) (lf 2023623) (lf 2023623)) (lf 3162407)) (node (node (lf 120409073901723) (lf 1026922978078392378) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911211163) (lf 8781316788803793485836) (lf 105015911211163) (lf 105015911211163)) (lf 57181383196708) (lf 131950455947288)) (node (node (lf 87046201075363972919787536) (lf 125352379449440) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 46734412128261) (lf 7674593214670058078230) (lf 46734412128261) (lf 46734412128261)) (lf 110621361578709332299202606) (lf 1026906483658555416)))) (node (node (node (node (lf 1335429) (lf 8053506072) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 1103469878763061256) (lf 12013887651) (lf 12013887651)) (node (lf 1630403) (lf 855766399552307222) (lf 1630403) (lf 1630403)) (lf 132507191877809)) (node (node (lf 112710479093893) (lf 1026906485001322524) (lf 112710479093893) (lf 112710479093893)) (node (lf 837765199746654370) (lf 1103475378200330276) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 7449731143) (lf 7453376408669798318116) (lf 7449731143) (lf 7449731143)) (lf 3318163)) (node (node (lf 1220629) (lf 1035930175722176566) (lf 1220629) (lf 1220629)) (node (lf 16174686353) (lf 5903633718300100444168) (lf 16174686353) (lf 16174686353)) (node (lf 999920078253867210) (lf 8781587036667273412678) (lf 999920078253867210) (lf 999920078253867210)) (lf 3195205)) (node (node (lf 121506572230797) (lf 8855473088855513284672) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691405487) (lf 855760901994168332) (lf 106115691405487) (lf 106115691405487)) (lf 135805189808295) (lf 9060384822))) (node (node (node (lf 4630618117) (lf 131948912214040) (lf 4630618117) (lf 4630618117)) (node (lf 12148121765) (lf 1103472078054785036) (lf 12148121765) (lf 12148121765)) (node (lf 114362498449544) (lf 7305703371390492999706) (lf 114362498449544) (lf 114362498449544)) (lf 2023669)) (node (node (lf 1302673) (lf 864785694508711980) (lf 1302673) (lf 1302673)) (node (lf 1062946280693907620) (lf 134702523826218) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12396716465226540220432) (lf 7674737338654227218470) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3211535)) (node (node (lf 98966046916740) (lf 125351037239350) (lf 98966046916740) (lf 98966046916740)) (node (lf 3557179428) (lf 6494019600652427411464) (lf 3557179428) (lf 3557179428)) (lf 12913288357932668928030) (lf 3260753)) (node (node (lf 4228112411) (lf 112158642733132) (lf 4228112411) (lf 4228112411)) (node (lf 141300197744825) (lf 828753600833699860) (lf 141300197744825) (lf 141300197744825)) (lf 15906463915) (lf 112158239719435))) (node (node (node (lf 188423) (lf 131949449314328) (lf 188423) (lf 188423)) (node (lf 88859811120685952352403462) (lf 1103490770289606676) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921925) (lf 7305658338692754096160) (lf 44535388921925) (lf 44535388921925)) (lf 8121147447)) (node (node (lf 3288473609) (lf 98964100005940) (lf 3288473609) (lf 3288473609)) (node (lf 11879702695) (lf 134704134553680) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 1071957878195994672) (lf 14698569875) (lf 14698569875)) (lf 3195163)) (node (node (lf 1269787) (lf 8412580091001303466042) (lf 1269787) (lf 1269787)) (node (lf 531454995955236886) (lf 6051198665889813790732) (lf 531454995955236886) (lf 531454995955236886)) (lf 15369789635) (lf 3342703)) (node (node (lf 1318945) (lf 119854821277786) (lf 1318945) (lf 1318945)) (node (lf 5033746499) (lf 6125039690877872898070) (lf 5033746499) (lf 5033746499)) (lf 16175177901) (lf 125353386295396))) (node (node (node (lf 221195) (lf 8412580074508629049372) (lf 221195) (lf 221195)) (node (lf 101166882275492) (lf 1103475377529241626) (lf 101166882275492) (lf 101166882275492)) (node (lf 130305886822541) (lf 8191210140623480274976) (lf 130305886822541) (lf 130305886822541)) (lf 140753864851676)) (node (node (lf 1204243) (lf 981883683269722164) (lf 1204243) (lf 1204243)) (node (lf 11216124835161333678096) (lf 1103512763877933126) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16577716423) (lf 111063023288394) (lf 16577716423) (lf 16577716423)) (lf 3309863)) (node (node (lf 981886983952629915) (lf 1080966173204283450) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 104466155389082) (lf 7305586270103599759372) (lf 104466155389082) (lf 104466155389082)) (lf 9003074083391570215076) (lf 9060728856)) (node (node (lf 88521290514576) (lf 131949449314400) (lf 88521290514576) (lf 88521290514576)) (node (lf 11953940565911115702276) (lf 7674611229068567592982) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 132507192058031) (lf 85770362912792))))))
set_option maxRecDepth 524288 in
private def p30812 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x373438246d18eca1b4471d4e9b839e07fa38ccdc90e313a6626b85269d2f151c6ccc4d70a491bee2ec82c087330b5c03081bf0732366437d87630e311cde38d87368dbb1d9436e4e9580fa0364154803d01113a4e080815302953a46015840e9d1f072c0684e8d805a103a745c491118137f66fe828e9d13183c26046c38ade280a12cc06104b102ee36180ba9d0f1ce425e4e8581f63a0e25280d09d0303ec43cc4a701a121c6438838f10f139fe25980d09cfb0c240684e7b8616034273cc0f301a11b3e3ad86ce9cef183425f4e75876207c2739c0810d3139c639286a49cdf1b7c3934e6d81de02aa735c0ef01491afe05d87330d7d39a61ef84469ccf12d42834dc79b8e02ea732c2d11b31398e07d8e5e9cc31c9c399c7670e65397e16e80d09cbb01fc16b86bd80ba02ec35e87650d4a01cc0038d9a9cb70c640684e5981ee07fa72bc051014d1ca617083ac8d8302ec35e86c10eca1d8c352872900e200242094e5381761af436087650ec61a943948e530825395603482df01a139460df807f1ca1394e0048072815b013c05646ff86ae1bfa728c1091c9f0d5c34c4e4d89960342725c0330119392606f84971bb9391e247805d1ba9105602e84149c8b02ec35e87650e7212fa721c0ed0c5d390626680d08d8f1b1c05d4e3580ba38d22a0c6810a8138fe340839c9c7b01440524e3b80ba055c0a64d3f8a9234fa71cc6a90e79377602e8ddc91831a7c20c48b78d7a02ea457c8b711820e4c4574e37863a0f5271ac0bb0d7a1d9435280729b37366c12c4e2f80ba38ba1ccc369073138ce354870c9c63037403bc05d00ed38be01b806e9c5b055c06e82cb0dfd38ae02e8d909c53017401c80709ba30ec417f4da78a92130237fc05d1ba21d2c37f82570026001c6d34dd180ba1ab436c8dd09b8f371c12e4e27884a169a6d7c0bb1b5e07da712cdc90dc11a5600c80bb0d2a1a4a383c74b0e0d1c863b187209c47042c6ff472f8e361cba6f1cde30175388635f80ba8d3b0da405d869d02c534fe05d84c11a7e1af270fc03500ba03740c380710d9604ba70ecdf503e1386e02e80d5011201c470cc6a90d690a2e1b4828a9c2f02041454e1587160eca709c7430e361aea35cc7070e961ae26f3c0ed0572379a708c4250a0d383e26a84e48d8b1b1405d4d5b86520d02381c7031ab60bea706c32906e1382e1c783b29c13074c1d64e07865a0e4c1b64dc181d63702365c6cb0ece1a9a702c32906d9380e25480d09c0312d42a34dd39ba60f5a37bc0e90ded363e05f8d8e9bff019c0eb81509bfb02ec34a87049bf71d943814df9875e0bfa6fbc7630df537d637686a98ec61aa26f4c0611bd137ce0ab81f08d33017c34c4df186520cfa6f7c0f9040537b606683ac8dab0eb40ed85068d3302ec36086990daa053a6f5c7051b9a0bf26f4c03500dd1ace3b386b29b27364c17e4de7809e02926f2c7670e09371e6e386fa9baf01846eb4de38d7a1d943584de181de11e46e1c05101511bde02380a48d47011c02481ae8d3f1cbc05d86a30d8d1a4637b86ff0d221a7c352872d1b85377e36080ba9bbb02ec35e86c10d221a6435287291b87370c0394ddb8ec61ca26ecc6ff0e961cb26ebc20d04b137561ef841a9ba707341d64dd180de00140a54dcf81120bec3598dcd8ece1c2a6e5c4a301a137166e280ba9b931d8c36a4dc78ec61b026e2c6c31aa2052a388c69f0e21370e00484149b8306846c74dbf8eca1b426d6c05f1b5936f602f803701ba055c6c8c06f0176364435246e38eb61b8a6ddc3af074936e617583ac9b47368c37b4db7837a052a6dac7650ded1b7e3b386de8e4b1d943924db382ca1cd605d869d8dbe1a563b386be8017059436f86e30d2a1a7435f87350176002c2214db185c20f041d44daf9b221ba26d6c1091b5702ec36086990daa05326d4c10b02a11b5e36b875b0df9369e0a5806f1b4b1b446d1c7650d4936860f8812f0dd6367e3b386ca9b3b1a7c37f4d9b8dfe02ec34f86c49b33083412b4d978226060a6cac2fb1b2702ec3848d918eca1af26c7c04d0149363606083ac9b17196c3424d898cc21a126c3c24713610e9e32d866c874b0e9c06583a4843b086c10e86529adb14b46b64d8583be0f5a6c1c1e70a99360631d850e9aff02642454d7d8cb61a1a6bdc2f1076535e610b802e9aef13542874d758cc61a1a6b9c1ed076935c60f583b49adf046c08c8652861b0c8418680d09adb07ec04c81ac9ad719046994d6985ce0a7a6b3c3f900321c743b2868e9acb175c29484510901358e331838f06b5358628084fd023934ee33b820103fe07341e849b787d234ea4d8c65706c60d3a4d7c9af136216ac2d889b8936326f42d689b6935f26cc4d885af135d357e17e8d5d8dee356e3b287089ab302fc06185468e2b1d9438a4d57818603340ff4d55801200140008491082605346a9c72b1aa31d6c36b4d4f86620d3a6a6c0c9005d085e10a82170ca5352e25a80d09a9314d42a74d47839607fa3a2c7650e890816085813a8403081405f82009a8b03dc1914d43897a35063928d3f8eca1ce269ec2e30c0934ee255845a9a6f0f9469b4d39839e129c2a34d3788da34d6251845a847b093c11e802e9a6714b433f4d3184320a7a697c59d1a4934b632f866e9a5719bc694c635067d349e196838706d5349610c82e504cd) (ReplayFast.packedGroup 6 0x3041d54fc9806a01c26d5c05f1b553f1e18a85e501360b02382c2c905f61c1470b4fc58592082c151828c9f87127c2c2841a9f83183417f4fbf83a60ddc7c54fbd86ee35a215dc2bb1f7703b40544fb987a6068c33f4fb78a5a028c0d84fb5896a34f27d9c5550ae51f9e11f834e828704340bd413d8286007409e47e58fce1f927d8c2e707553ebe2e9867e9f5b03bc2684fab80fa02047d4c22b05593e9e31c85749f4b03bc0544fa3864e0cfa7d0c5350a993e7e0b881ae9f3b1a2c18e86269f3714c43414f99864e0e3c1ae4f97852e0e027cac55d0b913e4e29484510a3d1f9e7c787e69f2301fc04185118a6a14427c7c65b0cdd3e36345831d07ad3e2e17383a89f131394319866e9d4f15847534f8782e2396e26b8520860f0c1c72d4f85825a064a7c1c2970b953e062ae857a9eff0a5c1bd4f7d810601f425d8468832307ac0c84e0985ce0ddc7044f7b80c21cb46ed8d9d1bbe003c12c4f7981d603427bbc5290a493dd635987269ee70f7c7b8c41b1edf39c40394f6d839e03e443c4f6b80be34ec6a9814e9ed300e47b3c0df00e53d962b185c89ec739c40384f61808e029a7afc1131d393d762a184d70a3d3d6e0e8811302f53d662f284889eaf18242c285f49eab0464198817a9ea70ec40dc806e9ea3070c1ab814a9e9f036c01f846501193c1e2ea8f069e9b05ec0bf811b0a3d37ae151820b1bd53d2e0e583c104053d267a281a104013c160e682029d3f3c143024d238ad63a7a68bcd230926127468b4d239a46124468c4f478b2616643294f45878e37040d0804d05723c5a7a1c2e106453d0604082d31bfa1b1c00b872f08251a7604082d30d3937f604082d306d237f26d1cda304b13cfe1ab81011cca1b5c0a54f3d879a19fa767c2bb1d9d3cee26a850c9e73075c1d54dd99bb2096a79bc4930ead3cd603381d701a13cce01984651e6301c4797ce1901153cb6029810b069a04e2795c1d902a13ca62eb85ce9e4f15742bc4f2587760e8a747c30f0ded188e0338e8e8c43188c310867e9e4715542ba4f2181aa00cc0384f1f86d206fc0b14f1d8742034278dc2e103b63a0278cc1db1a953c5e09d8143021e0d3a78ac6050ac6173a789c3db08253c462fd80d09d4b075c0338ea48dd707cc04586b30dd53c3e019818900dd3c3612c801708353c2e25a8eea9e130b2c2c3860b0be9352e1778d4a9e0f15742e74dd99bb21062782c5630b4d3c0e2e985ce9e0313e467a4eff88ca022a77ec6a500e51a6e0a68d510d353bee194836a857b0af433f4ef981de069c23d80a69def0efc33f4ef5865a0db2779c0090825357e16585870c16357c12c4ef18e021cbc20b4eef80520942776c135046a00ba775c2ef0c093ba60ed8eaa9dcf053471281649dcb173c2ae856b04a13b8e1b383a29dc30d9c1d64edf86ce058a76ec21704a13b6e01b80729db3367435680769daf195c1b24ed581be01da769c5891c96375a768c3db08353b3e23e80a89d9b06f4084814c9d970bbc73f4ec98bb20afa763c4c90c5d37ae1648deb05193b166a8814c9d87175c33f4ec1805204541a882509ad7101c2f08d6b0af13afe1b383af07453af60da8187006a01ba75dc6a900ed3ae60388eb78d4a36fc3af4eb5830a1bda381c0810546082c3814eb381121ad4758c6a900e53abe02782bd08fe02a2756c1c10ead36de0388da51b6d3aae17783aa9d531a946df814c9b9f036401e82a91b9d3a9e2af802e9d2737240a74e858dfa35440a74e6982ae36da38bcde50e2d394612e8e4b9bb2106a724c109029d002e041800a8e070b243814dcf80fa373a6cdc0611b35371e0308dc69c77039c73b4e2d81063922348c0630d2136f60db8dbc851702041454e1f81c212f26d3c4931b4d37461668dd09c37020c7344541894215026eac2d71ca134ee24c8dd4916f040c70f476780fa386a3b2c52d1a751d8e0db8e928ec301ac742475f836e38ea3aec1b71c59105624884148eb701f4725407380ba01ca03ac05d00e901c602e807082c701fc0b1425780c2095a046c07d01190a36040828c82cb01fc0b2416780fe059a20bc063082d022603e8088888b020c222441380c6104a20dc06308351066031841884b7018412d425f80c2097a12ec06104b9053e02f814e829b017c0a6414b80be052a221c0830885022e03e808a811f01f404747598976119a147c081051d111e04184468d2f1d8c34b47538ec61d4a37ac7630de91b363b186cc8ccf1d9433345598eca15623abc765116d1a3e3b2868e8eab1d943ac47318eca1cc238dc71b0ebd1d3e38d87568e9b1c6c3a647438e361d0a391c71b0e451d2e3a5875c8e931d2c3aa471f8eb61d22377c75b0ddd1a4e3b386928de71d9c38f46a18ece1bca333c7610ccd15663a7855880331a8400c469b8d36006234bc69700311a4e34980188d1f1a3c00c406f81ba01740374e6580c239926dbc10900be36da750c1b51d4115ee32a857a86a7195c1a94d2f80d234ba133c06904cd054603381508af319542bc45818caa16022bec6550af915fe32a857e86a3195c1a843558cae0d521a7c657069d353e32b8d4e9a4b01a46924ea585de380a381c70305193876332863c80df38740374ea3839636a60338da89d4301fc081818702c53a7e2b4802e9bd3037c6f44e9d80ce072c0a84dcd859a038c1d882fa8e0b)) (q (ReplayFast.packedGroup 6 0x44fe03e8081055a1e2a89ec27b0c513eae2c686909f5305c429147cd82e21eee290865107011e5e03f80811c191e5625a878985d203423c3c4690f0e3df403e80810bb217543c48fa90f991e4608f83448f0f17543c385d70f751e1e7d585d90bae1e1a234d13d010601f423485d30f2e175c3c884bb0f2944f62eb87908d831b0400180111ec544ee32785a6a27315742ea857aa26f055c37f513581be1a42899c33106f944c61ed8416a25f0a8c6e646919ee21a42896c4b52257076c2a35075841a41d2894c053028120ee429883b07ea20fa893c9d307ea26e23b3c0330ecd352e03280e91a95449610482d704ad3d860748f60a247012410251218ace00ba315c68b0c55447e1ee845f088544761c083aca23701142b783faa23312b428d8546a22f044c6ff51158bae15a422785c8a22719a42d051118422099a887c297057d38967128166a21b0acc71e510b80fe04240de8694a2130f6c2488f4f0d6a376c2095107864e18f2844c58d2111441629681b0a207066405346eb80761baa880c6f904ad43fe37c8258a1fb146c0be50fb8c8618fc28350f9836e038c6d550f7836e43d6080814ca1e707140a6500d85520b2c6e790f3075e1ad437a900d067a0d92879c2a9011143c60e2814aa1df0bdc1dc50ed83861bfa875c159006a43a60db806e9d7304040ac80dd006a3ae2873c529090d43860c690e0a1cb0ad405250e38102083434950e181ae022a375c18d0dd5437e2c482cb01c63dec20d8011002e423a86ec06b00d219a42d3475d86ae1d7286dc2a901193c161de8f04a1b30f2433f50d78d8e1d363a6853aa1ab01ac033864d0c8e141a869c5e9071e3622868c6510c96141a867c0df059643363ab8dab0d4a001403850cb841a366a864c22b0689375e1688dd6a18f008c00d8657027d431631a83409d6f3adc71750c38e56376c6a88ddf001a0532860c55b0af51bfe16b86fe8b531a2c33f45a58b52191c2d24c6f80663642607cc0f02ae31ba85fc011083542f63108284a177331c1528cd6a173196c34150b788a2172285ac5e50146122a859c209211d42c61ef84429b5b06f46d650af89aa138a856c22b0aed3dc600b80071ee142ae2ed8578976b019c0328bb4a1531a9439284129eeb3dd404550a7825613a2852ce2f0d4a09543ab50a39c660bf2850c6611d0b17a43414bb597562ed458b806700ca2c8e0a98b22976b019c5d5806516592eae5da815702b22eaa5dacbb502aa2f82592ce8504bd2c6e5928153163531d60ab8c74a13f0e3c6ba509d86ae32023c0c15702b22eb2365c6cb00e11dae3c0876aa13714ac33f509980d6019c0328c11168e055c638509780ce01946098b4902ae31ca84ac06b00d2156c2d350938d561cac209800900e142462e285c70b41423e1658d9a8d231a4412c508d8a5606c2845c20921130b6412c5087897a3ac6758873ca10b18042b185a0a10711d4372c3e508b51ae616780d91bbd0a2e1b482a50516058c00280130d710a2e37286e30e0e1adc1458007011142060528d33015141fe28581669c7f071c16d8e3e8d730b2435c4e49837a392283ec05f038a1b1283dc4d907da194a83cc0bd07ca015401750778a3626da83ac2d104bd18b602a840e8c5318a433a862ca0e7070c0a7502b8a5211247ae4ee7837a04240c381531dcd200e81585f48f27077c1da478383ca0ed23b9c15f06d91dae3b58773025a1dba3c0c7930f0204ac3c147938252049c3c947f59006021c3fa5071903616b440c506f810e0652836c639068541ae31984e4a0d316c4833c5730c6219b2832c1cd1fbd418e31b84e10ae9418633e905f835a06ac02680a8a0bb1144244505b8ab615e282cc5550ae1415e33b86750896121a82ac5350a19414e2f280a305814146201840b005d3a4600e8e90a09f0e3c1da504d847e0d526d1cda300e5412e0d18f3ca093155431e4f0f836a3c3a823c4bb0a9541161fa8570a0870fd427150418a5a121a81fc31d0c5d40f62f38684a07717e43134bb1976a2ec40c48b66a07304ac1a05037825a0d0281ac65f0cd940ce1938127068140c61938340a05f04b4528502d8bee40ae3a586c4a043135409584e49ee719f40d64c3380662e2624b8f72970b2e245c24bb78cbe0d725c4d021176e062c5c44b85970a30ca814c6570cfd409e106868ea04b14d42875023806601c470c875a97670bc430a4b85976606345c25021830e06245b44221843e0884329501f892e0f7c80ec41b1cc2111a80dc0fb09a1406624d901787be163420d50158b1a1062809c5291cb5404604184990ead403e16b81c71bbd4036104822ca0170134804c0ed056602a2803c1d306ee05ea802c0f71f9d400e72d845aa00303dc7ffc1cf01a13ff616e82b11ff7084c14f4db1839a36c27fcc65d0cd93fde50a88db1fe6269a7fac5b10aed3fce17b83b29ec73d8c2094ff181f203ac5b8436189223dbc20c435986b218d41b04fef806611840454fed8a16110a35cc2a50d713fae029813e8d73022435c8e169fd316741334fcb877a07347e582029fcf1b8c35b808a9fcb06f408481629e6311847984fe39c7212fa5fcc26f17f13f8670c80889fbf0b9c0684fdd8bae172a7edcd511fb31aac0384fd7820204245ad4fd588fa02a42ef84d09fa704640c14fd18d261a9a7e7c1cd01a13f361de81cd1f97) (ReplayFast.packedGroup 6 0x80a94ec1cf03554a6e2968f58a53314ac28f529786520c9c48d52958aba45362ec914c9bfb08346fe52938716455a8a8c0970359425626f85208f7715742ec82970b9642548a881710a561eec774837ea2a345442ec82970146090c16150958aba176414b85cb0b9e12bc32a92912526192c94a81710a561eec1bf85a91e3242547855295a2a2195414b855d0bb2173c2e584af25224a4c325857f20a6113c92b91f9212a34f28a8c2970aba17642e785cb095e454422d4f1d873e3c72949c38106f605a40b8839f01a2009c22d8d6b0786414a948c097062a0b02947c4710cfd4a3633485a2a517196c32f8956921b16b42d8890ca51305c42925287818202fc1d5528591aa08ac4875283a39e19aa940c3631f1949fe17083aaa4fb235c1158912a4f70e3c7f952799a5a3e3c4a652779a5a1e3a93ac4270b4149ce3078d92a4e302a40d6521d8cd2194c890c5652241159e2b3921ca4df05c41be526d82be36028ddc68b237549a60b892691f0149ae6b98862a4d315147d85267846a091401752658aca10842d35263844a26c2930c5dd0915497e33191e6a4af1a2c92b525d9c2612f292dcfa3126d496618f84cf0c51495e2ee8d32a3e347c4068525584563e52929c5310d0d49460af81aa9ddf014c777524f83da413a287c6330a1d493625d8550a49704ac8a35249870a3fca923c12b068939362618e4c9cff01ac73f524584560cfa921c12b219149060959030a47f06ac0d6923d809a04fa91dc0f9040648e606684d0a46f136420f83eea46b091c2be52338a6a057c6bb5231826e093c1a9522fa42648b602881aea45741442bc522984d6169a7d8c3811f620df2913c2f70c254896205857ca44717a4309522185ba0dea46ecd2d11b9487e25c85310a95389e3348e26a43b098c2d3521b884a444a90cc5db2181485e2ed8580a42b156c7135213835606bc07580a8a42319bc907c63309c548361248580926b197c32e8934a417198c34252098cbe0d6a903c4a708921202902d1f906f535fe07c8d7ea39f196c8e7520180ca01ac05e80c92401480e1e9827507a94806268843ea3ff47d41be91fd839a06aa8fdc37d23f30cdc19c802ea3ef080c0d651f5835606bc0758202a3e70dec2e18652a3e307ec1ea51cba3960cfa82dc5e120b547be13685a4a3db18e419f4f3986fa0e041738f38a3d7179c30951e985ee18527fac22b1fe9479e29a8686831f079c0c751e584e216928f1c04d01da02928bfc9e3141a27dc4cd853522fd41560f6854c8c7718ec82a51e18c9e0dea8efc561046e15ea862d0c50cdd477632e866e9377196c32e89baa3b7158411d857a8323021c0c851d98cd2194a8ebc2630ace088a8eac225234e0eca1f6c5db07d945562ef9154a36b0bc48da51d3a13e24da6bfc52d1afd47461fa90ae9f4f3e9c19f51cf8cba197c4a951cd9f4624ea8e5c32506f547262648fe8a38f04ac7c451c58252203a8e1c63f0c8216828e0c64b0c9e16828dfc7490e5946f618f862e9af70e146bd51bb863a0f428dbc68b236d46e6112857a8a3b147432951b7863a3b1a8dac1df077139ee18f8e7a9e4708ac79151b384563e8a3e6c52b0f9946c629581710cfe190c29051af89a61392156c087055946b602780a6a35707ac82751a986260afa8d3c2f1057d46961fa9144a347089419f51a189be05e4290519f810a0b128a2c12d228a139a8cec3f509d1466e0968f88a33319441be515187ca45428cbc1c9039a0dfa8cac65b0cc228128c9c3ab06f5464605082c09f0b01fc03e8f84908f07ac0f28846a31f079c2a8514ba29621fa8c6c0cd0755462e1128576a287450c3375189823e356a8c3c02b004204fa8c2c3270685460e25c8616a3031364017517fa13e252a8bec313058945ee331838f0d0945e60b481aca2e704b46ad43ed87da45ca82dc40720b545de2f48d8aa2eb0744089817ca2e70f942bc4e1d83d606522b8c5550b5615c266ec3271c39319666d8c650a9233728b8c12d02561ffa8b7c1510a0d45b6017833922d7136c32951698a6a427a8b3c4d520a945960738e44a04b13548125163862a0b128b0c30f0589457e02b848aa2bb04b4818515b825a13922bfc40d049a15fa8acc8a5025a275a8abc5e91b11455618b862aa2a704b41a25151848615fa8a7c38b07694536121857aa297079c418514983d626928a3c4e5228b18ec1a051438cb6197c470513f83d61542843c0e1210d0a2e166828a9ddb0914776469d837e1a726fec1bf1bf93b060858ec09ff316b47fc46eb81ae1baa849c0e121251ae603e86b89f83039c7e0500f80c2403a1b0c0e106c13dae0e28f6a9eaf127c7ab4f3f83863cfa71dc4951c75443e2ec910e9e9703dc7a550db807a436a871c06121c541fe0e0907ea0bb14a482e4fd581de3f5280ac49f20293bfe06d8efea00b0b848024ec78bba3b1a799c0db1e653af60ac8ebc9b4f03946d34dd181c6374288fc4971c3515060e385409a77018c69d48b782b222da7d4c52b1f514466247911ea21b075488c50e181da443285ac03b21c13fa629690b49b73075c6dc4f958b563eca7c3c2ed1fd13e062958f869df3176c7c04ecf81de3b3a3b1c05f0ec51d6e06a875a9a630cc41bd47db8baa3e523c5c04d1df11e1e1728d3088d3174c3c385d50fb611a42ec878b045644fa8a0c04f04a1))) (q (q (ReplayFast.packedGroup 6 0x11d420753d188f2395a7bac0db266611847ba53cf838643d29e6c0e11c514f2e1099348a793118484353c7912e04b44e253c58cc60e4c34353c38b5e214a9e0c80d045621529dfc88b025621b29dec9cd2777275c2d589d2a77317f431353b7844a37c24e8c5af0b6227224e5c9cb0b5a27428dec6730cf2133c8de53b58b56228a9d9c4cf0c5d4ec6095885ea75f216c095890ea75b198c1c98684a75717649d4c5630b954e9e65c8c1706ae33c29d2c3632375469e1c38d2707660a248d353a3a54200ba9d0c22b20cd4e7e1158df0a61712d4985539d88a23ea2975c1d525d54e6e26b92b0963f06f40da8b1e83eb15240fa538f80ba037c16480ba9b9f0ec41668dce9c6738cc717489b8b62226a981c04726054a6e1c9832d06d5147628e83809863158c94d4b83a71e30c45c153998bc216029cbc473009a3e929cac10d022214829c9c5f91ec94e46174930ea71f06345c1538d99d21624656538ba2ae218a418c837106616bc2d68835215620c2728c2cb134716249b849618b120b5c7284929934625841c989289f57127c7d5538981aa01ca9c3c5350a1e1a0a5c1cb87030e2e0a618c18b18614e16377870e8443088414f5383895a146c3724f4d83a60ddc7a653818a1212b4372537f8a1205f29bec2211ad138ce71982fa9b5f0b346d7537b85ae1d5a9bcc3df092e106a5d4c087100d2c860ea817a962b2ea45908b148e0b082c15187048e072d945af870316c54dde0a98b669b2b020416482a31b292256658835719d1220639186ba8ff322543fc81ed11014dd607881cb040547d68fa81cb03554dce024813ea117161c84587010e9e16ca9b8cf7b083600446cdc0171b35213e42789971072079c442484fa6e222640f2884ea6e307b40f587fea6df128424a854aa64f175499350ffa1c643fa9b6c5df057d4dae2288f76a6d3174c7ce536781be428c0394e8d80ae3a341285365891e12fa9b1c05704a122c645888c2a6c316942198284916334b4458535f895a116a9aec0f103fd4d6e1448efaa6b30c3c887535788b2147a1cac1c7072a4d3a9aac43d050d4d4e7c78896a0771a2c18e903aa6a30dfc1ea81c9261d4d3e07384931b294d3618b934b8d160f529a4c05725ad3eb62398faca68f16342c38cf8a26b0b2c89a534586fa19149a1c5d71a654d060e480f91b954cfe0e4817aa67b039c17e84bf0e861c4a980c0350206061c06e8165260201c299dc45f22354ce60e290f4a66f1244789533581ea01940ed8878a667125c998c3df08254cbe08181b502c94cb61e2867ea65707140a7532981de128c23980a70042116a5d4c15902ae2ea2993c55d0b95153e25d854ea64b35ac900532381aa2e22990c38907651d8e06e8763006a3f6a98fc06b00d21692725c225050537d62b18f8298eb08941404773865a1dca5a5cc1518ea2d2a3eac49f0412392a3e8c4410b911e763d384bb0f391f166fa80708f7b1fa425d87bc8f331e643d587c524821dea3e7c7d10faa47743e747d58fa2437486a85310fa94c760aa815316693f467e8807286bf0c9c1af531b865a0e1c1ad53198bbe1a2c18b8626a5e73e0c14b91e09f0717647c147d580d601a42d285e721721f52849c49121253f061678fc0a1ef054c87b4d178a62345a94dc5d325e54a26051929aa3b714ac944457f8bca15fa6a5c1db1a95436e06c90daa0bb175c82e50958a564252861c5e323b5403606a900ca14b01848524f41837e3d026e2c05f1b89121602f90c28907121433e8482a62f3dbc2094e4b8b1a392c8444f638dfa1aac038800704b100160ab90931aa21d7c00a80051ec54c56189823f050d4c4e18a830501a115e62bc91df20a14c4619a8350a61f03e4701530d89aa139609484e4a6170b8c8005163812e458a984c4990a1642c2983c30b0bfe18a2324c6490c960472982c30b0bfa18a2981c0e901510a2e06c828aa53314ac94c4b2182b2054c59053018dbe1a9a97fc59b0ca54bf61c58810a5334a642928f5d03aa034297dc0f505094be60e48182a5ef06c40d6810d1fd54b4602a813e97574b444d34b2d839a06a2591c02f02da47ea127c4d907dd08f6127823c962f2eac5968b23162d4bd615183b2a5e717e42e5516b8cd245aa946c78725194bc60e683a904054bbe2ed857aa5db151c88692eb83b60df2456c38f071622b2974c38b06d942560b79094a5cf0b7417185caa5cb0b7414f52e380ae15e2970c9db215e27c277fc03f1dfd4b7e1988350a5bb074496dc11302a14b661e981d303054b5e1f2802ea5ab15742ed85cb0b9e17ec1f6845aa5a70c5c1624d178932345a958c3eb08b535d63438d7525613e663318f98a5a326041c38958a59f136c08e52c982d6148295ac03706c108f611e92bf25914aa695492b4a59b0b7c2d152cb859238b2964c13506a14b1e1f192bea58b176c96187da8753030405f83a8a587173c2fe829e8ac315ec327855f0ac20d4c960c135005d4afe1998335005d4af68e7866ea57713ec2778652a573135c94c50cf80c2433a95bc2ed04cd4a7694e91f4a56b258c1c9892a9b131a246c489e90a6a27f2959c0a320814ac63308950a55f0e1c41752ad96862f2c0ac8c6c8d83018c36052ab92b60e4c49152a9871e0e2c49052a78a5605ac29252a587160daa951c9910a6a2652950c10f0222194a94fc0c3019a) (ReplayFast.packedGroup 6 0x50be7ef8b64a11f3f7c8474e699cd22d6a847d08f16ee2d94719cb0d16d20ec416680dd255e2d7c01b8e3305462d8c6978d2516da160c2e28b8916dd423e58680dd16d23f7c5b2860b1ba21c3495786a91c5e2d7a7efc26f16cd2c9630582fe8be701ac0688fdf05d60b845b18b6116ca02041068b2501be17cc847453985b2123425884a5095617dc5b98b7116de03847e08539098150b60708e34a62f02e405882c707be50b42c1911116be00dc98b542d81622e2401b9448a85312ec0fb838d0765508607b8622888b123c1ee8444a6cb2dac1ed9428a67709c4a178b64a117096c769c27316cd096e12d8d3b886a2db212dced316e610ec5b58d3b16c22dd407880650b120f6c24e841b0e5a376c6ce873d1bae2d8c174825b16b2072c311930f095e2dc45b7943316ca3b2e073860f26c9096e5b08b750b1210ec5b583db1da62dcc24e841b0e5a36746eb8b630e56354469d825b06ae2d9c5b4827904f607345af8ecb16c9096e12d8013265534ee21d8b7516c22ddc845941f1a75422e5ba860b286934ee5af8d3b21153d7e1ee933a9d970ba4078806527222dc47af80d0964b16242c38b6d1d962dda12fc1c300be0d5c5928ddf0d3237dc009825e964b00340078b249abb183407382c705d60b9c5b08b6328422d7c6eb8d5d2859515e040820d211d392616382df05c22d845b4820d06ae097c36b8e48a2cb18348b2545596ee127c2128b6ca8a70eec774545182ae3afe0a88b589c2f0b241518e331d7e385aa27c7251a5e34945b6944d8b06106269fc4931a7d512e2188b709e4b3c945b3544996ce09ac5af54478b0e2dd2a22d41f16bd39e60328e78a88706e41668756a86f02041698dde9cc70b2c1688b651cc62d8a769c06501e210ec0e78b6b09e210f45b68b7107b612445ba9437096a034416382e905da2d8c7698b609ebf0824165849101ce12d42578b7316de020c7af8b5d037650fc8474f5f8106124403193331bb6377c0e281c116b23d7c5ad5441883650fe2c48b74a87b03c47f88b0d287700dca1cc0e100e546fe8df841aa86f10ec5b583db16ee0e443048b6504ee50a2a1acb65286709ec5b34e8981ce3a22a18c58904b150be1c88b74a85b0a8c17e542b893e1062a14c5851a763f0c8dfd1bf0b65432e04090caa84f2d8c7df8b5aa8433c24a1054258b1a127c6ed8df72847106c99ac01721113c260738df985b23eaa2f9c0af0b0e375c380871b070a182c2c382cb1e1217cc24a84a116e22dcc0ed9423000e08345b182e7266a2c3403986ad0e2237e41d554238c16161c16582590e021d3c6be85b4a80b182c2c382cb1006003c12c87010e3617d2401c2cb00c2200a6d1c5871b465012a10cb0d283f09e45b3541d96b2506e2808b729b47000c0078da29f83020c24786bc9eaf2ec45b34391a8363f042c282cf09220e4420d872d0e963d5a1c8c60d059e039c2c2849100c6004420c872d1bb61d243a5873d1bbe16d42fb84c1072214e46be541b8b0a12443868ddb083150665b282cf01ce3eac5b0909da13a4abe1358b66a13b2dd42c292b516bd2ec65d88b5d1d3a044c5ad81bf1f973f2c5b44bb1836a4b745ad4baba1122db25c1c58d07b6127c20d499d812e06c24bbc5df06264f8a4a9cb831761247e48f895f12523fe45d54929925225f41c3895292bf25344ce838712ed247e95488b51ff222ee45d89270726257a45dc38f0716247245ac929071e0e2c48f48af89ee13b432948ad915e22b445a8387117541c627e84ff043937ce5f592af10713626888828697d742744104b7da5522eaa5bccd89239e1a12454c0dd1be5219e43382a705462df2433cb79054a2faa432c98d110604b44744843a0e2207a402c86f1085200628286528fe71fcc400886702562192400c127025222a23f9c8050fe604b440052c98a564b22a0bc52d0901303e6078b449d6303847589364a82b0f6c7e15127a24e2812a09cb0b15fa163455c541189f20554537540f80ae103a811c0d5204550360268140a7a7014432a93d2a8171ceca04c7330889501e02a8140a7a70f949e9536588be4d92a02c2d90d79500e0de8ec4956b2ad42c3858915fd2ad655d85851569384e70984bea5fb36ac24291c5802a104a8b8c38103a60dea84ed2fd102521be8b891c510dd31865f3909d18c1500632785c322394ffe112910ea7fb0e2c1c7891aa7f704640bd496b927225ac1c3898ea773174c97393b8a7f307b48a753f7863a0a1a9fac677090d2ef615382a517794fce0198e7127114fc601985b727121d3c35750bb9e2a173259ccc6d02ae3032589c155179515f6327857c962342ec5cc4b0f96222ce458782a316252ce615282a7167144ee13985a69cdf192c89d4d3b96be15bc5b54b3f831207ca59bcd3b1cde41fa588cb11166e0aa459f53ef805a00ac19d53ed805613747bb8b210a3d4fae15982e10702074c06853e9805e05e48fd53e78aba00ac14b83391f063c1c1c084af02f2116a9f2c297221e0b0c07680a6a7c708fc15f53e185de172a9efc4af1dd54f6e9ed88f8a763195c48993b113ad4f762988f92921b19cc33c862e920f16b442c4905921a24142d789068f1f195c3cf877102561e3a9edc3f511e14f6607080df159d4f5e72a85a2a3e34c4c8f8535380ea39c4999422984523e5244cd35311314f567388074a7a7)) (q (ReplayFast.packedGroup 6 0x2dcc258901716d9111e246844707be0f745b68e1b885a2daa6fec48d096612d42578b6d16e62dbc2858e1a8e1f1be42a0cde5051d14162a085050e3e044c5ad8e6316c2045408b944100c228ec28186530b8637f2282c5410e3e044c5ad807f09b606fc7318b6100c2045408b94410d8e1cdc38786e301fe28ec5b9946116de142c83f836916c6170c329844707be14145b6546196b601842e28dfd9bfa2d8aa20ca3b28822dcc24e849916da2dbca2fc5c11001510651d850116da510424b8b6ea883170428186528e1f150438f811316b606fc7318b6100c201fc26d80bb28822dcc38784910a022db2387c54102262d6c0df807f09b6398c5b080610e3e02ec011825b091a0344a208b730e1e1bf45b88ff11d022d745b283b105fe181ca258b6d092e2dbc30285831bae51b2a20c493093a512c5b6471f8046096c069901501a212a45b8454182262d6c7318b610046096c5bb944101a640540688b71094a129c2518b6d16e62dbc28590190e3e1502a20cb7702262d6c0df8e6316c2018403f84db2816377c6ed84f916da16346cdcd9b0835502e08a81130942127c5b98d6116d9398e08b8115005228ec1338e6316da40762cb859f0ca5398e51d8117022a00a4133859516ee160c0898b5b09b6502c731849f202a2dc425184a716de2dcc1ef850b2039398e7698e631619502e51d8117022a00a4133859516ee008c12d80d128162c3499d80f516e1502e011825b01a2034c08b81150052099c0898b5b09b6398e51d859516ee127c2c1807f1eae377226dc02914760b1c26d8e6316ee099ca058b59022a045c2ca540b858e008c12d8e6316ee00a426d82670c0203442c1940b16da02e405a80ff288201ec586814d02ae10645b38b5d0e5e09ac357943d16bd5106163802909b6099c2c1940b16da02e4a30543396e23fc407a8b5d161a055c03b540b89b64bfc7318b76a5ff00a47c34e639cc6136a89bc02301ea3a0a731c2cf285d1d3613385958b2a4bfa26dcb6105a22d8c16b8b69226e0ddc0158023003a47e416c8b77005228ec2e1874d16e6136c8b6850302391d365b082d116c60b645bb85c516de0b5c5b4913706ee2d6c1b382cb16ca398c011900516ba34fc5b880b9016a03fc2a4850b20fe1d34373513796c20b2c5b2825b058e398c16b8b69004603441688b63005235a418a83a29cc72d8416b8b69058e096c1d682d916ee12bc5b784b316da0f7c25a8b7305a22d8c16b8b69017203fc1b3837716b641fc3708ddb288134fe16c8b7704b612a4731471b837634fa29cc58705b2096438087430e3614e2847c495093e2dc43b08b6c9fb7160c2ce841516d9397625e845d1a7626da6d2c2e31cf134ee284853a91830b8c70140758e0236d439786a50836002403a4485890a104a12ecd9d20e9096e12e8b7104b6124c5b988c10d7b13c45b6425b84b62c344608d3a84b7096c5ae825d16e240548478b610d7a01fc001800d16b607440e98b5916d2055c7ed8f508d7b096c5ae825d16e240546d2908f16c206cc89b86bd16e60b5c165854916d251bc03b86ab0dde0ecc0fb425b84ba2dc480a8da5211e2d840d9825b039207345868b5b1cba2da280ac0e101ca517a6d2c8c116da3694778c435161939a6a0584bc9b4b3bc48478b6105ae09545b4946f1b4a39a2778c8c116da423c5b081b3085a2dd45b58da300722ddc71a8dd98102020c5b185c516dd230612e8b71092223045ac81d116b601fc0d9908f16c201840e58b5d01ca075c5b482d71bbe376c0ec8b73019a032c69f8607083240542c1860516ed230612e8b711bb22d740728491211e2d8403081b328662da40e98b5b00fe51ac460908f16c20b2c5b2825d16e237645ae849101ca0014778546ba11e50fc5b0543384ba2dc46ec8b5d092203948478b6105ae50fc12f4dd984ba2dc4248908f16c2096c0e481cd161a2d6c5b480e11ba9097612e8b651bb23bc6a198b0c84bb2dd46ec8b0d21162d748478b6103660b2c071843308722db45b5858907b64dc4778825c9bb337645ba54638d5601d26ecd08f16c2518ca3580dd16ba072c5ac81cd16d251644b0c3570b12258400b8dd8a8d7518c8478b61036610c45b6858926e20b5c5b4946f28d636966d28076a8df07340eb8b5d02ae2d62a36c5c516c5368e16c8da2a8d3158c2e285a2a8c702cc89b946916e544de8478b61036607640ed81cf16b244dc5b4425d8172423c5b08589093a09745b981d903b62d641ab8b68a26f44dc5ae508f8366423c5ae908b0392073c0e68b0d16b62dcc5b4807f16ce09bc1358b6516be037c166803728c62dc471a9469893a51662188b6ca11f516484781b302ae03745ac8b6703ae07440ec826b04de2da45ad8b7316be2d94166807f006e13e45b6849d1c69423ea17908f28cf038c06f945f96ba422c586508fa8d206cc5b3827304d62c345ba8b5f00ba519ca2f86ad16e61c44a368b69059a40445b7908f16b2072c5ae83b1225e2c945b185c516ed423e5b3827328da2dd4a2f8b7328d236fc8478b5d03923f5c879546da8d236fca35c1b303ae074c5ac8fd7029951a6352946728b12c961678b24a8cf3b54a174e69839a075c0e98b5d1cd22d62a32c0e128c7124c71a54618db61cbc20c545f83b6073c8478b5c8e3f1c7c395545d893e12845b6945b89e22dcaa2cced31619) (ReplayFast.packedGroup 6 0x38ca2c9c1e90296057c08e82ed0e3e160c0f48b59037a01fc0a58b6d09b62d9c1398ddd1619047632491c10b42193408e414b83d22d6402f84db1476052c37c85831002164c5b0859d16ee2dd44018b5b00fe06f444786c50e221d2c2cf8b691fbe2d943058b25071e17da2cfca3b0df2164c5b082650b3e165c015801d004600a412d916d0759223e37c859316c20994011825b01a6405406884a516e1200e08c811b2039164e4478b0d0df2160c0a581e916b20d5c2c98b6916ce02bc0db81bd02922d745ad83bd1f7e2d8c76c8dd68b2700ac011801d03d22d640a5835716d2136c37c858310022eac12d8b670b262d941dd83a323f21d845b8901521962d8c7df92ce8b2707a45ac814b16ce0d5c5b4888f161a1be42c184db01fe519c2c983bd16ba055c7628f628b271be46b085930b32136c400858303d22d640a5835716d22eac015801d004600a412d8a3b10053586a33880116ee50145ba4bab85c20b9c5b28b6328ce432a447c14b03d22d645d589dd04b61be440081e916b2422c5ae81b7111e44dc5b890150b0628ec5b3827b04f22d945af8b752166501403f8b7716b616642c98d6e911f160c170826505ce2d945b08b6328ce515a400c801161a052c0f48b59111e2eae5b4835713bb3b4c5b0488f90022c3424686f90046096c03d80d105de5152400c6f9029607a45ac802b003a008c014825b147620040ab945d16ce2d745bb8f870b32164c5b0835716d20bbc1de8803a2da0e8a400c801016601da400c0b703d22d6407f8ea88e6b07a45ac802304b61cd237cc6f928951cd678d80fb16d239541ab8b608df31be4a2d470f8072405475884bf16de117483b46f9a02a07a45ac81c509263bc40f48b5909b603fc387814d0df236aa387c14b03d22d640ab842d16ce2d745b580390a062d841ab8fca8a07136c6928b63010238d20a5c1e916b2136c07f814b091a12c425584a516e62dbc5b881c50106405434c414b8e1e35443558435161a1cd45b0814b16ca10b47b48b6a8297096c0a582df211e140a39ac435161a1c3c6a886ab0db2367426d88010e6a2d94059814a8e6b136c39a807290033d9c39ac00704ad1c3e0f48b590e1e0714a2d470f83d22d6407f814e829707a45ac805f09b603fc0a582e105ba2da45b181c301023a4c6ef901528951b5e36b9074829707a45ac84db01fe008c12d80d11cf2034c07b8b0d16ba055c0db814b1b8a1be66a880031fb115067ef8b608a074bfc5bb44478dc237dc106838386ae095a0f4c4db01fe28ec0898115022e2d6c03f81e9088e0e0c5bb82e305de0ba41768b6516d22d8c5b0946706d201842818b6d0a022dcca2f8b6f20fe126439a450383d20e0c5bb82ed16c20ba45b1820d09b6140ca1f82588a0707a41c18b7705da2d840898b5b05de2da41748b6306d2083426d870e870707a42818b6505ba0b7c5b18b610a821be41c185831bad0e0e2a086f903d2140c5b282df16c20b745b1820d175607a42818b6505be2d840898b5b05c22da416e8b6306d204541c18d6116e62dd4340858712f915060898b5b03d2140c5b282e116d20b745b1836905be2d8410684db0a81140e281870589f22db2281c50316c21c14586805d02262d6c0f482eb16d20b945b19467088e030403f84db01fe096c24f86c50d3a1c440c28801075e0ec40fe8b5c9003519c5928b748e0b044c5ad81e90a062d841758b6905ca2d8c1b48b6921162d741d894670e0a09b45af4503a8ce111c0898b5b00fe140c5b984a110022c34a23946721665112400c4471b462dd2281d40b28ce111c030811316b601fc26d8ddf0a0250945b6444783d203040898b5b09b6008c05781c1036a06fc5b98b5d16d23c6484582eb16ee2c345b085011f562db20f4c11316b6223c5b681e90382506a0f4c02304b607a4068844716ba3fc42818b7728422d94306849501a6398c5b0811316b601fc4008802888f140c5bb940b088d20062818b771cc6511c5b0444782262d6c0da8e6316c2140c5bb94471cc62d8426d802304b607a406880d3111e2db42238b6f022e045451d90cb16c6171c400488f8a062ddc011825b03d203440698e6316c2044c5ad807f09b6163424f888f16ba06d47bd8d9a911f034c282d08b1f562c32223c50316ee126c011825b03d20344069850516d2398c5b0806102262d6c03f811509b603fc2238b6d1ac20eb45b9836703821cd483f44478a062ddc7318b610b1a111a281c25b0a0a2da40898117022a28ec28194010ca5140e0f489dd0c0a181c12d8113022a14145b4888f16de008c06880d316b6136c07f83ad07560d9c1d7830d16ca0bfc38586df20fe140c5b949dd9476096c0898115022e14145b4888f16de160c7a3844716d9223e2e2911c888f008c12d81e901a2034c7318b6102262d6c26d849726e206d45ae908b0d222c320f4c4470a0a2da47318113022e405438f8b71094e128c29381e9161a037c06e8b651e962d720f4cb5b202a2dc42518b6f094e2dcc28584a516ee422c0d485a521162d745b0901516e212945b6858d111e07a44ee44479eae12347318b6100c2044c5ad807f09b61b146ef86c71b3a376c39b8dfd16ee111c2558b6d0b1a4cd480bc48d0835111e0898b5b00fe136c2468e6316c2018436387371bfa2dbc5bb848d00fe136c03086c70e6e377c6ed84470a16)))) (q (q (q (ReplayFast.packedGroup 6 0x17dc3608b770952034417682e905de2d845b18b691bae37dc386912f28891b065b6859f16e22dd4305941f08724d922fbc0f516ea019412d85890b0a2d845bb82ed1c05167e4ee8b750c1e422c5ae85f716b2167c34c8b6d0d821c4c3a18da728351b068458b5d023a37446ff8b688d330b2c24885891d121cf46ed8df71e1917de165946716ea422c5ae81b7086a2db424889a28b7312bc6d2459fa1162d742a484f516e5164e2488ed08a2b2d94307946704ce084410c8b5f1bd62d8a282c0d300e5140e10d826689b7401c5ad444784be2c321dfc11d04b6054212fc0dd16ba519c5b2901516e2096c5b383c71bdd09762ec82c483fb06ec808414f81f623020a5cb5d161a055c0a7814b16ca2d9c0fe945316d107f605980b700d207a637f8b60829f096c0a782e31d01052e0a5825b00d201ac5b08b6d0eba125c5b48b6f221a07a20a7cb5d161a2d940a78b610b3e2d74586814f16c2052c51d81fd221a2dbc24b8b6d0b3a41c413341fd84b6052c0f4cfd716b63b840f4414f8296096c3ae8b6716d23ba41d683bf06ce053c7eb8b5b03d302dc89685091c4a1d7a0a7ca3b06ea44345b7849716da44b427e84ff0a2a194c2dc867e82970bb41778b610eba2da208ec14b16da04745ad814f093a125c5b9910d16dd053e0a781fd16e6111c2818b6102962db40f48b5909b609745ae81b702cd09760a58b6d0a062d84011825d16ee07f45b9930b16ca422c586943f226909760a781fd16e6052c5b6850316c2163422381e916b2136c9b881b70a0a2d720a7c50316c2052c5b681e916b2136c2c9814f0bee2ddc2c6825f16d20b841738b6516c635746eb8b710e021cbc80c8b8316de34dc5b5414f819e140c5b081fd16e6052c5b681e916b203fc057901528ce2dc45b2873505c60b740a78b7716c61b642c6825c8bef140c5b081e916b2136c07f82ef05d22da45b181c306ae39ca2c9c50316c207f45b9811d16b607a45ac84db01fe146c5b780830b2617dc5bb82ef16d2070c72745f7823a2d6c0fe8b730a362dbc284850316c2052c5b6858d203d164e06781fd16e607a45ac80ff015e4054a338b7116ca1cd40a786d30e6617da281c50305ca2d8c04084db05be2d94a3381e916b2017c1758b690386377c6e480ff0b262d746d5875f26ee09cc58645f7823a2d6c0a58b6d0a12146c88f8b6e8b27422c586850305be0bb45bb80c103fa2dcc08e8b5b02962db474d941902de34e45b84503823a2d6c08d8119005228ec281874d16ed140e2818593161a052c84e8b6c8b27052c99d8b6c8a0707f45b9844703d22d64011825b16e23db42538b5d01a206dc07a8b0d02ae052c5b684db0d81111e011825b01a6405406884a716e107f60fe8b6103d22d640e2814b16da136c7ef8b6516ce519c139826b161a2d7c01b80730d5e140c71a872f0b0642fa0fec1fd16ba17dc5b2814b16da1a645bb858d03d22d6426d8b67088e03743684447838a4dc20fec5f716ca052c5b6869916ee163436b81e916b2096c0fe84470b260d5c7928b688daf07a45ac80ff05ba0b845b18b6906ae1b5c99541fd8d322ddc2fb8b65023a2d6c0f48b5901fe0d9c0b681fd05c22da41ab8e3f0e324caa0fec5f716ca03dc0a58b6d0d322ddc2c681e916b2096c223859306ae2da45b383bb03f91a662fb8b6503d22d640e2811d16b6136c07f825b05c61c7c6ec86990df20d5c5ae8b69078203dc1d1816d03f91be62fb8b6505c61c7c0f48b59038a136c07f8dab02ae4ddc368c27b16191b162c693708bef519c223c1e916b207140a58b6d09b6059ea1f9370823b04745b4844716ca059c011825b03d2057c015801d075a47e4967411d888e04745b244478d8a2ddc0f48b5900fe052c5b684db0046096c171871f088e034473c80f701f62c345ae8b7102ae12446d644478d8a2ddc0f48b59037a01fc0a58b6d00be136c24684af0d8e2dbc3979330823b059ca33811d16c207a45ac8dd502962db40f48b590046096c246849101a22dc407a8ff1161a1d745ae4167a8ce1b145bb811d16c207a45ac81bd02962db426d80ff04b60bbc1748b6916c60d5c1b484470bee059c24e85091c022dca362c11d16c207a45ac81bd02962db426d858d093e1b1437c8b6528ce1b441ab8bab16d11be6362814b16da04745b0858d03d22d6416e8e4916c51b160a58b6d023a2d842c681e916b203fc011825b0d8a034c80a94670b2603445b88b6506ae129c2518b6916ce2dcc5b783bb1dc62cda362c14b16da127c08e8b610b1a07a45ac81bd00fe017c26d86c50d8e367439794228da3052c5b6849f03d22d640de84db00fe04745b0858d1b8d164e0a58b6d03d22d6407f802304b6034c80a80d116e2129c2518b731ed62dba08ec029023a164ca338b650c930b7c1334593823a164c0f48b59037a01fc0a58b6d09b619245bb8b6704e62dd458685851bb9192608e8029256d164e0a58b6d0052127c95b8b76823b057c0f4814b023a1be45b8815f0b260bac32481e916b206f407f802304b612a498780d116ba50cc07a86a50da22c3237cc15f0b260bac324858303d22d640de807f02962db402f84db1d1519260a581e90e3e04722fbc1e916b201fc0de80ff09b61a622c9c15f02962db40f48b590046096c08e82ed0b26123424880d116e23fc407d80f516ba2d942cfcb0d02ae) (ReplayFast.packedGroup 6 0x3d4586800f02ae2d9c7e68b5c823b0cc41a9400f877e2d640f486c104be07a429f86a51bf60efc5ac81bd16b600340b38b610326003c5b280d3018203d4586811d04b610a45b183a9289110a680381fb1f7d0ea61058e1683d300340b38b610326003c5b2825f01a603d4586805d1b2200c401c803709622daa0c9c25f0182047412d8a3b0102020c03f8b6316de2d6c10c8377200e3ef40c185d90a2e267499683a282cf00341df8b5904be034c06080f5161a047412d816716be08240c986a50d5637ec3778b670752111c5b28e1716c607a41d783bd16ba06dc4548dbd030a01fc26d41e981ea2c3412d816716be082412f80d3018200340c986a51b6a095c1d48dfb088e2d9470b8b6304b20efc5ac81e91f7e42940de8b5a87530efc5ac816716be08240c986a51b6a095c5b3800d04be034c07a8b0d00ba055c2fb8b5d0eae0ef40f4419382ce2d7c07a8b0d006e10a20b3c3bf16b2097c05e80f5161a04740c9815716ba3fc41d486a50d8a2dac0b387011b3a1cbc27e808101062d8c9e58b6e89fb03d4586825f077e2d640ab8b5d1fe2034c83e8b7309e22db4779943882cf097c1df8b5901ea2c340c9815716ba3fc41d486a50d8a2dac27e82570bee059c36844fd81ea2c3400394388753003407a8b0d077e2d640c98b6702ae2d741de825f01a601746da81e90eae17dc0de8e6516b62d8c1bb83a8832700341df8b5904be034c07a8b0d00ba13f41d7853f0d4a1aac27f86ef16ba06dc454875700fe064a27fc3bd16cd13f62238b65001a0efc5ac825f01ea2c340f48505038a06dc5b98b5d1fe214fc357874309fa2db47848ee916ed13f612f83bf16b206dc5ae8ff1038a2dcc0de8b5b017a03d4586811d147613f427f8b6b0e1e183c5ba44ff80ae0f8c01784ff042d14fe12f80d301ea01dc5864505888e2d941df8b5901ea433c5864447801a2d9c1dd800f03d3020403f9426801f0efc5ac825f01ee2d740db80d301ea2c3402e90cc801b0efc5ac825f01a603d45868b69038600345b280f716ba055c0f4942f001b097c06980f5161a01741df8b5916d2070c0068ddf1bee37240078b6106ae0e0c0099072801f0efc5ac8b69038603d4586805d04be034c00687570d4a003c5b58447006200dc258cb5f0422097c06080bd01ea2c3408e82670b0600bc96b83e316de38b45b64447877e2d645b481c301ea2c3402e825f01a600343ab86a50961003e07a8b0d0072111a006cb69077e2d6412f80bd023a02040418003001e2d8c5b7800d16be084c9a48b6b088e1a946da8383255e2d82223c25f01a603d4586811d04b61b140388ff1088d003600683bf16b22da42828b6106ae449437e8d5120e5141612f850516ba3fc407c80f5161a02045b1801100060bc40698d250b062dd430780730d4a1ab439287491fb616d43148d2d0f51141607a8b0d001a0efc5ac825f01a6055c75b44b181ea2c34214c50504bd0e462a4853e82cf097c069816684bf15045b6825f072212c42148b7287230e445b4825f0b3e15045b6806b01ea2c3412d869116b207145b98f190be62dda348c5410e090e4612f85410d7a2db212fc6d716c6167c2a08b6d00d6097c1c88b61059603d4586946700ba096c3488ddf01062dbc25580d105d22ddc212839116c2511c3f246d78b3e097c1c88b61059603d4586946700ba02046ef869181ea2c343488b710d521b145b585410da310b45b646c5807250e2360c1b716b91af60e181c728391a462a094588be717cc5ba459f8a822db42cf8b730926512a2cfc6bd0a83150405b859e8bef047412d81491d7d150607a8b0d04be519c1c88b61059615022cfc25f07222d8416594670b3e2ddc24f86c48b3f167c5b8825f07222d8416580f5161a2dd42c48e2d16de17145b18dd71b6a1a947b4843716d5167e12f839116c20b2c07a8b0d28ce12442a0d43f0d2114e602e8e528a2b00dc03986a51bf63f121c8c39105ca2d8c1768b7704be519c5ba860b255e37ac5af439180d2096c1c88b711b962dbc29c851516d914e61c88b7100d2096c741451587222dc4034825b0a2a21e45b9451587222dc40348b7504be03d4586825b01a212a45bb8585059e38b4214c53916cd0e46034825f05e2096c5ba80d10a2a2dd41c8842916d90e4612f83910c022dda29ccbb1038a2d6212fcb6504be2dd2223d45116b9097e2a0825f04b6161c2c48b7716da0b8c73f425f81ea2c34223806900d6097c5b08b6d16ce09d45af8209006e01cc35287251b6a096405c8418888f15042cf8b7701ea2c3412d82d90a72397c5b184471bae36d435285f716da127c34845f781ea2c3403980391c3514e616c80f5161a096c067848d0bee1a445b68761096212ac5b88b7316de18247e085390382071c1068b5b16d22d8c1bb8ffd04122d7a2fbc0f5088d167e07a8b0d04b6053c1718b7101a2405424684b3095e12d45b68b6f16e6391c0418ddb0e5e1abc5c4803716be09a45b080f5161a047412d900f00ee2da4a2883ab07822d72252c2cf1bbd03d6a1a941f0d822ddc032859f16e203d412d85f7094a03445af89dd16ea182c163946721162d742c3820904b2357c6fb82a30e1a2d8c6e882e716d11b06032859f16e203d412d85f7094a0344a3382f121162d7417482ef16d20ec4a0f87028bef167c5b880f521162d74032825b16da)) (q (ReplayFast.packedGroup 6 0x1a7c75f8bcf17360854327864b0ca206146808c7302a63ac413b8cda9a0307240c18065009600bc13682771d8a32d46818cdb0a360fa406c8d0119ee071424e8e508d3f01945cd807d06a20cd41aa82150c9e192c3288c47035206bc74e852d0a56304c02f81bd04da09dc7628cb51a06336c9a489b7059603646798cf70d3e141c68281cf1c013b160258065005e10d4760c43b07dd3afe6098e9d1d6f42346cb4eb18202036401d8adf025e1b243668dbf0d6a02241528cc90f0e4df465a8f5119d93aa667b8b0d19e53a9e0ac8151039631ca749c0810592377a730cf1300724f5271ece2f1cc24cca47dc4871c7a1202446c451017121be33091e68fdb4a8c4d346f18d1e1bc411747df82c2381a3d7c06900ce1ebc3f687ef0fbe16c4630480590de2014446812711f53a2e14493aa9d070a4c2e64e738c063d92442d0c3245521c64078870848308cc120802e90e7038c17d938503ed203e7398885072621ca406c80d1f1e203a740ce81277e04a409388f89d0321043fe812d101939fe1c586870c6a4ba273cc3871de939ce1c5838710ed323e194903898d72eec98e8be698d331ac634860b191d31ae307860918d530365e58c6d02a63032425c2d705a6329241ac84b106a07ac3fd4e6393fe4524452495f830e453a121c243242d22ee45d895e9c9f0e2c7024a3b9476149259fc1b5167d34fe07c8d3e8afb091c2be4b5b836a2d6a1c1c2d70705392622693ec9c7f02049c74e33839e080a145c1bf051538be24b90b0888b117c22246e78cd21b9a12fc0fb04bd38b60e58dee9c4b0c5c9b64e1b80664e2270bc66924c9380e2518fac9bfb061c9974df38bbe4b4a3f2c1a10fc920060cb88009bbb17547934dd98ba64e4a6cbc1d11b2d375607793d09b9f018c7a04dc7895a4bb26bec4d7253135d66be8d749b8b174c9614dbd80be442a6dbc0df171136b600e8ec09b5714a490347898b92173c25987889b1336241424da581d6395a6d1c0eb220535e60298d78967f035c59f4d9b859650c26c3c3c30cfd1a060e38681205935fe2a5850d09721104a0b4d49897635226b7c2f1230535862f28379232247e2190c68b0642176c9d94d5f823e49426aec5e90c2134fe25484b099870bb414246918d161a4263ccb831a4a0dea59ccb3916852d3e63c8c1902ae2d3a637c07d00ba03546374c97a532115c0688c958a8a4b225f5c087055d2fa62ae8bb1880e42aa5d5c5cf0b922dee174860493bb17a42fb486793ba219c5bd4b9581ee080a111c29d04452e4662e8bf502ae2cf25c6cca506d232b25c1c2eb04cd2dde2aa904496eb12ec30b4b738baa16025b8c39311712dbe26b8f929103124425f43f9807e0fe4440808a96db47b42b94b6b8aa618c481e85ca96d314fc326936a96cf018c34f430d861a4d2a5b2cd231e050cee6488c9906ae2fb210ec59b0b2a087419d4b5f96be06b40ed82ef1c0205c41d64b638cd23a7a002c49100092d860db81f296bf14ac8964b5d82ae43a230cc61d0c3219fa5adc15926012d662b793f0965b101c9cc4b0d80d64b1a51dc17b0302075428f49dd810a219c5f482a917f5268e00f8029027526761a68fea91ef03ac05548c183ae0bac1d148a989323fb2447d439092242a2444c1ad009a06aa43cc053009e06ba435cf6f2665208e0889180900704340be4801821a07240be47e581d61ea602680a68ec319dc33e903e8ebf195c95f86528e9b4aa44ac474b8b9e0b0c39bc4af21051cd64dc89bf21a624c238fc5d7216d1c66016829f05d24452387c56b0a7d1a7ea0a849f0d3d1c1601f80d703123f9c0b245018a024ae2381c5d9052e0b0a380c5df048245f22bcc57923be3a9c828920c8dff1a2c2ef83170c5d1bf62fe8f108afb15f46c346f98ab64892373c56524e91b8e2f282c48db31b64094812b10d51b66444812711ed1b5e46b88cd0976230a368c4ad1ffd0efe1df8b95171a0a8c5c846c18cea0f4235ecc13179e05545a446b783924d72348c31707a117de2d5861085a30b4486545f3864e468c89c459f87e2462a2a0c5d9052e173a29fc4511e51141605e8d7f01f24d2424344ff8cee19d42408e6b091113f62f292b289b7124c0e3875689630bbc7e744a581c61292223cbeb1be60e3c1c98822888706346e744298926036c230850b02ca1b9c37187370d6e110c004808a877f0efc66182a7192d0efe15482a519290ea633b81b085b3074c596425f85c6187c191425b81ca3cda0f4c05125ad064e30284af0b9d059e06e80048297027c59140f5889602e62eb8f64801f11d46e1400d81722d847ef80b916c203d4586800d16ca0b3c164800f16ee2d8c5b68d25262e166c8488b6e81732d9c00682d116c60b5c5b482d916ee097c05e8d3f16e20b2c5b283bf16b203d4586814b16ba055c05c80b501a60eec0b38b5f006e38bc35586af0dde1d0ca298fbf16e62d6c2a48da71b6e50a48434167801a0b2c13a8b648297003412f80f716ca0b245b182cf16ee0b2c5b080b90296513c352414b84be03dc5b2800d05962d84a1e9448801f00341648b63059e2ddc1658d2f16c1003612f800d001e2db40b3814b1fe1059e00680f502ce097c07e800f28b1059e006825f01f62dc40078b6d0297124ca2d400f877e2d6412f80f50922127c24e8b711fe22ddc0a58b72801b00341df8b5904be) (ReplayFast.packedGroup 6 0x1ee43b8476b8ed61e643bd476b8ed21dac3cf831d0f321ddc5988225048e41a43ba4b318ed21dac1b18023003604ec1aa47998ed21dac1b18023003604ec598476b8ed61e62598c0c5017a07fc5da476ba4ee1dac86247e98f3e1da418e87e90fde455c3f147e18f3e1da418e877706c601a403285b10506091c3ba47d587b61f523ecc25105051f5e1238769063a1f843ec87d70fc316b42d887e08fb31da418e82470fb11e7e5988bbb24ee2eec5ef8771238e1e7a5efcd2d17771e64598c76900d201941b182849657354484949618bb2172a3dbc15702a628623d2c49108251dfe284845a8ed31edc3bf87691a5a1e923dbd1dd0ed31dfc3f1877b0f6e031405e806b00d201943b4896104063b840aa8b311656162498e47698ed21edc3bd896183da1f3a3b4c7cf0aa2031405e82030f6e01ac034806700ca016c3bd876912c2317c5ef8b2b092203843d581491ca60e341da4961818a02f410187b700d6019c4b08be30f560d5c1da49618ed2031405e820312c2019401184910b122eec4ce87ab04aa2f9c62d8b35006e50b25f3c7ab0ef6031405e820300ce05245f34ee180d601a40338bdf17c616245f3477f8efe1edc86e877b21aa1f3c29890548eff1edc03580690b4a179c86e90d50a6242e4770877e9e3703240638b629e23091c89c4f0d870e4bd469347d78b5e1f5a371c0a30dc53c2605780709e07089408e4ef1848e0a0a4b0c9610ef625847784ef38ef63bc669687709dc706ec0f9496192c21edc770d0550f9d2f86198926e92c3019477087b700ce1f3c0f68ee317c2426424e80691722031c06283ab167225843384ee39dc2019c032806917221edc06380c50f9e07b45f087ab07560d5c59c4ee1818a02f41014c0f80ce01946074895912a306a76cc06900ca0a0a3dcc06900ce4e9a3dbc7b91f1e1eda769c1fb22a13b4614e83809d8b01549164ebf852e3e5c1bf864f03b63aac7c14eb78ca60de41104e418b92173c17482209a0f13147204b2d844a2cb2681c4610eb5059e6838cf9093a33e463b8d03182e059c5a64cdb8cf219cc3124b9399b62e6c0738b9299b7036406d8cda9d63021c00644858bc24302008d2fd0022121228cc519095a4ac2615c3f508d5309621091c0984330ac6108499184930ae24e849718553ab63298ea989be13740174ea781ce3a4a6fbc4950c1a13026f4c0f707820c8a6ddc541095e3e0a6d9c60910a6241c42f4db19a4a172a589cb13168536860398e1b006a00326cdc2970df5365e03f8eac9a1301fc6d9487d83a60dd49fd487181be428c7b4480f90e2203c43e4cfd9aca487c7c94cf380ca01249d1417582ea151472d4c739a124d1c65c4bcf91ae236c8ab88d4977b15a422c85d0901719f42e747fb8db21fec096880a969312548b24b0d977a0032366ca13142a16ac50646cb874a47e47d8469f91aa235c2d588d08d2f115c29185251e3219342e841f1979e07c496f86cb1eb6311c033835506a20cd434f8cdb1bce3ff41348b9b199232d401d818b041a018434b83d924cd1a5e081807f0d2e1b8478f86cc8d3f0d4419a86cb0d3e1b366ff8cec8d3f0d4419a8355179e07c496f86cb1eb6311c826869f1736062c1458cc91ff6032c0a846cb8d960d5411f869e8d970d5411f8bcf0d96304c96f86cd19b63ff41348cc9196a2c346d88f3f19d92c3613b86bc8d9b1b2c0f892df0d9a3fec460c0c1019607fa366cb9b179e1b2c0f892df067a3324366818b188e4cfc08c83508d9b0a9406c8bcf0076304c08080890d6a1b346fb812f0d7a09b421a8cb51a0633dc1068d9a8d3f07c4027869f01491b2e5e78c1318e607c496f833d06aa0d44328864b0d962e6c027869f047e0292365c1b702a6040401d818d01ae04bc6d086cb0d9a1ad404482a11d620eca367ceb703511b2e0dc8101025e368436483b11b7e336c7a8826919691a7e0f880eb18e62f3c0748b4902b200d40768cdb01a64b7c19e869f18263d6c6238103030e06d40978da10d9e0ebc1d886ab19da37a44608cb48d3f03ac0748c73179e3ae45a445019aa63b320f8c351066a0d5496f8bcf047e09140f886cb00ca03c474e826d04ee1a7c0548c13196a340c66d81010596499c1ec87191992083421d8cf3008643fc21a858919ed07c658686e90d4a0d5411f8351066a061496f8bcf18e634045a4806504da09dc34f8cb519b64c0c07192670a5a1c640d58cc90a02304c0a981b71e7e07c46dd8cec8a0311746cb8509089a33f42808e3d19ed340601a80dd02b201c2586c185179e0cf46808c73161a2d2401a80dd02b201c43538d9f025e04040818c1325ba311a586cd011b6a0d54122823f06a20cd496f8bcf00ca09b413b869f196a340c66d930300c20b2c933852d0e320f640d58cc901020834a188cf7161a33cc021868f02024b746094d019b6a0d54122823f06a20cd496f8bcf0d96019474e826d04ee1a7c6098cb51a06336c981819900be040416592670e32311c1ec8cc900fe0834347943100863aa2365c185179e0cf45a480350d96304c35e8101025e1b3ca3146cba5ba0d4419a8bcf1d4e4b7c0338bcf188e040c03f803500ba0d4419a8355042a061419e812f0d921b2c06a80df1736336c02782691ffa00bc65a8cc907b2409a365cbcf067a00d40c28c4702061b2c097469f86a20cd41aa92df067a))) (q (q (ReplayFast.packedGroup 6 0x47626bcc4d9166135be086813a8edf14b43b74d6183ca413a69fc33124d1348e1c9925e9a0f4e949408cc3839a36340ff47738ee6396a64bc5631fb9324e300860301a1318e300908509563d9262fc3030622034262dcb4320462e5a62bc16914b530d62858e3c98570b246524027804e06ba607cd6f1fd12fb60eb850697cf4b748fa4be385c6330a5f0c1d323f929c64d183528f2b0c6c538401b80361e525efc01b1a0d2eee00d8eac976b006c7544b6d803635e2120c01b04811a5e00d86968d97006c365478980361e22442c01b11092d9600d8c9696c7006c69f4b5d803635825a2c01b1cf52d0600d8b648da3006c36848238036208a59dc01b22412cc600d921c8ebf006c3af430d80360c3237ec01b0df9052e00d814a9653006c6e541e9803607a2591c01b2691053e00d814e8963006c2584a9d80364faa547c01b23e12a2600d93e894ef006c8b64a71803639f2535c01b272129a600d920494b7006c9894a1b80364c3a3f7c01b26811fa600d930a8af3006c2bc47e380364d423f0c01b16451f6600d8d7c8ac3006c2b047d780364b5a11ec01b04791f3e00d8f1c8f93006c95f47bd803639323dcc01b24cd1ede00d91f88f67006c8fd47af803641423d5c01b20c91e9e00d8e5e8f47006c80047a180364012183c01b060d1e7e00d8f788f3b006c7b6479980363bb23c7c01b1e31034600d80d0805f006c017477b897230aa3bbc5e520511dd67d19031044a047c37191b51f6d1dc60348f828edf006c0518fb71fd24a249a081ae8edb42bc1f88d7e8ed7057c1448e0c8ed30a242e546bd84562db230bc5e501460b0a2bec44108cd11c608a8dfe881b182423344058b7a19fa1e1c3f50ae10e6600d855d08a23ca414e83991d5210346ee4399803611442ae8f29053a0cec1bb840d080a4fa21bbc01b26d605dc22885d31aca133468386fd0536173219dc01b26d605e47c984510ba60ddc5b285cd1e32133404a90e682ff0a5c8f08540828f051c1bb936a829312d474b41478bae114429f85cd0ac63c2a064cf93273a193429484510a7e3d3429140c780363aa49ab802e818b3ea48d885bf0f9902f6034865280d70ce4198813880d3006c69140678a523b0a032c01b046a499c2b48eac80b7176433f4027a5f206c2012c37702fd008e00d81372581006e034931f0676006c0118025027e1dac3cf806b004e2f8405e40278ed2006c0118025027e0d8c3cf833b00ce1dc4013814700ca10dc84b87cf00d24c7c02d831d019203142a38b4b0a921ebc29a87c90f321e82035c01b0f3e00941c28069263e0cec011813f02921fa2034c79f0ed20c7406480c700d601a45b18bba804f1e7c01290c700b6051c00d8027081e1da430b876a8677006c3b48023004a04fc1b18ed880b71da400d8023004a04fc1b1806900ca3bc2012c1470f3e009c00d833b04ea009489c840e804b0cec012805b028e1da43b5879f0a5a441423f90d8867700945da8ef2804b1da43cf806b00d20f1c012835506a24b7c73780bd817a05263eb9282817b1eac3d987e907261fba012c7690f9e019c3cf83c7028e0c740648065004a101c80d8ef30d7a1e7469687bc804b1da43cf83c7061e01a4032801b004a1f6202dc79f0ed20c3c03480650036009432b865504a2016c1e3828280b7006c32b879f0ed20c3c012865504a201a4032805b07760a0a02dc0bd0f3e1da418781470cf61dac0d8800f0caa195c1f8831d00ca016c0a4833b0f6e1dec3bb876d0eea3fd43b7433b949e2a3c1ab878e8293006c32b879f0ed20c3c012865504a21dac0c283af00d2019419d41478ed21dac0c2879f063a0ebc064806b00d20194011801b028e0d8c1e383bb04ea04fc21f84b9240214b49cc910507323f5423990d900b605241ab833b9512288c54e803716b905263b4879f028e0f1c1dd801b00460d8c09f806500d610fc18e92010ed64414239852d01923f5486c805b030a0ebc5478a5b21d628aa02dc06b00d2019c032805b14ee29a45268a75143629c4041849701ba00d40ac81b91b220b5c535414780d601a403387b916621f8419d814718222fd460b858902924c7c03580690f3e1da418e8f1a82931e7c3eb87e2828f01ac03287b90fc210fc25c87690afa01a41e18b4d168a2d1c59e858907b60e640328069167a01ac5a3876b030a1e7c3b4830f018e00941ab81470292105c5a187270e5a1b7c6ce8dd716820a7c7de836702c62ca21e1c06b00ca1e7c3dc87e1087e1da432b876b063a01a4033815507862e446588caf177e0f041e68f4500723ee49008b8f08e203544358cb287871f843b487b90afa0194035879f087e12e40ab8399028e195c3b5831d00ce0d5c1e18b392402185e1e6934287871e7c3dc87e10cae1dac3b4830f017a006c01283c10786303c84c8c7700720f6c2c484170e4e1cbc87186af18c6386c7de8b8721024d0c83043998f3e1da418e82f10f561e8c3d385b10c2d0cee3b4876b0f3e0c3c1d780c700d2019c032802506aa353c5f68c9116760a7c0ab8c9318ae0f040cb8c9906760e6461a47e18ed21ee43cf831d05e201ac032877b0eee1f848c1843e97771da43cf831d019234f2598c06900ca392a3dcc01b004604fc3b5879f0ed20c3c18e806900ca009414182511de62ed41e693248f331e7c03480670fae4e9a3b8c77b0fc2) (ReplayFast.packedGroup 6 0x3c6c1558bce9ec7275c85789ec9e374a0c44d893f1b07214c6c188a093bf3ed418d830904ee047c1128ffd13be173433a8f632405277e2988441095a03442a28f0f07e210fc25c92bd0a96271479d89de9e1f3c3c95e86cd09d24eec6354f0fa50613a42bb89cc9d8319a42d28507096a3a7a679c24b048a00ac09d424b86c6353c1a7833304960c749d2827f0bfe2e0a125cec10cae0d8c1aa834f0c96193c199824b19e601ec6a78f1b04fe3f9c2ec9161057e068469283cf1e1e388c0ed8e109e370d8c1a7864b1fce3b0432b83550c9e0ccc1258cf300f201ec6a7841f04fe1e1c78d826717060bb436085ca9e37193c32586511e353b067f38363069e092c32b83550c96193c1998cf31e3a353c184830f00f201ec199829f066a193c328841f201e3b027f3c363049601e478b4f1d88423f9a125c36327ee0d8c1258286978b15344fe424b86c60c241aa834f1a9e0ccc187829f04963c7409b900d1789403e5b2819308aa113c33a867d01a202a40fc92d903594036187831b0c96193c32884211e373c6c8e050078952406a78dcc9303f2401c283878f03aa3c6a803d2dd1c463c6e1e986750cee173c0d6844f0151384632586511c21092e1b18309178a353c1a782f10c9e10946079113087e179c25c8f1b0c2a092a78dc615124d092e4bf8955275a285211ccf1d0472092c78d444d8042193c3258651049e141c88685470a56113490950058f0e374c17685d09ee714d45a54ea3889e3c1a635c89f13c625d43ef894a978b0d3c141833304cd26d66ab8ded079d26ce4d983a713692f0e01c888e961f3a8c9888150961b060c7b94867961e219c5e28fcf06c205545868bc2975f31ac0ac8157175d40062b18bc89fff19a42b188af0b4d35e62e9862e979345ac6bc802e978b3ffc0aa800d17920a945e24fff97022ffc1528c088fff1ff47c787fe964f4c745934ff5900244ca6e9cffb0b9e19d46e986c09fe30a146c48b831fd9114e22980d09fdb23041e74fe784e239ba7efc5d922c12e6ea168e3501aa2e6a7edcfdb0b0e162467d4fdb9962161465d4fd9969e4d1c5c84f0f84ca3c3c0688ded0d813c3e64982651eca115406841938326172a6a6c2e9053d320e6278d3d032615a46a64c4f80d2172a5d0c0551dc12d5e6418c4f17423c3c5ab4fd799222e3c1538ca4982b33bc60a8357196d3f46015802102753c5e78b83548df3195c08f83490df13f3e01a80330019330e06e81f6902b0f5c66183d0875b1ca41d6881507ad3f364318a0103ce229a6f6c0cf1bd93ea607c84d09eab0d3c1a880530409303e7d4835492bf41ac335492f9c9e257c6ad4637925e19aa273c63709cd050e7aa81428d971f84365802e905f0e9c41746cb82da2f84365483f981e1b8a3fdc2cd269d1b663fd86d9107d264e21e8d88908f394c31745618bb648c42b047f78fee211c8a5899286bf197c1af45978c8e165a6fbc0e71bed0e46249839083eb03940fa400581ba0012012c1d300493e7e2958f9e9bd30b846f44e498a523922719c0f91c651d2e3a585ca8a0b02642824fcb80ba3f427e0c03320193eee17794009f5b0424a014b49859e2d225b2c4d716c93eae01c886a9127038ca21425b8376096a1c8c1bb072110a60e0842890ff17649f241f5837607d211ec23d1e391fde43f87f703da224a7d4c0551e2d3e1e0b687b89ef745c48c94f79909e320271ec1ff01e203e471e82849edb027c02c4f6b92d64aac1c793fd27f22462754c40108121d7a49cc4d7166121de2a9864f24c615ca272c3a70cd618cc32f88211272139443b4979a27610fa4b9c9790b5a25ca37cd1af0ca505ae05f816a8ab727d412383530df2156c32a8ea904c635f2508ca0b0b5a28427b1c1db0e5127d63278333066a1ebc91a490785723eea429c90710a52276696881c913722742d7889a8df3092437c48a193ea16b44fd489d914216b444e493f8b621c8e2d7893e8033006439183fc929f25242d6894e9eb710943348e9925ba141a470c66f0cb6197c43b8939233623827abc1d31d5507761d2820103b93d362d688b49e9744cc698816905360342621c65f0cba251a5e5cc4319d62d0c6778c6d1796142c5ad4f47886647ba59bc109166d3d060bb8f3f0a4619449754f3f82ee1492494c7490b6522d645a89289e6f0d946c449358cde24be319865f0cba24d44979043128d397e18e8287050a444417682eb1cbd050e0a183509e4f3c7412282351e353c9664a84d7212a45ba78ec34f06aa04dc3e44f1b80461f241a845ff863a1a2c8dd83d7039a0eb42ff826526c24c1a78cc0c1017e030c0fd83ad0619205606081fe8feb1fd440a468189421a02538c33314e13bce1c2903c9de3109421f4ea98cd248524a6cea9057d24fe6968946924f4a2c337491d81de46b240cc927127e253440c93f912393bb609e800c9dc34a8409d4ed98136121a756c04f00a606c2442c5e31109212606080cf09a11fe63fc81e503d62122754d1ad058139f6189910e9cf70c4c14b905282d707e4295816b20bd325626b8c949cbf1a2c36086269ca7131c26780d09c7b38f43144e4d8c5a10fa71ec90d0b29165e32685970a0d372e33e86770c4d1bae37582ae9b3b076c0684181821a06026c8c4b505c603426c6c2f71c2926c61b192df066226c411a82451aff195c2b18d7d9046)) (q (ReplayFast.packedGroup 6 0x19f4360920324260c6c0fc8b6503050f3e20f83ce875b192c20f864f0ca2226c6b48ded0daa39bc7758ded177a313c895867517da0eb236acdb905d61b5244dc93f083e0f3c44d493f86123fb244dc29f032619d436092030636355c74d86230a0d0f3e2d3908504d209b43c39005079e13941f28fa9087d18de4f889bf141a47444ed44e5889e3ca2229c9f313fd01961b1806523763e340e6831d0d16092c1a58245046a195c411845303463eba229c1ff118238f403d8d8885cf15a42e840c79e7627ba032c24b046a0b9c011824510460194063845923b5031e17380650496114c1a58235004624fc63c836309ca15a420f8973049e115444d87ce80cb0b9c31b824b0a5604d41a58245046a195c03284f3018d18de1258245047e08d41738023026a24fc229834b048e0d8c32b863716ae35a46f68eeb0ad2172c2e886751b0a2d325abc8230d820f3c0ef80bd0c8e2d342e485cf05d2374a5a6c441089e2d344ff89d713da459c50a4b4d93e64934505c9bf1356459c4d449f3938a26b44fb83c313f926d6127897388760a123ccc959126e24ec8b389428c6f092c122823510460b9c09a80690f32107c49f8453023e091c11f836312e637b46b48eeb17063f7431b89af139233fc7ed8a0292e70f3c0fd841f023e25cc21d8b23200a0a124b9c3ef08aa113c268843f04da18dc4d789c919fe253c4b98a0314160e4c9c649b1846a091432b9000913701ec142472380f6324c7a345978e46236a272cff5079d0f5e1eb84e526d627cc4f888a710c64c344ed44e5936a284c50689db078626fa1ebc87726d62782173c4e504960914229813b021a44cc1c2834b07020b9c1448b57047e0d8c4d88235023e091c1128ff100f61bdc21e80d103fe0f5c33b9057169a26bc5c3889b0d9a2f3c4da85969137226c4e48b76970f115c7ae4b7799f2214c4508c4903ce11945c34b4d823e08949418bcf10ee26d439149f3a2ae228c42d89d3261a27a24f0ca0f13da285443789fe936b455c40a4877937a28245078b7713ad20564dc82ad11451c8e4538fcd20de26fa2cbc9bd1ec628242bbc3f513ad13962298363102a092c12382350cee0d2c7aa8245027619d44da8823047e089432b85770b2e4e5429884f31dc224fc7f8807b03fe0f3c1c284e50e4635d436647239136360c834872289cb091c43b84e5141a4654343493f849608d4122889f8cae0d2c8004597904626d440a86750cee04ec2bb802b0a8e165c03d86f7087a10d421d81ff0916141c1e7845b0cd23bac6b485cc8b2f3fc41428597179115de01580cb017e363c0ba8ffb0aee444433484250a0e3a6c0ed83ce8aef0a1421e84350876122c760845b0c0a1732229c24b069608d4123824506c609dc184831b04d2227c3cc85770fb2034422a813500d2195c20f88231c2e114c32983ef07e204d43ec8151023e195c2798437096e179c49f85bd2096059c4ef89c90d9a2cdc2d5885513ee3dcc4f149c98b6216bc4e48e0f13c1277e67c86cd10be27b47b989fe927f047c1c08d31032e0e1449f47d982d22d5a2bbc24b113e1e6418d83090aee114e64a84530fb115de1258245047e091c11a8309113e04d47fe82690f32385c411841f06c60c6c13b811f0aee277c0668ded03062d344838c172406077c034900f07de0fc44f986cd19e62f142d58beb13ed2f164f489fd0a6a2f12679c9ed1f4227fa4f9ccf90b6216bc50389e11f4227ca4efce171a7a277a641c9e91c1e274a63bc653257613cc7ed8b3793d2216c7b989fc93bf01a459b4577849609a444f87991c2e091411a8823083e0d8c7fe813506360c2413b834b048e08fc112865713be03340c18b4d00d215dc3294c178cee0f340d645778c8e320c807906107de4a0c0ef83f10aee27dc5068beb9f42278a5ddcb7713792d3620087bd087d277e125836304d2385c20f8ffd06360c2411f82450cae34f44ef8b4d0a0e191c59b4b4d89e615a43294b37a01e17424efc569257526ce5a68c7702ae305a44fc9df09e2092c67987b9021a0c2418d89df084603445ab8425046a091412382f1069608fc112865709ee2cdc5dd9013136626bc6f38f0f0e4623445f5889e9e1f16ac2d888a317d623526f3d2bd114a2fac46b4cff99f20fd44e549b38496091c67f8877136613945ba89f699ff091c43b8c6b94120e9c5054b57874244ca59bc22516ae31ac67f8723166d33fe2d585b11146284c4a889e90fbe25ea635c9271fcd2d5e45785530ae6139459bcc6b1419277e1258cf30f7204340888363047e091c6d6826906360c2413b811f1d82277c323865909e62cdc1f884370c5a404c5ab91330bae0e141e087cf089617242f3893f927e059c5bc86cc927f059c49f8cf989d2272a5abc2251e1d2cde125830904d20d8c11f824719e61ee46d681111d8204346f3831b04ee0d2c11283af087e12e47da8f1b06ce0e048998289070a0f041d0814f16521ef467c8bcf166e1b344d782ad1132479c4484b37966e2d5c42a883d07ea210267cd283113624fc624c853231e228259bcb4b189233e467f8fd9166e305a78dcffd1e353f9e45289d713da4c3442f4fb5821a3a64809845709a13c6e0c985d71a6a134425485d093bf092c184826906c608fc1238cf30f7236b40888ec1021a0c6c178834b044a141c2988e9b13be0e048998289070a) (q (ReplayFast.packedGroup 6 0x2b625785e70b8a0fac29883e5088239bc21f845926063c741368649018e1b3441c880910c20bdc05640c7874a1b340638ced0d9e12dc79d89f08d9f19bc945865f0b622062063c8bb16fa3dac2d880c68d9b1a2485c8b7c87d7181406584591c01056e32580a51e4e0fac010806502b63e9412f85070ffe1b3c1a5935482b7192c19280a51e4e0f941f580210056110403285071e4a05143ff8151017e02a4367811f087e01b40ad84470d9a1c047c78bb710411c06420884522ce218a366c8171a5a2132324c3a5077e22b46898d111a1644245cf45ff89d227142ff89c10a6a276a2ffc98d23a6276a25bc9c513ae12ec4d4441d87d210745d543d7972e2d0c64c8ce919d600f4991436389d20b421aac9cb13ad0c269418b7c85a325ac955838b071e2462156c2870c920a0a0f8c02b0ac611645da8a3b0cfa27ba0bac5d71e5235342e44173a0d24a2c3354143913a41a493c412990be4e2c42d411186121b32056c447076620e2052c355048a08fc11a822500ca195c056833125be28446b781b306fa0e0414480a520020e145bb885b100e1de441b88630ffa21343be8661055a44fc1558b490d090296056833106aa091496f8d6f06fa0e14052838100ca284497586c1046a195c8008c79048a04ec0888d6f00ca04a413b843d086a18a428385e70cb219bc34281428253032c6c4806504020a2411f8225257a050c09484310c3e13247ec881511a9050e4d38a011ae2229a094c0cb1b120bc45a585d300ca04a4312867702ea0ecc95141298bce171474c8b78815b02941aa8245047e01940b9812903e202b403d827705a210f437e8628815b01941aa823f048e091409481f102e60294168814307ae14c41b180ad06a10d8e09d8fd106c50f5e5bb881f106e427c43143638ba60d8c1428d890f0e033c98282ed0992372c80185cc86c70c2c18f8b451ca61bf421184b7087e112c74842d185a207746b783510ca2192c3e4841f0a0d0b46223853116ee35d443141f1a5ba02b47aa412980ca0e94052820106aa08fc1238173025208d4122836304ee07c4136807b087a18a440783510276043437e806502520e9421a8cf103ba14c495e938d161d07c61b1826d0dee448c6d68f2b103a13e406581b3087a0a7c0f88b93198a32b46788cef271a124c168436396723d541a592ac82e702941aa823f046a30c414f87871ffa032c9828723050902961aa8245048e08fc1128065014a0cc496f8a110d8204ec06580cd02e64bac394811106fa0e041c2828906c627cc30283d7103610d421d85070c8e254c4188b77177a216a1ebc225040210f421a83d7257a1b342ff87f71cc607949da45ff98d2255482789a487af141c32c866b07ad0d8e052833113620d520f2c1e703ca2652052c355048e0194052877706c617fc380885b10a716ac42f47018b62214a056c201069624fc056436386c60d540528563048a195c3348ee106a2091411f806504020cd41a58e11127e2c8405640779a2232045aa8c1f01ba01dc00286a51a261c9421b91311a150d8e21280a506aa091411f806504024b747aa834b1cde1e1c1b180ac814b0d5411f8065048e091411a80a504ee227c1d28201087a10d4380812919e233b4407835110464af43668d750a62141c32c86850c1225fc4d28e63229d203e1a58c0c8253203c5be8b831ed604a44af470184da1bdc1d2820125ba448c27a881d0e0206cc0f88cad19d233546788c6d19de124c86f489f86aa09b432b84351cde3ffa052c065074a0d54123823f040202944f9881d13662e0c59c40a586aa08fc03283a5048a08d41008425113e0d4458b833523824b7479581510f92180405f893f014a1344380843f07ca2f2a4a9c3d7074e2d5a1ebc3d7179d1dde2238b868e0308044a9880e86ab0d541a78a71181e3c5c327804d00f22f14380828705060c0c13382870622353c3bb8065088e0a841d28425222610fc25484d108ba316a3bbc11f00ca1a3491a828706220bc46a78425222610fc2f384a9097213443bb8529182e18547f34c17874a305c5c38bed0402362c7bc4c1791763dac4af8bed8b62249a5f5d15719052e1e1d28201170d2f1603c864f00ca0a1c14182df04ce1094889825f087d2ef643190d310bd2e1e3fb8c6c970b333467082a5173d2e0e45d8f4d16f92dde7c78b579a5a2082056c3a5088e02b25a6c84d03d620da587ca1312a2427c4d04a1186624b7c503cd6f1f6120766d681509037207440d9157104127ce06587291b111ffe0e58b0e815b02b45c287fe93df173c739829e927f0cc43e4871906c5226e06183231b1120d661885630bf24a32419c31f1b111fe62e98dc50b911ca606580bf064505f60be8fb08d834b74711837c8bff0e9410084471902213c41a91570ff220ca1e7cc670c1e31f21d6c845108221548e8883c86c7193c27287c8861328442d785b1140d092e14f819280cb0d8c125823f048a01941a892df0f920cd4184831d1f1a46ec68381f903f637b40a885ff0962397c314843908661132184c36300ca0d4419a824b047e09143e4864b0ca24b7c11a841f075a0c246f686d5079e1ca40a8897308990f3e325865103b62fb2184c363049608d411f824500ca0d4496f87c9066a0eb4325841f0c9e0f3c327889b0196033c18481510d8211343eb8baa91370a7c27281930cea) (ReplayFast.packedGroup 6 0x324c077847b16fa42e40ad884f0a9911ee10083a504961b3442741f19d5211ec21f41dd90f620b43c18962833b05f405281810bce18040ce8065074a158c2c1802d0cd210942b385a704d609cc0ee83f1086e07c4168cb7d24220b420f8c2010496213c7c78685241e15920eec4250cae10fc73684d100b202fc80083350f9205440f88d591c210676052802d02fa158c33484250ace169c0ba826b04e60674204843f08e601620cec657127e40020c0c56324350296052817d82fa0604131802d026e0d246bf4181805a0d2432b8ffe82fb00b40be8079033905f631b84b900ca05f401683490ac6195c33484252226194c8428ee10bce180c26b84ef09d600c4026818103ba1ef49cd84b68c6f158c32b8ef10cd22e822b2c4d913b505f60be8055005a06761a485630cae06722add2e10aa313a426cc88b126e26346b0884087d74a1c7a1417d87ce00b41a4834d00ca3bc41f5828104c610941a484b90d1a158c32b86692002444c8b58653210a00c402685e709ae05f405f84d11d8611bc25bc4b709b23e3c4278bed0aa227e225bc201096e213c1d384d98df20ab203bc07716aa055c60f44b7966a2e2c6468c8901aa21aa229c5d927c5107e4988983071e26fa202c3350666193c0ba8451004d0fae07d8f4324420c8a1d6c8d107d60eb21a3c235048a0d1c80043eb9336252c1c78a0c87cf0cc42b1823f221e3e0c14b831122e2324a1ebc26f28d10eb65048ff31335029632b8331014a04721b1c8632416207a1a8cb4d0ff90b0e5d78b271639009e0568051004d092e5978c7d18b24ad463d41a7876a15344ca419d934635f20c1cbd518fe313445b8b52825304a440f8863071e20da063c85b0bd2218a056c335004e24fc90980a9017e060a052c235048a4002016c02d1a9e08d419880a51e4e4b7c36087e70ad202b488a80c70ba617241228135189e11543738c7902ce371c1f48289023e091c112806524b23d2c05487ab1f7e06b46e582f104ee0674125885d034e218c2d6885684973f644f58e0f13a906760ce81a7108634b41558806834f4a0c125419d9fb23e3c59b416782e214ac26e84590a49031e32b802d06620294793856909b2194c32c80ad222a019469f8d4f0dce091c96f811f02ce0e140638111250618da063cf8f018d059e01683310cae02947938569115e1364329865900ca1a3405691151a7e353c11a86e718f2091c96f86c1023e0df41bd819d032e19fc2df81a707de09dc1f8843702ce04441614167915e194c2798167115e194c27989df139231da173c0cf23190b0e3358636818f0fac22940ad805a0cc405280ad25be01942fc85fd018e1bf40b483810b8a4bac2f38f270ad21b0408f841f09b2093c28383f10cb219bc27482ad931a276c8bd8936849726cc1d640c780f620ca056c0a5005a4b7c19880650cae1a3406380ad0662195c79385691a9e091411a8bc8818f0df41bd819d080902b677582ef231900b60528f27015a02940639259004200ac0168065222a174c2b485c9189e116412587e7047e0c4c1498c2504ce09fa125c0a9053e4b940658dcb0495031e0569115083e0084056802b0ad2031c2e485d905ce1e1c016829f019619f403280a5018202a412584dd07de4b944b9424b830647da0d3c5691369031e05283e5058602b41b180650d1a1164220802d074a092c11f904d0bb2031c156811f2052349421e81a707ce4a0c08889c91142272c8b38fdb13cd092e05283e5058602b41b1845508b211042b4802b005a01941eb843f260612dc08f80270cfa092c0658151089a0d4225bc3a5126a0f9e5be84530f32282c1f381110cc60fae5f591e713d90f9e5cf8d1308ca342a1ebc45508b215a4015802d1c062124268824b017e03e458643638ad2444a056c0a5015a3c9a161c24716e502b620f80ac82e713a483184e2815b0294056817305850d3e5e38bd117822c649658bd285870b0c9448f270ad20c2638c84e4858710047934173814a02b42278f2682b725c44cb83871289050e06080c30c0902b603283a5015a0294793802d02861f9c11f904d0ca2193c08f83ef07e210ec1568287262a160c34685d9018e0acc1b183d6828713640568143005a056c1f387f882b715a41f74143815a01940a18569049e10ec5f1889b0c09050e010802b00ca0e9405680a50cae160c2b2855b1c2e13641278b310cd2099421d8e410cfa056c112834b245e2f9c0af85070a620754700850902e609b45898143105a20dc73f886284db307480f8c1a82e72df445d86cf02e5056e010802b00ca0e9414382bb0e5235140a883d7088e2df436789b2815b02b405285c512ee413411f80650b8a1a342ec80c78586069c81440ad8cae029479380ad20f60d3c12380650cd200b42e283e507b213cc27d8459018e17f4133815b04be264a0adc43f00f64c0c13b860708820e9437e81b302b62e0c95e8799182a2254031849d08261cb46ed87490b6a16246558cbd1d4e329a0adc3a5123e34446858d13173e2e1488440c78bce11640638b8316f20442063c3a5123e33c2056c0a51e4e0084032815b221a02b421e8fa51c66097c143834b035102b60ad910d014a3c9c1f2806513ea02b421f807b260617e4063852b192a47da063d10d0bce38040e781a9023e031c5c18b79257a26fc4ed919d1419031e1d2830919e1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x198c1da8685076607b40f781e326de0b3c3be877901760d747d68ef4826b35cc41640a59256269c4b1866323ce2644343852b0a621dca03bc065005a0e940138607023a2df403b81dd02520cb41b58289186202942aa866506b604d41da83b3109e038c6f58685026f161c2b941358402269c0ad86850b0e3202094c92b103e35cc4a1411d80f24af208dc1e502b607b444b40ad89ae4f72052c85b02fa284a048d2bd004e20d4016c1830662009c052802d048e1582016c0a5015a02442b48065004e34fc1988235023600b42f385fd055a3dec2e28135023e0474112923707e204a209ace0f09d20fd44d5402d804e02442b485d324b200b42e44091814a02440ce402d814a009c2e9802d00ca04d408e819d048a09d401584550152372c6278f4b1f7e06ba09ac065014a34fc01385d3023e04d409b8091189e02a422a829b01a23d2c0b483850f5606b46e582f102e6383c1d9899082e70ecc4c6411b93ee21544a58a0d249e266a056c331004e019405685fd1ef60a742e280270ba60194264852d282e102420080910d9502b61988065222a14b4048811d1f0e47fa052cf11034e0474056822500ca02940cf40ad805a019401385d3034e047413a8245044a02b419885fd1ef6170c2e2829d0bce195c2648ec70cee13fc47d83f1080202fc94387b91f622a2408d86530cb219bc156817322fd069e08f8065015a179c11a82ad034e00b411a8065069a047c01380ad066217f47bd85c5014a34942e986570992088c30e91e300ce120c1f885fe846b029495e4223850218bc37b93f4815b3c440528065005a009c056822504ea18a4264819fa57a159403b819f03e30fd40b940ad805a009c056843d227902b608e811f00ca009c92c80a50662195c5388c7905020c2c8f18f7b015a4af42b281a780ee067c1fa85510b2d067e20f819e815b047c2e984c90c4a19dc05688fb24c2171c1f880551dc21964337855a833f26b44438d711305056e41b81e5110504a60b990af13c5029601380798bf20602013cf11004d010681584511755009e020802700ca01e411f85d9014a04a40ad8981134e469c4ac415b96fa17648ab89a512aa469c4bf41298bb226844a891a712f5029601392bc80f30104013806500f22df47fb8b7d075a04a4330868522ae235c4d2895512fe4c6c78685871f6501e60138065239e067c0524041804e069c03c81111426276c50685550ae601047814079830601940d38027075a01e409485ab10be26944aa904f03da27fa094c9a1141e254493d88d481230cc40168065069a04dc09a802300d2024203cc065005a060c0d383ad066201e4013822300820474112827902520b0c0ef8fb31342413c4a8404180ca060c02081a7075a009c32b811f03e2056a111c8c913ae24dc93d898c83e31a349a141a7804e473c052818300ca009c0cfc3a7033e16c40d3419f833e16bc0d3cd2d129d067e4678a03133249ec4a3419d823a091411a833100ca1ee43f0816d250e3ec405482d883070cc4032823f052e443c1818f7a8123088c14e82611ef50106032802d066201e40138041023a09e4048417d9342228c6b08950814b0444336409184024af409482c302220eb404885ab13fa268445191ab12a102464d289551cc6413a03cd2dd1e7101060138331134631e4360806500f20444941804111b6285492489a680f3195c032868d023e0cc401392bd09b20eb403c83eb0e520df4401806702fa029203cc065005a195c3468027023e4af41d684d90662268c63c834d050201e46b7837d070a0244033815b02fb26bc1fa855082b7056c5dd8a0e82b7056c39a83f509ce41120adc9a10786260a056c4511aca3d0402a8a06814b21dc274912707ea17a44619227130502465f589e080ef1fdc4a58a0d209e266a020c201109e31844ac4027804e0f9c032804111762df402ccbed0ce10106016815b02fa009c11f83530122179c03283e7074a194432580590bb2318c19285630b06195c19e84250b4e1a34129826f04e640a484d825d034a067c04b84d1049601040a284f5030601dc3f6836303da0d644a14077814a19c2020c425064a0e942c18e1100ee14c4052836300821a2450a40a59f1e482440c85b112ad024619a83330c9608fc2b185a3184a09bc017809d04b9016611f85630a5a1b8c30b80a31d5209bca348f58804f00b432b8347004d01061e780590339009e0be8353005a009c13984351cdd009e0be815b06a6192c2b180a503e2160c032802d004e1f242108c250b4e4214301826f0f0e010202cc3cf0c1e2c52020c3530f920f6419a864b064a061419e805907e210dc1f285cf0cfa484c0568be702be14245b28f250a6201040ef80eb012101061d282d1049609b40db834f02a6040487b86d30db6367c397812f082e010464e4059887e134405f81510899009e052815b02fa0d4c199802d0302180c14f86010042192c192856303e201942c184250b4e09bc02c843700a2009c2958f251d8a06c45f3853102be077c048c091115a219c2234091834e3e3c1da836d12c9016602c843f01221342013c335004e116c40541f186a60cd4199852d0612101401780791ed906763c08b5082b706042f3819d0bb208fc0be83530c96194403283e70ac6160c01684250b4e1a3413782732052097422985c503e214bc7ad85310a8a) (ReplayFast.packedGroup 6 0x44b4178827702fa1e840d4811f021609d43b083b30ace2d2c3f68f8f1f12263a2b3c8131a5a20da27ecddd00ae176c32a85a91d5602fc0e6927089a7189431486770d1605f40d68407839a2e52052c5d30b8a02921ccc213053e3ff42fe82998ba6189a04dc213004e0942020c04112aa026c1cc84071295026e04d804112aa0a6422884071296159c78385770052135c2bc4407813622cc020895508a237644a885550dce15d41f884c91ac9026e020809b12a90a660c2804112aa1c14459802711be250c0a489210652114402089551bb225445f4894b0aaa256433086e7209215d426983f119f9010620382991166252c37389590df201041f884d70aea3e4c3188f9a8533256437c8607080e1c6c43a894b08a2175c27e84b90bee254473984d7254e1ef2020c607080e1c6c43a84512512052482e8099013e359426b92a70082158c14c440788a2101a38dc95512b2252c228818509ae4dac7c9871b0a620fc438f8571051238244a88563017219a43918297053a0de40bc91f31166195c3738937280e237c9b1902e8e474dac0af89211c9215e4706801d0ebe237a38fcf290ac642844a8471ba6d63e4c0ea853108a2175c6d58d6520ba03bc0688e7312a242844ac47199f2e193c2a0436d8c720db45b5470590ea028c013831311be1b8c6cd82251be22482241c5df062e0b0471291550b9a11cc48e4407880e2dcc2ae8bb120b617845d58f070fb6030c26184210906013c87246e784561b9a380d1b905551be62f385e9111a2542373c02711bd1b3e2328d430b251b3606c8e928d97123c22f8e1e8d8300d45c4469781ce364c72282a108ba4c0a340c3751fa519ae6df8725093a471487942bd857a060a237c46f251d19265dc8b3302aa2f9231bc05d00c62d1a30ec4a90c09180e9e088068bff00a400e82508beb32c424e8cb68b5f180499345a389522eaa265c4cb1fd102ae403883d027a3a040558eb10ff9165e72985608af314a42288a3a8aef170c2e292c48ae713543b645678aba1c7a2a5c5350a95159625587888ac3174c37e86248ab7274c09688a2883b15a40b6806904820274381412790d2049c40343ef919a201c0f3886882df175c20e844f07dd01060b780408aa3244c2d5890e8137026c033452f937e0fd44ed45158cee0f4a283c05304a114162f38f648123174c048411d8b8a18a202cc11d00b113fe296809f22bd132e051852d1f6e132c0d64295852a185a275c25104263b92273cc930301139616d85f4896f05b41c0416f80d205bc9b54427889e00ba10bc217005d0d4e70c8e1a869f05b46274149896e19340a44239a512113c11c416b8ce216b42d8834702d6016498c84270bf21bf40fc934d07423e3c1a9885d13aa323c4be416b89ca19c42d685b1068e016434585d3063a3e746bc85fd069e394c0b58f8f06a621744ea902113d513968db805889b341b42b944218bae112c25494168083175c020441d8842107207ec07b01f9132e08692d084bb09746cd419d9926067225bc45123b503f604c831b099603f20cec5d71fba172414d819c829314b4228871f273a05c47a081488533175c7018f2902ea172414c84a91926181223dd2910f9d11566ad8d5f1c09100e20187e088a74b740a8833906f9113671191170355109e2ef8f19052e4a420b0c1612049105e14b8409082e0f9a20fc22b0555105e19a840b86720902204c297221e1c0c19a80a10f6e29a4173826c879f0c9411283ce8137114429485d709ae40ac6cc8f9303aa1024243809b01a21bf474144098bae186c7418bde880b0a5c7bd4403853a29a2033c5e50a52114403386430c82147c7bb871f03aa17f437e8bdf1db10326228854102fe193406443eb852e3dfc6dd8fc70f9d0f9e14b8df50c063dea1ecc5f926310f3e7bf8d7b221d0f0e47393a111790eb628489b686db0a24952436b870a479a1b1c555045615ca1a9c027122a24441a7c5d320750d1e01388e08677009c8a143358ad2139210ec02704390cce0138edc86130b6c34042d981ca1c6a0a3c52d0a09032619d814701910b460618696858706d438242ad81be1452136c0ed153909862ec910f0e06458c04e825d0f9e36ec327806902da3e5a12ec29702fe0dfc97984af18ad094e2ec82971f0645c4649819284971a2c7d74247a7de41ea122c16d0af108fe2f387d0846b2f240178651084e141a111c40b08061f820f7c2970e9507b616683b110e5079643f80510e05078e0ea80d083bb19a453b41a7810e23220cfc0bf2471067622580d0830721e4909417d809e241a0b9c64d0b91056e7299154826f27141fa89ac826b0bc48cf40c7818e217a094c577137902ee3c08b1a814b34d431240918dfa172a03bc02f08b22d02032c3db178500b64a485af128d009e7888065005a009c052802700ee25dc1448065005a024405d896f1286349c4ca40bb8122009c03b89770512019401680bb1f1e25c469389448177265c4ae929b124902460168091004e01dc4bb828900ca04a405d89811a4e256205dc1351ae602ec40f41299256269c94d8962812301940488f8f1a5a35cc41040919f1e024203bc065005a009c03b80a5823a2df2048cd2d125901de0488065005a01dc0138835014a28044b78943132a27dc4fe88cd0aaa198c342931b1e1a04da052c0a5025204d493580bb865a)) (q (ReplayFast.packedGroup 6 0xe463808cb50926034c1c88cb307be1184734439199761c8c65480f718ba018c3808cb50ee614f46d3873d0e721dd43a285f1072114f63918ca901ee31740dd8701196a124c06980c30bd617b43678caf0eea1cf43a384bd0a7a117428486e48eeb376ca15477398ba32ec03e8701196a0b643048cb88e4701f40318701196a124c06980bf059e37dc39c87571b2e0714217cc3725b62fd2012c0ed01d20a12001ccb700060094659842f171e03b4391442f996e000c0128cb3085e2cf4079872399520b3c1648723197510be3808cb509261dcc65480f7085d1dce3af873d0ed71aa470d442f804a32cc05a8701196a124c069842f0d4a1abc3a287431cb910be036842e804b1c0465a84930ed61cf439d86a90e661acc0128ca901da03dc0798b8f167a10be3b98f20804b1c0465a82cd059232b46528775171e00946578e1b085e2cf2012d1191dfe14242858185004a30da3bac0e901d62cf462e8ed51a022e447118bbe8ed71c0465a80d3097a11845c780ed0ed632a2001c701196a32dc249874b171e03a407680eb19521dac59e8c5d0e0232d406980030ee713e45c8400380ba1cf439c86a904b6000c038475f8e021dac65a474b8e0232d465b849301a601f43af8bf500be07143a5475f8e0232d465b849301a6030c060875f18ba03c4a108b3d195200cc03986af0e861dae7448cb88ed32cf40198701196a124c9e4475f996e06ec03e8701196a124c069875f0e971d5c86b87390a1212f422e84610e951d7e02e807b16791cd65df873519651d2e4db8cb28e6b06140c48c37021a43f2391c5c519491c0607d92fa8c7713d45c84615837606dc65b855b89ea2fd21dccc5d167a2e440ac8da9177d0e7e532867e865b1dac0d7429182e20a5c31d4183870e0e7a09ac1eb077204d470e415b804e243c2ad832d12f618540ad89a10306283c46a82f705222814013890f250a107c1d98289070a472a31dcebf0f99185639a86151372060c50789fd065a25ec31d8541083a1c6231dc4410eb1185689382918306283c0ad89fd065a25ec4d087bb11aa0bdc14893270bce18ec4dc84bb0c2918ee0c1815b0d1a35aa148c289065a25ec0ad89a10306283c3dd88d505ee15742ea870083071c8c3a588d50306012c89c875f1409060e3a588d5142627f40c189e90a6a174c3b08a0504560a442f385cd067e110431d476197d24b52148c22b1a521a0a0c1c33d065a25ec0ad81710306235475f829083070cb44bd814902e214ac150875f140a44e4112879103051d2e196897b1cfa08947d189508e6b1c8c0ad89a10eea2542182c30507690cb61968a1288ab37c411283b31df60bc4144936c873f46243c98fb6865b1c8c6f8815b13420e2c77d8225065a0bc414482a31d922352196c15b1c2a2682182c1df08a90a46487852b02b6284c4d08e5b1f02057c727897a82b70a44196897b060a0e7c1d0874b02b60c144a88a130cc63bca1a1c3170dfe4c6425487cf01de366a182c74b05224c64182874b05220c5c345832d12f60a5c2fe87e2860b0a4437f874a85230cb44bd874b06860a447bf829725e605fc19a837f095e34f45ae42918e960cb44bd83430522176414b92f302fe12bc0a18d3d12990a461a1832d12f61d2c39a8291060a0dfc3b081990df51d8650783430e961cd418289fd065a25ec1489053137212ec1bf817113d2033c06084d10196009c1ea8a130a8e19d429a82c103362f6c9d789d28e6b0d0c196897b0e9617647bf82970c9e064a1a1c32d12f60e7c3a585d9052e064c3278381083a2544013890f114640cc42d407782f201da196c9d30e46284c19e93af12a20cb43a583430e6a4a6a2adc55b2062254211fc53522ce08fc341475fa36625423a5c8d5004e243c4a8874b004e243c2f989508e9b179c3b4929a8e9746cc5024735851208941878ec88e47009c487471fa31206aa38dcb7d0e0b016445d46f985da189669281928bef199433089588bc721d409689368b1b089492d45518a364d7a272c55112110d962d6816b133e13941da407582d60d92003c49f0b1a01d48448017000e4f5420d45979a962d7a2bfd4090e4d15e630484be8aef335c4358cd88acf049c45544fd83f60342269c04b25dd0a66345829887d7439c6ac41ef8aba15fc14b8f830a823a8c53487b727be0fac1f341e58bc615743dd829716e607bc29f81e48753089489c4371820243c21b7cb7111650c367e780708447018c04184971bbd06c62d583fa814b06c40d6810d26e5012e02585dd099213fc5f4809a8097088c04d8053009e0dbc109829b0096174c34580a503523ef40b4830d1ca617ec31240a58d1607e40fd85968097088c04d8053009e0dbc14d804b00ae02943398677075221e40e483791ca62e5426940a58446026c029804f06de3e7c01080a51bb24af41b844d3887e18a42e188ae86e30dc41ccc02706c90dc6111809b00a6013c1b7829b1f3e012c010822505120dc40ef929f08b637646c482f105560ee445f43718ba60ea40d481691ca6211c18f856086df0e6433b82230136014c43c815f0d16013c1d481df0512134c1b8836f11763fe403c88b486e30dbc1b8832d0e99134e26980791269134e4b18981209e2482111cddd086e377410984d304463ff42bb862889a7176c1098ddd0f5e0e147de84d30bf613f433b852b0c5e) (ReplayFast.packedGroup 6 0x10d465a8cb9196217d4031854901ca061c0da807f266e1c9c3958ddb0dbe1bbc39e8ddf1d4207d4744932081a7019459e80b5804e042c9b9406583be01b45c884f900c901ae013813c80cb01b40ef863b0bea32c40ac8bbf1722042c06e802725a232bc01c8f6f1e25009603e829f0b8a0a8465d808905b6378a001c3db27e6104a000c0bf004a00045c780e9077200045c780e9167a01740768ca900ca32dc0128c5d03761c0465a854900d6124c00180d3017e046465280b5054238c40f686a50d561abc65686ef0e861a040fb8da7186e0bd46cb411980ba06ec2498e930d5238c205ac001171e03a459e805d01da32a40328cb7004a31740dd8701196a152424980030c9e192c32880d301822ac410f829f1d6e0dcc61b8cad00fe0ec46d7400180ca32dc0128c5d0e0232d42a4849301a601f405a84bd0e761ce439f86b30dde04640fa808b000200f4019825b19222cf413b8ca905e6023a08cc119177e009462e806b017e06140c4828c816b1c0465a8465016a32ba08cc701196a019465b802518ba152424980d3007606342f58caf016a497404540b580d61c0465a80c308ba11843728cb2804b019465b8003018602fc060879f01ee2e3c65480b5177e0094370811905420a941ba8ca5186e070410f829f0316040c76f4119804a1ad405f80c101861e7c5c780f1167a00cc0358701196a034c7a78d03011a32bc659845d0dc9009605a8bbf017e0304061879f171e03c459e8065196e376c3548f2102aa2fd427c8cb1004a4ccc10340b580d6019465b8801186e070400180b5042a02fc06080c30f3e2e3c03e80f1167a00cc07b8ca90e0232d40328cb70926386c5cd86a7059a0b3c16486b3195a32ec6528373053e17141508d03196502d605f80c101861e7c5c7807d01e22cf401980f719521c0465a8065196e124c6488e1b17360aa435382cf05921acc65d8ca51a061714659406b8a1202d40358c3702322e3c0c4818b18ba2efc07880f70282014c13e41418006142405a806b186e04645c7818b177e043c0a0411980ca000c328850900d6149c61b80b5030a03ac62e8187177e043c026940d08b21f22035c0b5030a1c0465a8065196e124c00180bf023221f40bd8cad06f2071c652806b171e03a407680eb167a32a462e8e3f0a920ec437783b9198501ae00180b5030a046405f817b06f23294040887d195a212c0328cb7038e0e8c59e80f118ba06345df804900d50e8e3808cb500ca32dc2498033285902d605a8065004902d62178c5d01e20e8c5c78065196e14ec05a874b0ed232c4103c207196514ee3808cb500ca32dc24983a3171e10bc62e80f1167a14ec3b58746885f0e8c5c78701196a019465b84930006034c05f8549037610bc5fa85eb195e14ec3a38dc921ee1b322f5c46524ba3bfa1d1c003017e0e8c217c11502a10e8e3808cb500ca32dc0758c5d0a9203a40698bf517222d8437686a907450dd6001864f0c9619440608ab105420a942f5406580ca17b41ba8caf01d22e3c01f8701196a119499b87270e661acc217406586ea32bc3808cb5167a13c40328cb086eb1c0465a8375092217b62788cb08bd73adc65243a39c622cf21bac0030e0232d42f584f109ea32c45fa83a30bda2cf42bc909318ba35447668c3710fa0dd40fd92f08bdb0e8c65880030c961c0406980c3017e030407980f1195231740db8011059e0b2465d8ca5043e0dcc14f8f8b0dfe3a7a1d1c003074603c43918c5c8747000c05f80c1167a18ec0aa8bbf021e015409d813f03f60cc41d14141830a009c0a045eb8186030465685eb171e17b462e80f10f4632a41668735037e070c61b92dd17e91cd659e803300fa034c71a45ed995a000c06981b90bda2cf40798ca9059a13c427a8cb117ea0044391c1530d9b2efc013810f25a117b63808579196917ae38085eb196915e62788579196114662478cb2885f03a45c780f118ba42d45df80d3017e022c366818503121424146c803186d000e3808cb501a610bc65885ed171e000c0798ca9051a32bc2328cb90c1e146444047079bb64cda35cc4bd0a33350499b428d8876000e2f68b8f0e0232d42178cb10922000c06180c1167a1c1c62e87a319520a342f68b3d171e1dac22e80030bda2e3c3808cb508c232cc2328caf07ca154461b8519018603042178cb10e0e31743d18ca90922018c55884f309ea194c5fa85c1037a1ae465d4707967a1c042bc8cb48d9f30dc9c18cb28d9b034c05f90b5011638bc39a45ed8e0232d400185eb885e32c40748b3d01d631742bcc4f5000a2fd229ec725266d10be2788002872312542bc428d8e0232d40698cb91c36183c7f14003800600963808cb5196e152462e80f101ee0a12001ccb7000632c40128b8f0a7a317407882070ed232ca103c0f1167a00cc1c88701196a124c84380f7195203c459e807d00c61c0465a849301a602fc23285c5195e329416482071bca1c1c710907d038210ba103c2a50592018c1468fc5040e3244591876b0d9a07040e28c3702262fd229ec07d00c61c0465a849301a606ec2f582d91bbe14f459e80f31952183c65c45eb87221c0465a84930bd62cf40798ca9059232943af873d1bb617149998cb28bd706ec3808cb50926034c061853d0e7a1d1c25e845d08c211946598caf1a761b9229ec06d03be02fc35483b91e41))) (q (q (ReplayFast.packedGroup 6 0x6261ed87271bb61bcc39e911b192209dc65480e70c1e2202032c06527862152032c5ad10a5009665884331679005e7668c3680170f7c24b90a91e41000e0058b8f004a2cf400b8cb500ca317400081891d3610c421b8cb10bea000c6574189830a019462e8017196a002c5c78025167a00cc06a8ab10312068c21b8caf217a10c470d8cb9050a32c435286a707b61c943598fc3011632ec22e90068313005c65a843700ca31740128b3d177e05545fa81cb002e32d4716800b171e32bc2188e1b19720a1465886a5029e1e541ed87251fb6405a005c017196a002c0bec43d1679002e00b8cb502fa11cc659847d08ba019462e8189033230dc0d08bbf020606940c28ab102aa2fd471681c109ea4cb479e8cb7195a32a424c850b059a037c005417d804a06cc0be82828367005c65a806518ba06240d08bbf004a2cf42188cb1086e32bc1ed8cb902aa2fd427a85f5033230dc0e081cb006a01fc0818ca901be3f2c71a8f71058e286c7ed418980ca317400081ff004a2cf402e8017196a3754657806518ba06cc0e481cf039a072c61b8cb7195a2fd403f8155177e3d243f28ca908ba11cc06f82cd19660f7424c86bf1151009600b843d1969005e0c480251962018c00b806518ba00040ff8201036607240e781cd075e30dc65b8cad00fe06fc37b8e8f05421fec65441bf804a32c40328c5d000206240ff81cb17ea072461b807f039a32b40d98d57040223042488063002e2cf40708155177e1f946e08f4508ba1a446548b49059a32ec6ef86051bb651320c4c02519621244031801700ca317400081a1033206945df8c3703122cf40aa803517ea072c10181c1037e32bc1ed8035111d07060e084f5196d06fe1d78b3d01c201fc55881bf265a3cf46568ca9059a50b20dfc05100023abc23f8c911b860aec15b8ca91b2a32920c4c0251962018c000801700ca31740d08bbf037e06245fa843b195e0f6c0238199186e06f403f8491020600640218cb9030a080c0e68cad266e1c9c36f86f30d263f9478f911b07f6155c197820e837f005c023806518ba06940128ab103163cf41e68ec30575062e65c8c5d075e32c42488063097232a4073860f031632ec7ed86290b4a2c9438487130e9e1d542d983650b69062e6548199186e01fc0d281a10c1e062c1e28cad037e0b3434b418b84fe32a40738bbf186e040c0c28ab107a20af46a5845d196e07040f6418980ca4dd462e41098fd216e465b850b196500ae6589333083232cc39b8fda804b10d400b806518ba00945df804d0342081400b806518ba00945df8dc10542068459e842d195e00e4070805d00022fd474d8cb71972124c0e281ff0392073461b8cad00fe00ac65482cd24e500ae159884b28c9009659e815509f22fd200bc017195e10b45c7806518ba00ac0e48c37039e32dc658802517ea062c65981cd195a07dc0c4805f01b601f465c8109195a30dc2e28dcf1949062e2308c34821332ec7ed8609061100ae0fb806518ba2e540fb806518ba0f340128bf51562000400b8caf08762cf40aa8bbf005632b40e1805f171e036c0ff8185032e3ee461b8109031632dc24984290d3a32cc2df8ca48317036c03e800109e232c4248869d194a0b7400d86d1197632cc16d8de31fdd00ae17083c10755009627c8b8f00ca31740e58da9177e00ec96e8c37031607dc0c480db1962018c0128f75196500960328c5d039636a45df803b25ba30dc0c5815101fe00ac00e8029042632b40df869d194a0b743d9802484270f04203420782164b420fbc01712e632ba069c0db1c26022a00bcb8f002e034c1788b3d00ba119406d806518ba062436286a70d5e1aa435987431dfe1d6c25f81850542181c72c8de9036632b4a1b8e4b055507d60c2818b0d6e30da00bcb8f08ca036c65c801719760e4439e8ddb282a050621a8cb0802f019465c80d3171e09dc6488141186e15bc0368465007e07d437a872122363d7c00b8cb3045e17147eb41f58d6a3bfc0c5815c831312542498cbb0fd232da0a0c06518ba072465c856f08ca00fc0a08eff0d6a396437a8721032e446c1ff8bbf002e04ac118414180ca31740e480010311034e65c8027171e11941f880db00ca31740008ca90c1e034c61b81c9028212fc39d86b31dfe06260c281fe828312e40328c5d00021254248848f092632ec6588cb3196e0fa42a887650b76122a069c60f08ca036c0328c5d0002034c7658e3b097e32cc65d848d092612c465b8cad0da22304174818505163292069c73b0d663bfc0c2818b027a2efa032c065167a034c5fa8153177e10d421d8049087a32c46578cb507b6124401380e5197205ec61b810903ea2e3c0c484650bd63bfc0a082c303ee152435d8f3b19521d0c76541f581a62fd40a98bbf00ca2cf4024843b195e10f465a843519620f6c01380e502f630dc084807f092206dc02f801903ee07b40fa8eb483ef019459e843b195e10f465a843519620f6c65c82771922446c29e871c803332e4000845d01520a840fa8277201200646488ca507ea0fdc10586f083eb32e4654827f0c1e1a5c15a8c2a803309dc8048c91194a01142b7820b003107b603f8cb9195209fc3078697097e0b34164873b195a329436f8213056a3b7c6b4417b821a04fa0a0c46507f1034e96e8065167a034c21d8caf186e2efc27a8cb7087a) (ReplayFast.packedGroup 6 0x1e92012c049004a2e3c00c8cb50a9203940dd8003000210ec02a86ed0e7a011c0f94049803206ec0028cb3002e2efc0018437195e010c024843d08622cf465880dd00e21aa41114049816210f459e8017177e10dc6578043000a32cc00c8499000601c435287251e26074a023c1850092395a015cdd111261c2200cc019196d009600b8bbf031a036a00cc4f1196200146598017177e13d4999819717e90046000860f0c1232a46c88cba800b00940088b8f0032317400b8bbf031a036c0028caf0086000c09d845d087a013459e4025803231740088b8f002e2efc0c6843101b500460128473196a006462e8011196e152424980e508ba00ac74340118bda006462e802508e632d422e8017177e00146578003002230dc03f8103036a061c0cd8189008e000416380d103b632b416d884b0b8a32ea0cdc49107b6018c07280430eae377c72286950d921c746ed812f07f608a42c940118312011c0128473196a124400c8c5d01ca000c00081d501a20b1c27a8bf5036e00420c4c02508e632d40028caf0922006462e80e508ba32dc2a486b8808f00942398cb50922006462e80e508ba005c5df8003095a112465b8047037615240f984bd030a061c39c8c370cd645d45fa4025804a32d400c8c5d000a32bc00b8bbf031213c427a8cb117ea124478981979aa643da0c4c01918ba009465a80e5000a32bc0018cb70376152402381f3030a3d8459e93cd00561a92023c02b0dd1009600c8c5d086204ea00cc017177e001465780430002065c5c78019094611cc21884d1196210f465c802501961bf465d9415167a000c9ea40258032128c2188cb1000a32bc00b8bbf0006000436887ef0c4632dc2fa8c3717ea040c0124019996a0014657800300561a949e68019167900ae0028caf0e4a36fc99b8cb109e200ac65b4019832e2e3c0028caf002e2efc0018047086a32c465c806307b64cdc248818908ba368c61b807f020606fc00c81c117e9065e00b8bbf032e10f40fa80da832f02140028caf00062cf406a819709e232dc0158d510d5638a20cbcb3d000a32bc00b8bbf000632c418686a50e4a36fc78980b70bea43d42ad4025a1e61b6c3978f12800b00140128b8e82831edc1c040db996a036c00b8bbf0076000c0cb8b3d02823cc46594141804a05020cbc43b028332d465780031e662cf40a08eff0e0e1ad20bec49108ca034a015c017177e000c27c8196800b10b4658805108ea000472b8dc307ca005c5df8003087610dc59e8cb51972103c01a80e10922430c038805503d21a9439e80ff0e4a00140158bf509ea4252012c3e50006000403e842d087610dc6588b3d0c6e32d465c80e11e42124402a86a50e7a1c942098419002a3f6c00284af17ea13d465b802518ba05f43114025802e2efc0c68549004905f625882c709b632b2002c003212635442488017177e00040028ecd279e43cc62e8c37195a32dc36885510f1e0b8422e8cbb1cee32a209dc17d039232c400b8bbf03b21a9435587250dde04ec0c2818d171e4ca46ea851b034632ba09dc4a30006000421b8caf09a232e4a0a8cbb0c3e18540d88ca91652066c09d41d9802e34045df41c9802e2efc001843d167a00d406e87c5196210f459e80dd002e2efc01a8c37030e000c21b8071195e1a9435487251b7e07247668f1317ea07642fa41c980022ca42518017177e1b8475081c919521e9c1708b8c839306d40008b29036232ec0e481d3886232c20e4c1b500fe018c24f84a48363000c17182ef195232b40cdc0e31ce9065e99c8bf482f74f3471c86ca8277074c656400b8006002a035c4391679012622e84750a3212f2012c0d500063c8409d86ab196e1bbc7714017800601240bd8caf036201ac0c2802508ba11cc5c7803f009a2cf421980b519622fd400b808b0d6a1ac46e4866b1d9a32dc8868c36802f0124001806b030a009422e81b108e62e3c0bd8caf007e013459e8433196202d45fa80b301ae3c4c62e872b032e354400b404d9e4203547974025997201240d884a3000213440128b8f00d606140bd8caf000610c465883db087a2cf479087670d4a0a843928fc31976187c65482a9054a32440258ca4804b181c03580490362128c0bd8caf156201343c593970342066c7ea82a118ba19fc3108c37036a32e430d8ca900fe32ec07182cf10e22d9c01241b1996605ec6578049000610f42188b3d1962125c730417b886e01220a6c7251b7e104c00a814c8277039400180331e421a9c35586b30dde022c7f78b3f08ba1b3a02acb3d00063aea024ccb50006015409d8caf03622cf421a80491962009c9b9817b021630dc5fa81bf8a024cda0d8c06b000604ec65793cd0d561bbc62e80e5030a3ccc5c7819b186e06d40f985490af232da09dcc5d02762fd40138206827710b4658843b000a2cf202accb5000600040d88caf00aa10ec2168b3d196206fc74d813b040a32dc07f8bf5165643ca0dfccb5167a03846588003030a06840cb8b8f186e00cc79086a50d4e1b74359808b1fde117465983e50c5a08f4968820701fe2fd40de866b02ca4e0465b41b1837e2cf421a8cb11972009c1ed8491027a06140d08b8f007e119477f80d303121ad42c98721036106fe0018001279a1a946df81bf03fe072c0e4801717e906fe001818503423ccc5c741b3869644a20d1c5f51e25)) (q (ReplayFast.packedGroup 6 0x89489c822500a220dc01388550c0637cc042884100a220dc033883d0ef61bfa033c84d00a220dc3458027023608940b38603062e019c88786e3108a218c0e987fd02c221020b3c3a90237207c06dc02701b5031613e885480a301444228863103e198c1c791e71099027681b83cf22a5014602888628033047c00c4051804e203404e885500a2217c06287fd0312201c11e81d301920a2c41e40c5875e0144346823d03a605c4295809d004e203414880c50c061e4494e409d847a074c028809d03de08f40e98025013b014442f880705ee0ecc1c7881e80a308f40e98027075e014413f828d02821ff404e811b1d0206520a0c5db02e2059c2ae80af09a60502146c23d03a60144012827f847a074c028883d004e20341d7885504fe201c14887fd05174694420427f90aa009c406827d845609367d1881e847b0e2c013880d047a14ac182423d9082009c4068329206e1ff211dc5630a7d021e478886d010e22aa11cc5d7089610842e4407d80fa19bc03e865b0cbe1ec211ac185068d01fe14b85d91f2e3dfc28b8385207a173203ec07d046a1e1203ec7ad04721f4c11d878d0f2e1ed403e829100fd08ee7d191b3044a44e43ee422988e63e920a4c21d1d3d020e6dd80818bb20a5c23d407d8fa601f403fc7cb1f221fc203ec027046a1e143e9822902921efc234807d1efa1faa03ec1710a5601fc041807d01021a2c2d491b10c8a29fc5418a3d095a07fc2e280ed01de18aa114c02704521e6a11ac2350473009c3cd42359f0a1f1a114c7970f69088e29685d7282e122c04f8426842b298452b860d14cd083e96e81f4817702ec324420b867e062a08dc11b06a1081e2af824e840b07e41ea420194b219fa0ffc7cf06f907de030937a83eb0e04238837e82df10040b741ed804e06fa016c94f0b6200b20f4c065004e005c095835513a24ef2032c06510b221440f2c5b102b5076601380a483ab06ec25084a483a720440e98827004e17cc40641d3905a074c417882c83a716b42d8882900f220aa0e4c3b31be20bc4112935b057d070629a8688832f0e3c70583b505f2065a0d9c1550ec503f60fd80fc821f043c0d941bf91ba244a07ac60101e906f6334823482fb00fc0be41b18b160d6a0d1c38b06d904d6112813483370d0c7bf4197864e45ec84f8fa31ac612840dd90b2831724047c78902831308ac17b82af068a063487741878ba619542ae84d321361d820bdd2910cfa3b4a012c02503c905ae01388e31236002c920882482cb0e54309414d81aa3f846d0413b900e22ac09588c882130d1c74040e591fa2244819893a80ab015445940db9f462032058c0b10932128468d40b19a32126c69040afa5c615ea04ec83d17521ff2035c3a107a9014602884d706ed0146064805102921a2c01384511bb201ac04e829b0dee438479b409d8a521774228806b1e82121c14d8bde812b3f6c639405180a201aa03bc7cf06f501c633f864506f501ae2ee852908a22da43878f290b9a01dc0bb864d0bfa1bf45ef851f012a0faa02ac6e71295014622885dd0a5219fc2ee85290c863cfc28f805121ce131426687a70036189a028c6430a52147c79f8051098a13343d3801b0bba189a028c64323b6032429485dd1c8623ea020c041127501366498df480933a04776404792aa16ac4a540258aba150411d824d27ce11640174023a512113c11c834d052a008a00cc52d01460cb430b4017920a1392008c09d0581002e00587c10f862714499865f138e00444e1816b130a0e3c1d983a70d0a1a1c1da82cf0942038c0dd85b11b25004600592951189002e01388f5126646cc2f989c2800b19742fb400381820b8c9eb400180162cf400080051966000c218842d196a32bc9e686a50e621112005c4350003000421e8b3d002e2efc01a8005196632c400193528003005c5df8025003231740c280db171e066461b8103034a32d400581cb19620014659800315624ccc39386df000202bc07080e702ca2cf465486a326ea042479e831d23ca32ec15d8cb90bc236ca000c005196632c4999872f0d5e009400c8c5d030a036c5c781a5033232d40058017177e000c0008fc9167a1a8c9ba801108ba02a4187818a8023006462e800b000a32cc6589333004a061406d8b8f1bb61cf43938733033230dc65a81cb092e4c2425f8cb7002232e2012c01918ba002c0e5800103fd002e0058005196632c4999800519660f7c24b857e8017005c5df8bf5000a32cc65884970006009465a800b195e10f459e80431e261cac3978d510d5e3c2487a400b97ea009465a8cb1008e2e3c0358005001632ca023cbf5004a32d422e8005196632c424b801918ba005c5df8003156237540cc8c37037a011c6548439167a00d406f8071029a1a92023cdd5034a01447678f3d0c4248ea012c45d002e2efc0808005196632c41ef80630032317404180030002118422f8b8f195e01446d28dc31b46061461b81bd004a039c65482b3057232946488d5504161a6a012c1bd002e2efc0808cb1003231740028cb3004a1b4c6e486df04460594163850b196e073c3cf84b519760b3c16a8ca905663292012c1bd002e2efc00190f4803300640248cb50a9200146598003008e32c40128caf02f610d459e4047808e00946574047800a32cc1ef8019009232d42a480e50932117c25e873d1bb6) (ReplayFast.packedGroup 6 0x2de27c8afe8167005424e84a1020a00542988187002a127415080b114ea30440b28c0504be053c30f83c908de067a058c431002901be4ce834d1ddd005601d8499093a124c2508015182630a46178c2300de2eb41f48a7909ee13b42e092a1115e2db41a48bf1247a2e04153811a80df00d408f8493094230bc24e8c23093230a403680b3016e02c45f280bb00de08d402840b1806a02c42c1859d17ee04bc6da8efc816330b42168ddd073207a41e583c71af1005624e8493002a13e468b80b11a2e124c24e8af9016e4b7462985c1257604540a88dff0196343c2818cbf0b8a33441bf820d06d205ac29b80da81632be405885c11cde4aea058c4ef25ba165408a821d0b8a07d200ac49d0926128400a403b893a124c25080d70076035c1d7849d094210c41cc8cfa8027127429880b109420074085822917b2004c5d3413189f202c2082c431184d035e24e853101ae041409881a902ce061e2188c2082cf10c40b2c1650b8a2ff20b2c2a1054a0a8c5bf816117dd04c608280d7093212740998f01030e171409884f9162104c61d78e2d01de3a9427c813118e105860278228802705640094131876204c46864133875e0e62098c3b1054204c45ce8229009e171464e82a3199504c615285c51995041606b849d0926041427c8d1715f2339427784fb0b82194c08a81331bfe04c2099c1151d3904c668783b1190d04161d78104825f375c08dc5c517fd035e1d784930542097c06b81058732304a06bc2a104be127424980d709f233da06bc27509f20b8c150825f093a124c2468d171942035c06880ed174a0a9c2e28cd081af0a8412f8ca100da02fc2e28cd1054e2e94007843e807730bc00ac4f91a3d004e03e81610376063406b8d010d561bbc0f985490d4e1acc85a86ad0e921a846cf86a51b6a1d9c01d806f0d52046c0978133002a004c0808107020a410c8f4823102620ecc1798e2b093a14dc0b2835d06b2199412c41659b6a095c0b24131837601bc2a491e91b6a37ec02e8f53055650dc24e853702620e1c732816582ca059c33785b70b21059e318865d0b6e163a0b2c5b30ab219c4333863c82630b4c147411b8376063406b8d010d561bbc0f98549023605940b086a70d6642d46cf86f30d4a1c543b3803b00de1aa402e819b0766059c75c81b302620a9c16994371be23e8c29b839c8263107c1558227026106ce2a4846703fa0b5c0d98bf925ba09bc61d41b398824b7460541318262005409283fc826301f40d98130833701f406b818d00760aa4179819b067e07f4092832b08ce06ce1f9868e82cb01f40dd818d01ae340435586ef03e6152435386b3216a367c3528767007601bc02e816505520bcc0fe819b08ce0fcc0d9812f1f960cac19f41b3824a009c406419b826204cc082833e82cb06ec0c680d71a021aac37781f30a92059408d418789f2335a0b2c03b031a06ec03783b302ca06343b382a1037600ec03783af04be3ae40b3816101ae340435586ef03e6152435386b3216a1a940c3826f23d209d46da805d01ae30b45fb8bf105ae44940fe8d2d16b2119a0c3c2a1075e097c13784f925ba01f461c8c53093a07da0b2c1670376063406b8d010d561bbc0f985490d4a36fc01d806f0d5205940cd849d21ee06cc0c38bdc83674b7460481a9886230120cdcdbf00ba31bca1b838d187a0dc496e8bfa82cf01f40dd818d01ae340435586ef03e61a9436e803b00de3a846fe83890a6638aa0b2c07d1a0206ec06b86a500ba059416b81f721da07f424e816725ba061e27c8c3e82cf171460341659a021a946df8167093a43dc0b28d2f09f22fca0b3c1bb031a035c68086ab0dde07cc2a486a70d6642d422e86a51b7e1d9c150803b00de077c08f8c6f071a0dc40b385c525ba30246038463086e300a0b3c08503521fd20b2cc0525ba30fa0b0c07d03760634680803b00de1aa402e84a103aa059c637411b823606ec0c68767007601bc0b082f302ca059e16d83b282cb340417986a50dba035c01d816519be0ecc1c682d30366330460085c509f215da0b2c2f3058e0ebc15080fb04be0c8c1d9838d071206cc7508c1918960744729416180fa046c0dd818d01ae340435586ef03e61a946df803b00de1d9c02e8e2b03fa128424e853321ee2d6c0b284f919ea0ebc0b04165886230420b0c2a1010a13ec27c84ef15b633ec622825f0b822c441748eb6823706ec0c680d71a021aac37781f31a021a9436e8dbf031a1d9c0dd803b00de0a8429881df02c20bcc632811b0765058603e8d010d4a36fc06b803b037638ac24e8cf721ee13e4609411b95be0b5c1c6838905a60b6c00083711d42332468282191826311c97285c306f24aea06dc2d3051e1c5c1cd40c783164a5c10540c585be34947bd40ab894e078a035c07d0b1212448594067874205a403581ab035a4d14805837e80a301440b3885480a3218c013880d00a217642b686030499014640f807d00ce217c2b68051004e20343bc80ab0ac6056c03280c72142455c6ae836302c902ae05581d30e9a4eb2055c0270ada014441b80db044a4d643014067804e2034055880700ce0312055c11b00a220dc013880d0156193c6f8819b03a502ae0288837062e046c3458027101a1bfc9dc93191be2074c14b83430fc5019e2ae914d00ce014441b83210d16009c0c380aa8237)))) (q (q (q (ReplayFast.packedGroup 6 0xc601880030caa19e432b8a2915b202ec1088ae326c610ac56d80790b0a2b9406593d30189032e5148003158a037c320867915ba173c15a8a45006621aa03ccad908562b6c0018ac501be19ec32a86730cf2195c03c940f07ca2b743609187040101e60018ac501be2b64236807918662b7205dc003050900c60188003158a28a45728ae31ed21a94392941508622b6a018c003050a195432086790cae08440189141056a380c2e7403185da084421880030cf6195433986790cae02ec06582510b8a141c0188ac51452291455f8201054a05340c287f28197000c33c80c58b8a0b0205dc2670b06000c5628a2915b62b7401c8db680f32b6423c8a4480cf00e401b8aa4809719543228ad715c24bac38d403d8e5e0452001c04b084a01e4001831b04de012c05d8e550cf618fc3398643007a07e403386d507a502ee31f867918c501e63208e27009501c650c8157149d00f633d86730cf2195c09e819e8007012c03c80710e52012c2c186410176000c19180f301da1094713826f04d22b7c5148a4515462b6c01e83608007190431f800281771ca4320863f01f6053c966832280e3012c03880bb03ae076c21290fa81770c0c1d5407180e2012c320826f1c4d01c60258ad70caa19140388f7f0e0901c656b864507ce2df2001c0cf0005012e02586550cae02ec00b81e9068a012c32b86550176005c03880c5061e07a4818805481770314038867b0caa19cc33c865715c60eec1e38aed15320c3c10e826f04f6015455c8a3700a20d5c0ac8a7b073e042c96e80ba818b0774038804b1dae056c32280cb24fe2b5c5be80c50002161c2c48ae515b612cc69e40cb82b6190433c80cb019a34f457285870c4a0002038c65503e5012e038804b01e61904339867906161bf42b08b290b9101c695e8070833f042410040718432012c13d8277063a03340ad83130c0e1954551800115c601842c4858715b62b9412f8adf00aa095427c8a6f06ae2b5c77487a115c20544546404b84320c74025815b00a2086c189821d1dae19ec32a86730cf2195c1418a29000217fc2c48feb15b65044100404b84320c7432086790096187c1cc85cb0506067c1a3404b863e0c4c33d86550ce619e432b8cdb07321bf414185ff1fd60804084804b17c201c410b421d955609d4571421b844a3b5c141421984de0c7413882df0cf6191433986790cae28a4133801f005204fc1008109043229bc0aa80c5074a111c56b42198cf62f9a10bc71b15ad082e14992e70df5081e1c585350a1a07040a9c4410a0904d61c581c8825f04d41a241078cc21554883917b20620e3c7cc83b51c16041c2f885ef02a604ba0fec4d50a6a1db203ed0d300f907de04085631b7507be1898ec9058a0a4c0f740d981b20aa417d41f5866e3b420f9c059188619ba0f7c09716c9078e0c58efb02d507761cc8ae283ab25d411588e4801b4504283800c83a7408400541d189a61d820d9c5f1025d06a62ae93e7110904c68bd909f09420e3c19383b3076a3e8c6b180e3037604c20cfc2b1009502be0d48987131a02bc4c585b1206a248a057c98d033e02bc0d4c02711ce17cc491419f931a4a5402c8986815f009c4c380af131216b41e140af804e174c6188dd90ac626340cf829d00b2261c32a83ed015e07720cfc95b11ce263402c8987276e48620cbc0270b1a23e208bc117220101f603e8196805701f4015419b80fa1a5a0c6c07d1acd061e03e8b6682cf01f412d416580fa14e20b0c07d09b5054603e82d8829301f434a413980fa38d2098c07d216504be03e90f8823701f4722411780fa1a4a08ac07d0d8d044e03e875681b701f46ef40d7962e014205bc2671a4a086c88e40b3a752056a029c9f100a601644f285f31279014e01388fe807700ec25084931a3d00ee68e84951a41005600a82a705522af200aca9f054a2a82009c499093a123401d80150166004c05b80d71e0203ec15082e3004e097c27c8b2928423a940e88c710a2a311475e8bcd02164e5c5cc81ad0272014c64d85c5054e331a06bc26f0c3e0b8c27c84fb1d3d02de24e848d093202dc27c80d70b8a170427d80db1bfe4b740a88e9d09de0414065837f0226186c0a4861c82270f541cc41058ce60f5476b40db8542007408a81170452194c5238ac1054a2b2a06bc5c519ae0a846638b110546058464d40b79e0213e467180b7003a03fc08a81170226314427d8af70542194c2e18ccf054a2e8c0778de11cd63a9468a81851a1a3c7c37086a91ed102de27c8ce3016e13e46718af7054213bc27d80d7199e0a941518ba3193e013c10b40d789f613bc6ff84f915ee170c17480b104423adc8998c51190a0e641ea8ebd0cee2f5c05dd23f027902de27c84ef09f602dc66785c3086e093a05bc02115ee0a8415282a31746327c6f08207066502c60e58a6a802702cc00a803b093a12842988131016e02c424e84a109f233ec67380bb0732128424e84f919f6123406b84a109f2127467d8c8b25ba315415080131d7a2f649cb8ba70552267465140d781f20f2c23784d0817713e467380bb17b20a647168c8b25ba3af462a40bb85424e5c5d382a50552334c651804b1e5902c6250849d016233ec05d831d073102ee05984a1093a02c467d80150a6204c405b848d054202ec1e4846f203502ee250849d0e5237bc645801302a1) (ReplayFast.packedGroup 6 0x236001867900e2001c519802d01ce011c50b80570112002451182cb05fa1c2c35987130e86022c160933d1c76123c51c85c51461022e32b81bf0caa3a3446388d708ba466c04740898caa0a84152809b144901c651b8071000e28cc9e98a31091e011c016800914460b2c07386550c1e4cf417e845d0e1a503c6ed83e3145e16249bc4071a7a6011c02b86550cf2195c15084ea80cf068409e40478012019a016c00700062b3c51393d900122abc01680030caa19045698e2700c900de32b813c805b00b435386b30d4a01740018ac5006e295c0ac8155151629b496e804701d63c1456382d702c213d456840478006295c33d8657035e042201bc0030caa195c8c3813d030a00dc52180331dfe022c564845d0c5900de32b813d000648f40d0810b1516055c536402d8006195432b86c515923b6c70d80731542290c01a8a57158a01bc8c3813d014618b200ac00315a62aac1518ac28013011c0048a370006001c03880150012160c33c8b05006e2c2c2ce8afd087e2b8c135802c80e30054004800700e202242ce8b05161600de01b8aab04d62b8a01bc0370cae18340df82cf0caa4d9c1158c6a8113001c0388263002a00242c186550cae2bf48e1843f26c62aac01b8f670d4a1c949bc8b030b8a0352038c009146d00b61628aab27a600dc7b38b031ce2391a00ac00900062b4a006c1c301b500260068003001209ac562400d801a000c0048a27000e2b3c2c18aa128761ab43a48132801b000c0048a27000e2b3c07085830cf2182456a859d159610fc248800d04d63dc4550943b006e1a943538b890e4a1acc3508acd082a4f4c1f08a43058a171400a822f045a023404485b122b6069a006c003158a00262c1800700e20024305860f160e167456f800715f210fc00193d90caa19e413580f3006e3b6c5c486a716021acc1f293d314920b1486d8e9508ba0614316802c801301c42c18007001a0b3c06c826b0266000c9ec85830ea21d3c39286af00e63b6c00480f3155a10542ce8aa681b30034167858300e2001c56f814d15ca1d443a7859d0e4a1abc56d943900121052006c58300e2001c1318657037e000c9ec865501b203cc09c8287029a1d4c3a7870d0d5e0bf4a1c8e1b054200d4006414d8b0604ca09cc00327b20404099c5b500b216ca080c7530e1a04cc17f40f3955209ac56f40d9806e3d9c9b386ad045624a2038c0071466183c2c18927000e28cc30780030caa19e432b85b514121d443928a2904d6288406c927d085a0b1451793d326f228c2023c6410cf21be46d840318b560792016c3470caa18fc32b82ad0552159c34f909114a9001e00380030cf210c4023803100e212a4176802d01e60b1207dc56f150d0366510856f145900b62188047006201c406c82ed0952001c21b80030cf618fc33c8657005a424407d84891f520a1c87d81051c46113408483470092294452b8a4f05520fba07dc43101e703bc06880030ce60a1c87d839903ae072c1ea402d808e01c417684a90bce001c33c8f15005a380c00a402d805a19540798f8f11a616c446c40f38c8a236c459920b070a0dec1b74015800600545218a3f0546290206cc2ed0c3901c62188071008d00c62188047006201c631f86410b4219e46d84031808e0bb40184047800e019a018c0310f3a000c0038105050d00c632b878f16c613d40778b5f02120d1c09e8a4d00e20142016c007000600b4218843700622bd451b8ad315fa3d9c352872522623c4c2c1849d093e2c247858b0a805b28dc01685830006190431f80d9086210dc2d38afd23862bd456982ed07b6037c76d86a50d5a1c94388841b093a2c243ce8047153103660038aaa81ab0ab4561402d805a001c06a88490c3a000c51b8ad315562bb45848b0b01be00dc16681c7094204e206ac641098619e45d58e0308ba001c0018a3715a62aac525835321b5033e0018ac915962a843ea8aae80f3000c06f80d51485019e0018280805b129c0038003005a00c457a8a3715a62aac06f806701f2134422e80730d4e1acc86d8a4b1c062c0c2188fab15f9019e0018ad3146e001c55580df005a00c454c80730d5a1c44140804780062b4c57683b1059a19148978dcd01b22b0c1508a4b05ca1e1c07780ab06f900c60338a2d008a2882016c42b000e000c51b8ad315562bb457e80df006e00b43ce884900e6117423c86a714961acc86d402d946e00dc0018ad3059a19ec32a86730cf22a640dc802d092e2c0c9e983e508da292c3168443073d00b651b800315a6037c09c4017956a504a003c031000e09ac31f864100ae10ac2d380790c8219e42d185c8800f19543208007019e005c0238e270059011e6968017800e033c11286550cae032c0ad80471f46005a023c655008d033e13580308197190471340c594be162452940bb8caa10940324007886200c4001867b0ce619e451b8ad315ea2bf401c83db01760e7c0038a7b04d603143538f66818b000c56980df15fa19ec320863f0cae169c55c8df91616031456190e301fe3a7496e923f021103162548b7a8177000c56980df0caa195c135806f027a2ae44ce82a1030a3d9c07f86a721c61acc5618089056a292a003cafd0176001c1358ab8800f05540018ad301be3f24352866b161236fc08080071ea22c2c7858aec8177190431f922880f319541f2846d081d)) (q (ReplayFast.packedGroup 6 0x7a4167860b0066038c0168a750b0a061c0f089fa8067001c54a8a93151a12441ed858504f203ec8df402d80be182c16780070cf6195c07181b7030e2be452f84950336076409e401b8012000c5858a7b15a62c1457e8af515320b3c24a805f01ce4cdc0db803c802b13c4009c007087a004c0048003000e10ec21a8aef15fa2b2c57f8a7515f62be401d860b059e017c0e280e7023611940cd8a468027104487d4009800e002413c8007000619cc33c843d0c5e10ec21a80090036004c33d86550c8218fc32b897903d22b4c555802d027600542e282a909024c0c525402d800e000c3398679087a18bc00d86550012190421d863f086a25e40f48ad304e62ae41658afd15ea0f6c021801327622c1424880e71556195c74082bf1fd21714045845f1605006e00480330cae001c9b9810d016a09cc001843d086a10ec00d8af515a62aac5828ab914f62a1457e804501ce0b2c10483db092236f200dc009000e10d40198657027a02d487d802d003500ce003800904e6004c33d86410c7e19cc33c839f087a10d421d8979018a056a009c0090026077c7c7800700da195432b8075139e215c485812b02b900b6003843b000e077c03680030caa190431f86730cf210f421a862f12f200ae0f4815d00c9004e0098009000e000c03d878f0209006e00480070006165c08240138012001c001867b0ce619e4009843d086a43ec13c8273016a29445298a57149e298c5308a5f073e038c0dd806a8027004c33d811f0356001c21a92dd21f5004e003843d006e001c001867b0ce619e432b84350c5e43ec0a2801314ae293c5318a6114be0e7c2a486990c1e062c1af89408027195c0844009800e000c32a8ac515c610f421a843b121a2b7c56d8ad901ce183c24893370e5a376c388873d1102130422e84651076291498182a105fa0c041668d72800f00240098007000619cc33c890d237a129c00d86268013001c01586410c7e00242d38607000600b45158ac715d22acc06f82cb050a2bb42c4815b00b204042d9402d800e004c00186730cf218bc31384cf005a151437e402d800e19e400186730c5e1914019837d002634e40164033802644340198013000e000c33986790c5e189c26782e9015500ce32086790b9d00b61ea802c8013001c00484cf0026129c29880030ce619e431382ed003603440e783d5020a012a016c6550e3500ae218800880370bbc6ce4013803600240038607000619cc33c84cf086210dc313801315a22bcc06f8f690d5a1c4487d800315a23a9457582cd1ba20bfc54b83af1c59004e00186790ce6189c21b84310992133c30390fb028a3a940098ac915962b1c01c83db093a071c20987270e5e1b7c357807301ba01e45458d4701621f940c28199157a295c54083690206058a009c013093a00ac5738f131ce23da2015c49d01be071c16681648027037c02e8aef15d23da40e382cd0d5221c400980da8037006c004843121f5006e51a8003144e002400386730cf213e45178063093a133c21b8627145a3c4c752872f14560b340e3811501c6287c0e586fc8013001c001890c800f0184001800700564f640168009003600cc01a80730d4a0a0402e8655044a00fc307860d15322ae40ac82cb00a2059c85c906710ad00fe32a8641160a389c0f44033803600fc0308003000e00ac9ec802d0012195432b804700662a545308b05230e04f47f5806f0216132c53c8e4d02ae02ea019c67b0caa19cc33c86570c1e183454c839f15722c2c09e8feb00de4bdc08582b5012e29ec561875d02ae0464576878f1611006e01f802b005a0024003865700362adc0338a61027a00cc0c281a115523f04524406780ce001c00d865503d22c12033c009019500ce00193d90caa195c09e806f030a068415080331491006e00486411c4e00b4030860d0c1e00fc001800700564f6400482810cf619cc33c865715722c2c00d86a51c3601cc525803500ce0e7a00dc2cb00ba006c584849302c2365c0898aed150a071488b8a7a803736d433d86730cf2073c78584b515da01c41cf803500e61ab438881cf0596195432b839902120ebc0fd82fb00360a8456185ff041a3cac1c18a7a80e3000c32a86730cf2195c09e806f03420b041748a8f07310186030865512aa01644a440618006002463a86571f4606fa019c0331d6500fe0018009050900ae0468a19011201c4516802d0012288c1658061000e28cc0738657230e04f40c2803f146a00ac51c8495011e117422f84651462285c9af8551247a06842848a1d01fe042c58f8d088057034c0038a330012288c030802d059601c45168089011a286432b813d007e28d40c28a290c8218fc5178979092205f47858a17145606840158a1e81a7001c51980091446018401682cb00e228b4044808d1432195c09e803f09e228d2047ca29011200b40048a230596001c51980e7097e1d0438882ff075e3b5a01fc1850926054450f81a1142e119401f80d2811b195c04481bf27623e3c430812b13b102260168007011228ca045c20900c2195432b808b11d623b440693db11de048c08b814911e60e5c8bb408b811601444dd866c811704ac090818c80e3001c519802d00e202263078a3680e300b4023805700e2285c044800914460b2c0038a3301ce195417e870b0d66022c119808d08ba11847488b231461) (ReplayFast.packedGroup 6 0x15d203fc0671862052c3308555044a15d43438685026e14c42f3886f1f06001c327856900fe46841204159867e02ca0abc339096d031e02b8409052e0cd402b840b09920e041898f570c51024600580af1ae2022202bc02701220f6418b80571a4a1bfc21e828080af089494a8067236e015c0848345022e07c407e405787b2052c00280510bbe0c5c34580910526211c112829700ae0814003838502b6031a048c15707b2052c18b868b0bbe02440138ec7129a015c1028007070a0014028815902b7479c0599021019505660e9818a8123055c02f85df0dfa024424191550b9a15a402b852d098e116a0abc3170d16177c9d94155871e198c8838131064e06c4342405980b24f1a033c05900cd018e02c806280470164011402d80b200b20a8c059032d010602c8040829f01640ea408780b2021a06bc05901ad014602c805080ab016402a404980b201220a6c0590bc5052e02c815a82930164297414780b249f2093c059024d051602c9158828301649ed413780b204da094c059025104f602c86d6827701645be413980b22192099c05912c5048e02c8994824301644d2411b80b226a208cc0591261045e02c88f0822b01644c1411380b226f2086c059110d041e02c88a4820b0164434410380b223a2080c05911c903fe02c88de81fb016447c40fb80b224aa079c059126d03c602c88c881d7016446b40e780b22332072c059117d038e02c88da81c301644ff40df80b2250a06ec059134d036e02c8a1481b301644df40d580b22602069c0591401033e02c8958819701644ed40c580b2259a060c059117102f602c897e8177016449040b580b225a2059c059122d02c602c88b2815701644aa40a580b2220a04fc05910f5026e02c88a6811f0164455408d80b221b2045c05910e9022602c888a80f701644eb4079a12a001a02cc05922720894695833a80b3016493c40758bb207ba039c31514b61f3c0bb837e80e32dbc003406f866a0902006c1410019015e345805680cf019c028406d9e1a37c2035c5350a1e479a033c9cd004e492c484406582e214ac14b829106fe05ec16887ce80af177c02b4063a496245a00ccdf11ab6089400c40038006091a02dc00300b5018600181bc80bf000c125405d800602f202bc0032135014e00192ba8097000c8004047800624e2022c0031ded010e0019342807f000c6c3403d8006186201dc0030a3900e600192a0806f000c92b4035800634ca015c0030cfd009600186528047245c1948980803714a4003401781920092009c5e5082e36ec7c1820b0c0900261c58454800f004c01189e3002e006c01189e3001226ac01a8017044a00dc00389ed0bbe008c4f18313058a021400489ab08d6416425c815b0bf218a2003c053004e23f4003802b1321001e00b802313c6001c00dc56f00a2009c47e90a71381001e00b80091356008c4f18035044a00dc003801b04c225b200dc0530046278c82c801b02b500de01388fd001226ac01189e3119608ac19f86390aea00d61fa89c0806708ac7d3402b80fa24ea006c55d03a1002600489ed001a2fa44f1400d805625b4003893b0066264400688cb030600ea019c003001227b492b8006801b00ac006896c805700244f6800717d2278c73d8032801300244f180238752005e8e6803a8013014c0048031002e006c4b640178012181c01880070a5a158c07a801701fa1f3c0ce8169006a07d40ff814b0ca205ba00bc0170c0e1a3200dc1810bce00da004c053000e006c00485e5107e3fa411284b90c2200b4149876f023e008c26c88fc803700ac4b6801b001a232a00dc02b12da001c2cf8027003623f201bd3ad127500ae003802b006e00e405188cb07e242b401dc02711f900e601b8039002e19d400386070a5a410401d9057007a0a6c06880350d1900f602980170cea1c0c465802d0c260bc41df403b802e19d43038007018200ec14e856b066e475c0c9403b8d1a35b40fd816d20f2441201cc053097234dc30889dd0bce02e40ad4037800e20fc019c033119500d60fc9178806724ec01391b311f900b62f385e9016500ae00b8675000e014c296802b003e007427f8ead013e21e402b84b9028e05a424486111652179c2f4829b016500ae00b8675000e15b4029802b01360cd420187b7070a0e040b68c4f0bce1a14331893a8057005c33a800701460a5c6cd833505e21edc3098f970bce0d3a00dc0191ab5005e0019343000d0056083813080273e3c029400d804e4e7c47e4009804e23f435e88ca800f0d1c01380e500a1000e00480030ce619e4313800d000e005413c8012802b00240038435238619ec32a86730cf22b8c0f480b50401004e00384350876002400a8013161500560048007086a470c21d843d000619540f48273016a005c10a8a510d862972009c00715fa2bd455582730faa2ae2006c0150012470c0038013000619e43398627087a10ec00d81df01e2073c101802b161629ec5698b0515fa2bd4571805f059e039c2489337077a376c0068aec8057001c03686550055006e00491c3000619e43398627000e19ec32a8657003607a4019802d15e229745648a7315222bbc3068491027a0b3c02f81b703360292019c009000e000c56a8b0714fa2b9454d8aff01ce12440db82731ca22aea016c007000600b4562827304f2033a016c65500ca))) (q (q (ReplayFast.packedGroup 6 0x3c346800d00ce066c00880350d1a00340338025001e00ec01f80e301ca011600a80b0807f00d43468011001a019c92180508077004401580f101964914192863506d60df2012c035001e0044015815f004a1a340068067007600fc07880cb248a14d46c0403f802200d4346800d00ce00ac01f902501c500fe1158d770a6a3e8c067403b81ce002c11584d51f4e144c1f884410992505a012c00f004a00e606f815b0015009601380250196018c0284025806e057c01580d3005614d40af802501e6198c34185110bce17a42208160804b48cc015400f804e00ac05980fd0316003c012852d006a1a34017d233000100ae0b1802e804b009c0c580b30a6a003c0df9047022d003e013818b01fa02cc007815f204a058a007c011001a019c01380fd005e1354007814109c5003e013818b016614d42b980fc8003004401c81f50002030c00781ab1112417c07a826700560df401f8045004a191c4b98238804b208c07a814b019a00947dd8423012900ae328803b0f6d003e015800f019a0f141be84530ca2192c32781991cce1722007c0cd0186004422584ab095a417c1e2837d08a64342000c011007207d40178083035a22240008e03001e02fc04c80e90efe15a41f4805d06fa0e0402285c50096014c0a580751fb2014202ec0110072020c0d688890002380c007802f01321dfc1f480bf030606ac6d490d0801f07d400780a903fe0ce411140018072020c44481ab005e00040c187d900f24baa000c039010606ac44481ad03ea020405f80ed01d201840228823007242ec1b98889035607d402e810b00a2012c0a58eeb00ea2d3c00085871365017602e8069175617242cd828480c300e404181ab1112020405f81f506fa193c19c8da900c22eaa040c03901a207fc3ec8079867204fa017c0b7005600e4017817702fa05ec25a817280730a6c1c0837f0c9e4f82017c0b7010207d406d81ab11121edc017838100f203240bd85c709e600e206dc0b701061a3406d817d039e3a5a06dc083016e036c07b80f9017e0eac08e837e81b7034436881cd2332001a041c1f909f90206077817102f501de072812124aa040a035c0cb015e01ec03e80f28023004405b8163052e1c6402d837f02ee01fc040868c802300440358077052e3e5c1bf864f070a01fc7c180e10bce070203bc0110f76019c03585d9052e3e5c1bf802d0c9e0cc41c28083002e07040cd406b82d205b403585d9052e098420e9291048236ec2e783e9030601dc10790d080d7025c03587bb0336019a069c5351aee01ea035c01102be01ac97985e7270d01ae008815f070a01aa051c0ad02ca001a04bc027002d004604b80110bb20a5c7cb837f064a0cc41c281f702b2475406e4097802205a414b8563009a36ec04b8c5f0df500460b38163002201fc14b837e80231eec05180d901a6036c0ce8111052e055c2ec861116ea179c17880110ee1028e14b85d9014614b40218e7b20a61a3401f825c82cf1eec033814b0aaa032c26a8027002e3374067416582ca059c068419d81b612ec069417d82c602dc0be419b81a6048c00a80de833303340618564832f036c06e813b1fe50156112848500a9064e1a293ff030901c60388682832340c4067418582920d0209bc0b3244606fa093c0fd24aa01ea05cc08f024e04da038c0b3037e179c2f4814b02f202e2032c08d031607ac032818501663e840384185811a062c00b808f0322045a032c15f030a01940c6c01b030f02b40034185802e02340c581eb010e04240ca400380061dfa0c1c5090a8d001e290800682fb148c003417b8a4a001a0bcc451000d05de22b800682eb05dc003417188b2001a0b7c517000d059e2a1800682cb1514003416382e2001a077c4dd000d032626f8006816f14ac00340ad89ae001a03ac2eb016d018659d8060807715a40b74017802e06fc01d85e700ea01fc979407581664a5400b81bf0bbe015c0818101031602b400380c90716019c3438029034605042ba822500ea35c404640ad8716479c31980ac8077005c0df80570076040a064c0730165005e2ec80b301de032400b810102ea0324077801702c9032605980ef02c603240b34175805a0a240ba41658202059405940ef81661764077802d05120a5c0808175a53603fa01dc03b016503be00380b301fa13540778167820205969d680fe82c702cc2f385e9111a052a056c207008f19840a540298a6214d4038401f8202007c0b18006803f0a8400f814b015a428200fc4510ac608ec0ba801f0052087c02341639a4603fa0a1c4bb022d03be2ec8297005a03bc220851302be0dfc1c2920b01fd03be2a0817f0ac60e148ab814a80e7198c07f4065831602cc8b480fe807745ec07f401780761c0c2ec80651ec2443c07687a90c0e0a5c00b8f831b764b9c69e80d104a605dc8cb864b06fe3cd406b826f084a3a7a00bc2f1002e019c14b85d90c9e158c7bf803104da115c8f585cc807701940b185d90c0e005c14b8f830a821164a078073129a1bec049814301de3d843db803b0b3210fa0b1c2970c9e15a41c08179048101ce2ec82970a8236ec22c80730d1a00ac28b840b1f2d05867b2814a82bb04d404f415ba48201420a4c329064e02ea09bc08f206202c2063c117045622c203fc2970bbe46a40638297070a06a4618814b00ce1554112807f0292) (ReplayFast.packedGroup 6 0x1c46f84059804e00cc08182a1015e02948b98045026500ce1f8802700b2003403980b501fa002401980f0801300240654033816a00cc2ed81510b0101ce02c8073004e0034059810100a24fe40c5407380b2003403985df00ee01d403cc3f107ea090c033407787e2472203ac0d9026a0312039c059000201cc07180c11ab613840aa80b080e700041f8806f00e30894115921700cd01be0a4833e80b301bc038802700b20194925805080cb023403281eb0a62153202cc027031601646ad804502d501c603780270196022407e892f008a02d2037c013004e005c2ef807100de0074097809e80df009c00b8d5b004e005c2ef806e80e3004c01380170bbe05ac6ad806f826a2012034c531030d018670387df02be063202ed173020d014e1f883f500a5016e09c8d5a80a73774033404f8176027c8ae80b480931b648c2403da6b2004a010c139206203ea009c00500fe004414b817f25e63dfc1bf83390026008405f806f0bbe0c4c4a64021a5e617ec37e830700c2366a009c5fb052e3b242048703063200f4010816e800b00440098385009200140a583e70662014c048404980d2004c9438011052e1764024910f129a013c19a87b7080a0bbc2e684770d1a016a024c06900260b9c1c28011052e009c13680170c9e25842f380490d0a017406540698026004414b87031b36084c93f917103ae09dc13a810f01ad004e008829702fe4bcc1bd837f0b8212bc009804d852e0dec19b833925e605fc257837f00c201340ba80210142109a010c0a700421dfa026c29706f60ce4979817f095e0dfc2ec804d26fe34f40bc894c80c30a5c1bd833906fe05fc05f809326fe05c43db40138e06366c1348d3d0622004c32782970bb2173c0268175075a39ba02ec12d0321014e0088017009204b4818809d01f501260248106808b0004022401b8156006c0a290308093026c045807d01490116022804900360d14112822b005d012600d833d021100fe08d812d0219006e013801b007e01242f39368809302cc07f86630d061a141c2801b007e1a2c71b80b3031600a404388f70091006e00d808d0056062a023c5e7030100ae0f3805080370234059818b008e02b4029853100a204240c7918f02be00ac00d800680a702cc0df854f022e01cc03840479f42062a022c027017100fe07f80b30cc600fa021c30f032500fe059810300d2494c03240358aaa15d42b8814680674e7c033401f811e0d9c05981bf003e062a018d29b275a0a24016402382be058c73c81008003003c2ea8000803b027c09680b4802b02dc00e867d0002008c00a80d48047009c33e80010062037401180b302b2089489c813b019e019c0e491b301c500c605b801d0cfa000400ac13b002900ae019818a802b1a1c02386870c66005200ec027016e007429a867d000205ac091838b0316078c1d981c91be20a8c073401d804e032c05b803f0165005633e850d02a61a22000c015001a003c1228000802b003c2ae802b006a007400a80fb0cc608fc0914015805600d400e800d09aa0054055815503d90056007855d002a0bdc89c8225049208dc155828902ae173c3eb8ddc803b003c06780270be602ca006c011001a003e01380310056005403380350086007402285750456003a022c63900ba01d200ec031006a009c012801d00ce05041fa8045022900c6013801500ce007401280110ba600c4334842500c20c9402940618ac6169c2d082650b7a3dea029c05300c201d6059822b02b1012e03080668087007403380150246010c0c54031829601dc02582f71f2a00c41158136809706fc0948f228067050c0df401d804a009c028801100ea00740258033001e062c07e867d09d2047c909815f02c635dc29a80b28067009c028803300970054025806680eb014400a80670ba600d4921800e803b009c0288067002a00740ef81f903f6139c0a5812700ea3c8c0c58117249a06fa03ac067028204ac03a401d803a009c028801500ce01e4025c14100ea04ac025407980f200ce0338033002901e6013800f01fa19f491f90af02c501d600a806721920502012c5d70049018603a8061037d01d61158fa31f4e0fd4079406981fe0e3c08140638bd2052a030c10305ee382c07f4053822e031c19f4037804e040a017d13900cd00560088015005e00dc45880f1001a019c1fa90af00a500be031801100c2038c02980f1002a039c09e852d005d018e00880e300a6152c07340618022014c2eb88b10baa019c8e880f080a7004401585d500ce03c42eb88b107ea005405b805f027a058c056857d02f5005600880e301ca039c00a802b0a6a427c0584015802203942ea801100ce038c0588015004e023a022c01100860114071404380a646cc1d780430cea00ac06781fd033501762a98631047d014e1158fa302320fd47d34035802203c401380fd006a019c025c22b007500d601a814b004e03f4860822500773e8c0794035807601ec0658661006900ee00880f1004e03f4065802b001a002c0338535007649b49224035801600ac06585351d090006012802b000219dc01a804b019601ec08d80f30a6a198c341854f23ce179c2f4802d03be0e140a5837d07a60f547b2864b07ad012e007802b007f408402840398a6a459c0e081531ae900d601c800e804b14b40128035006e000201ac011006a)) (q (ReplayFast.packedGroup 5 0x4ac0284013804e03fc0068001004e04040c58003000a004c0594007800a009c00680010006001c059818b020203fc009cd23016e017a006c027021200340138003000a015c0228007020202cc04680ff278a14c4030400d804e0424002800300ae009c003808d010e062c004c02b0329001e002800300ae01140c24005800e01140558005004a00f41128027009206fa003c1ed017a01ec02e80bd000a001c00c81ec800f001c03380bd004e06fc0a38df0800f001405e8027037e2cb46f84005804e01ec08981bf00a6429c0284003800e00240f6800d0006001c00481451ab6001405e400d800e000c00d8009801a0cf40018021002600240068003002a454c04d40158006004c006807d029a0d12009c009000600340098045044a0cf400a9173228a03041f88b73029d005604d809f1b1a0412009c00d0006004c2ec801502ba026a00ac00d001204b48a34009802a0894004800d00060224003800501e20624017401580760032004c00d067a02d400480ca801b00dc0138003006500260578003011224bc07e400380020024003806b0276001c00b800900b2003400180230155000e00380090292005c09d8059001a018c06780b105ee323c1db929325d2052c0da800308ba01042eb805500721bac1a24003802e001c004833d029204ec02c800d00c6033c05892e902be4a9414492930296005408c805b0cb201940258f070b5e000a032c119015a05ec22080df00a61d62031c13b001a01f40cb80e2801b048407d80dd01ca198c02d81150cc60034031868480b71a142f385e91df6052c1448563264e1744033844107ea103485640598276001c00b800900b2048407d80dd0cc61a142f385e91df63a2c0a540598276005c00480150609008e03680ea802f002400380bd026602ec03e80d4801300240008027020100260138008801b198c34285e725360a2464b4009802e040c07f8007037e0e1c7f9808e800f009c00380090166062c0198015001a040407f8d23213e008c034403380ca062a004c0331be200cc1b3813b0012001c7028efb1ab60ed41d982a301c6039c0588d231dce3e62019c0070066016400680b502d6429c02d405980120114019807101690026003803300260024853805900b605aa038d145013d016e06a80bb0276427c8bd90311f3204c470583b50a6e04940d94059800e004c2ef813b039100260098007001202d2003c0fb004e02bc06e80590266048c01983931a463bd49e280ad02be14c400380b7027213a202cc013008900ce01380330206016407280130266016c019805901ca02bc03b807902290166019802702060fc402c800d0266) (q (ReplayFast.packedGroup 3 0x457406f400f8002011419e80050c0e0a5c2ec800f100a053401686630d061a140148385007e013425d8bb31b35003e0018043008900361508045000e0004027400780020cf40848d5a8003000494a805100ce00040088007016a003406283f5214d00360008011000e02d4001830f0dc608949238050800f000400c93b70002000c18780050bb23f7c764829322c60a2477d8e0d070a057c00381df034a014464780cb0016046c6a480a2800f0f5433b871e8003001c1d4800100dd001e007806f001e019c11580c101e2323c02840058006001402b800d0002004c00380f1016a37c4112822b1df2019a003c013000e) (ReplayFast.packedGroup 2 0x1380010006011400380ff00020014303806700060114080801f0166050401a814b008e4eb2003c0270002040400280b30baa00c407f4003812e0006006800700160304001816b0002027c00e806f044a3f7c042800880170004007800b1132)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30812 : (runProg 6 (evenMask 217) (s30812,get4 s30812 0) p30812).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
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
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h69 h84 h91 h94 h100 h107 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u100 Z2270 100) 107) 108)
  have u112 := (R u108 (R u107 (R u100 Z2273 100) 107) 108)
  have u124 := (R u108 (R u107 (R u100 Z2276 100) 107) 108)
  have u76 := (R u108 (R u107 (R u100 Z2277 100) 107) 108)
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s30812 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4768 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z807 u76 76) u112 112),(R (R (R Z5852 u112 112) u124 124) u127 127),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨(R u100 Z1739 100),(R Z7238 u28 28),(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u117 Z2863 117)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4986,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z6250,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1971,(R Z7459 u116 116),Z1971,Z1971⟩,Z3231⟩,⟨⟨(R u1 Z389 1),(R (R Z5401 u112 112) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1208 u20 20),Z6654,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u107 Z2233 107),(R Z7760 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3506⟩,⟨⟨(R Z650 u69 69),(R (R Z5586 u124 124) u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6912,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R Z2612 u116 116),Z4058⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z4812 u76 76) u91 91) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),Z5974,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1794 100),Z7272,(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2920⟩,⟨⟨Z292,Z5048,Z292,Z292⟩,⟨Z1076,Z6358,Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z7547,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3327⟩,⟨⟨Z443,(R (R Z5429 u91 91) u124 124),Z443,Z443⟩,⟨Z1228,Z6753,Z1228,Z1228⟩,⟨(R Z2344 u125 125),Z7831,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3635⟩,⟨⟨Z689,(R Z5645 u124 124),Z689,Z689⟩,⟨Z1582,(R Z7014 u116 116),Z1582,Z1582⟩,(R Z2660 u116 116),(R Z4338 u91 91)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4866 u76 76) u106 106) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z902 84),Z6054,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1871,Z7352,Z1871,Z1871⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z321 71),(R Z5246 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1126 u94 94),Z6466,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2055 u36 36),(R Z7633 u28 28),(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3385⟩,⟨⟨(R Z491 u106 106),(R (R Z5491 u91 91) u112 112),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6819 u28 28),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R Z2427 u43 43),Z3694⟩,⟨⟨(R u7 Z720 7),(R (R Z5766 u106 106) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1640,Z7109,Z1640,Z1640⟩,(R u117 Z2757 117),(R (R Z4561 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4902 u76 76) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z944 84),Z6150,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1928,(R Z7421 u116 116),Z1928,Z1928⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z341 7),(R (R Z5326 u91 91) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1163 71),(R Z6558 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2145,(R Z7703 u116 116),Z2145,Z2145⟩,Z3445⟩,⟨⟨Z609,Z5516,Z609,Z609⟩,⟨(R (R Z1366 u28 28) u155 155),Z6888,(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,(R u121 Z2542 121),Z3850⟩,⟨⟨Z765,Z5823,Z765,Z765⟩,⟨(R u1 Z1674 1),(R Z7192 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u126 Z2815 126),Z4698⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4783 u76 76) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R Z5860 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1751 100),Z7243,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2884⟩,⟨⟨Z268,(R Z5018 u106 106),Z268,Z268⟩,⟨Z1023,Z6298,Z1023,Z1023⟩,⟨Z1975,(R Z7472 u116 116),Z1975,Z1975⟩,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨(R u1 Z398 1),(R Z5406 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1213 84),(R Z6702 u116 116),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2295,(R (R Z7768 u28 28) u116 116),Z2295,Z2295⟩,Z3545⟩,⟨⟨Z654,(R Z5612 u106 106),Z654,Z654⟩,⟨Z1555,Z6937,Z1555,Z1555⟩,Z2623,(R Z4227 u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4821 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,(R Z5990 u28 28),Z873,Z873⟩,⟨(R u107 Z1808 107),Z7278,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R Z2927 u116 116)⟩,⟨⟨(R Z296 u69 69),(R Z5198 u106 106),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1088,Z6382,Z1088,Z1088⟩,⟨(R u71 Z2013 71),(R Z7578 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3353⟩,⟨⟨Z453,(R Z5438 u91 91),Z453,Z453⟩,⟨(R u57 Z1242 57),(R Z6769 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u126 Z2382 126),Z3645⟩,⟨⟨(R Z699 u94 94),(R (R Z5715 u106 106) u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1603 u127 127),Z7042,(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R Z2664 u116 116),(R Z4359 u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4884 u76 76) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z906 84),Z6082,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1899,(R (R Z7360 u28 28) u116 116),Z1899,Z1899⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z329 71),(R (R Z5275 u106 106) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),Z6502,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2068 100),(R Z7647 u28 28),(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z3412⟩,⟨⟨Z499,(R Z5496 u91 91),Z499,Z499⟩,⟨Z1317,(R Z6843 u28 28),Z1317,Z1317⟩,Z2463,Z3754⟩,⟨⟨(R u71 Z733 71),(R Z5774 u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1650,Z7123,Z1650,Z1650⟩,(R (R u117 Z2766 117) u125 125),(R Z4642 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4935 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z997 84),Z6174,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z7439,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u71 Z361 71),(R Z5350 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),Z6574,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R Z7734 u28 28),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,Z3469⟩,⟨⟨Z628,(R (R Z5549 u106 106) u124 124),Z628,Z628⟩,⟨Z1461,Z6892,Z1461,Z1461⟩,(R u121 (R u117 Z2550 117) 121),(R Z3967 u124 124)⟩,⟨⟨Z773,(R Z5830 u124 124),Z773,Z773⟩,⟨(R u65 Z1698 65),Z7203,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2830,(R Z4722 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4799 u76 76) u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),(R Z5867 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,(R Z7250 u28 28),Z1765,Z1765⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨Z284,(R Z5034 u124 124),Z284,Z284⟩,⟨Z1051,Z6318,Z1051,Z1051⟩,⟨(R u7 Z1984 7),(R Z7491 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3318⟩,⟨⟨(R u65 Z422 65),(R Z5411 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1220 84),Z6719,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z7780 u116 116),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3550⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5630 u124 124),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1563,(R Z6980 u116 116),Z1563,Z1563⟩,(R Z2638 u179 179),Z4271⟩⟩,⟨⟨⟨Z35,(R Z4832 u76 76),Z35,Z35⟩,⟨(R Z888 u20 20),Z6006,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z7297 u28 28),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z305 7),(R Z5211 u91 91),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1103,(R Z6410 u28 28),Z1103,Z1103⟩,⟨(R u71 Z2021 71),(R Z7590 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3372⟩,⟨⟨Z462,(R (R Z5462 u91 91) u124 124),Z462,Z462⟩,⟨(R u121 Z1268 121),Z6786,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2401,Z3661⟩,⟨⟨(R Z704 u94 94),Z5740,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1614,(R Z7058 u28 28),Z1614,Z1614⟩,Z2677,(R (R Z4367 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4889 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z915,Z6114,Z915,Z915⟩,⟨(R u117 Z1905 117),Z7377,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z5301 u124 124),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1141 7),Z6522,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2080 u112 112),Z7668,(R Z2080 u112 112),(R Z2080 u112 112)⟩,Z3422⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z5501 u91 91) u124 124),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R Z1337 u94 94),Z6851,(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),Z3793⟩,⟨⟨(R u71 Z742 71),(R Z5780 u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1654 u94 94),Z7138,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R (R u117 Z2771 117) u125 125),(R (R Z4666 u112 112) u124 124)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4952 u91 91),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z1002 84),Z6198,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1953,(R Z7446 u28 28),Z1953,Z1953⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z365 71),(R Z5371 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1182,Z6610,Z1182,Z1182⟩,⟨(R u108 (R u107 Z2220 107) 108),(R (R Z7739 u28 28) u116 116),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3488⟩,⟨⟨Z635,(R (R Z5571 u112 112) u127 127),Z635,Z635⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6896,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z3990 u76 76) u91 91)⟩,⟨⟨Z779,(R (R Z5837 u124 124) u127 127),Z779,Z779⟩,⟨Z1712,Z7210,Z1712,Z1712⟩,Z2843,(R (R Z4731 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4807 u76 76) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),Z5958,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1790 u36 36) u43 43),(R Z7256 u28 28),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,Z2908⟩,⟨⟨Z288,(R (R Z5041 u112 112) u127 127),Z288,Z288⟩,⟨(R u117 Z1062 117),(R Z6342 u116 116),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1992 7),(R Z7522 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3322⟩,⟨⟨(R u65 Z430 65),(R (R Z5421 u91 91) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1224,Z6739,Z1224,Z1224⟩,⟨Z2332,Z7820,Z2332,Z2332⟩,Z3609⟩,⟨⟨Z680,Z5638,Z680,Z680⟩,⟨Z1574,(R Z6994 u28 28),Z1574,Z1574⟩,Z2656,(R Z4306 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4837 u76 76) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z895,Z6026,Z895,Z895⟩,⟨(R u100 Z1857 100),Z7327,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z316 7),(R Z5233 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1114,(R Z6442 u116 116),Z1114,Z1114⟩,⟨Z2030,(R (R Z7595 u28 28) u116 116),Z2030,Z2030⟩,Z3378⟩,⟨⟨(R Z487 u76 76),(R (R (R Z5472 u91 91) u106 106) u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u121 Z1280 121),Z6795,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2411,Z3689⟩,⟨⟨(R u7 Z713 7),(R Z5745 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z7077,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R u117 Z2746 117),(R Z4466 u127 127)⟩⟩,⟨⟨⟨Z87,(R Z4895 u76 76),Z87,Z87⟩,⟨(R Z940 u20 20),(R Z6130 u28 28),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u117 Z1914 117),Z7402,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3018⟩,⟨⟨(R u7 Z337 7),(R Z5311 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),(R Z6538 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7691 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3428⟩,⟨⟨Z557,(R (R (R Z5508 u91 91) u124 124) u127 127),Z557,Z557⟩,⟨(R (R Z1362 u28 28) u155 155),Z6884,(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,(R Z2530 u53 53),Z3818⟩,⟨⟨(R u71 Z749 71),(R (R Z5787 u106 106) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1659,Z7157,Z1659,Z1659⟩,(R u126 (R u117 Z2807 117) 126),Z4682⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4966,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1010 84),Z6214,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1963,(R Z7452 u28 28),Z1963,Z1963⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z369 71),(R (R Z5380 u106 106) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1202,Z6634,Z1202,Z1202⟩,⟨(R u108 (R u107 Z2224 107) 108),(R (R Z7752 u28 28) u116 116),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3500⟩,⟨⟨Z644,Z5578,Z644,Z644⟩,⟨Z1490,Z6903,Z1490,Z1490⟩,(R Z2607 u116 116),(R (R Z4041 u76 76) u124 124)⟩,⟨⟨Z787,(R (R Z5842 u112 112) u127 127),Z787,Z787⟩,⟨(R Z1734 u36 36),Z7226,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u117 Z2852 117),(R Z4746 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4769 u76 76) u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z809 u76 76) u112 112),Z5854,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨(R u100 Z1741 100),Z7240,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u117 Z2864 117)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4989 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z6270,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1972,(R Z7466 u116 116),Z1972,Z1972⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨(R u1 Z392 1),(R (R Z5402 u112 112) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1209 84),(R Z6666 u116 116),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u107 Z2234 107),(R (R Z7761 u28 28) u116 116),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3517⟩,⟨⟨(R Z651 u69 69),(R Z5606 u124 124),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1499 u125 125),(R Z6922 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2613,(R Z4082 u106 106)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4813 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z859,Z5978,Z859,Z859⟩,⟨(R u107 (R u100 Z1796 100) 107),Z7273,(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,Z2924⟩,⟨⟨Z293,(R Z5049 u124 124),Z293,Z293⟩,⟨Z1077,(R Z6362 u28 28),Z1077,Z1077⟩,⟨(R u71 Z2007 71),Z7551,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3328⟩,⟨⟨Z444,(R (R Z5433 u91 91) u106 106),Z444,Z444⟩,⟨Z1232,(R Z6754 u28 28),Z1232,Z1232⟩,⟨(R Z2345 u125 125),Z7834,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3641⟩,⟨⟨Z691,(R Z5646 u127 127),Z691,Z691⟩,⟨(R Z1600 u91 91),Z7016,(R Z1600 u91 91),(R Z1600 u91 91)⟩,(R Z2661 u116 116),(R Z4346 u91 91)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4867 u76 76) u106 106) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z903 84),Z6058,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1893,(R Z7353 u28 28),Z1893,Z1893⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z322 71),(R Z5266 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1127 u94 94),(R Z6486 u116 116),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u100 Z2057 100),(R Z7641 u116 116),(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z3386⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R (R (R Z5492 u91 91) u112 112) u124 124),(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z6839 u28 28),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R u107 Z2438 107),Z3696⟩,⟨⟨(R u7 Z722 7),(R (R Z5768 u106 106) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1641,Z7111,Z1641,Z1641⟩,(R u117 Z2758 117),(R (R Z4563 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4903 u76 76) u124 124) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z947 84),Z6158,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1931,(R Z7424 u28 28),Z1931,Z1931⟩,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z342 7),(R Z5333 u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),(R (R Z6562 u28 28) u116 116),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),Z7712,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,Z3446⟩,⟨⟨Z620,(R Z5519 u124 124),Z620,Z620⟩,⟨(R u84 Z1431 84),Z6889,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u121 (R u117 Z2544 117) 121),Z3854⟩,⟨⟨Z768,(R Z5826 u124 124),Z768,Z768⟩,⟨(R u65 Z1689 65),Z7195,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 Z2816 126),(R Z4702 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4796 u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z817 1),(R Z5861 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1754 100),Z7247,(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2885⟩,⟨⟨Z269,(R (R Z5019 u106 106) u124 124),Z269,Z269⟩,⟨Z1044,Z6306,Z1044,Z1044⟩,⟨Z1976,Z7473,Z1976,Z1976⟩,(R u126 Z3305 126)⟩,⟨⟨(R u65 Z415 65),(R Z5407 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1215 84),(R Z6710 u116 116),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2310,(R Z7774 u116 116),Z2310,Z2310⟩,Z3546⟩,⟨⟨Z657,(R Z5614 u106 106),Z657,Z657⟩,⟨Z1557,(R Z6944 u116 116),Z1557,Z1557⟩,Z2626,Z4243⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4823 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,Z5994,Z882,Z882⟩,⟨(R u100 Z1845 100),Z7280,(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2928⟩,⟨⟨(R Z297 u69 69),(R Z5206 u124 124),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z6394 u116 116),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2016 71),Z7579,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3355⟩,⟨⟨Z456,(R (R Z5441 u91 91) u124 124),Z456,Z456⟩,⟨(R u57 Z1244 57),Z6780,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u126 Z2384 126),Z3647⟩,⟨⟨(R Z701 u94 94),(R Z5730 u124 124),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z7043 u28 28),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,Z2667,(R (R Z4362 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4886 u76 76) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z907,(R Z6094 u116 116),Z907,Z907⟩,⟨(R u117 Z1900 117),(R Z7361 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z330 71),(R Z5290 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),Z6506,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2069 100),Z7653,(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3413⟩,⟨⟨Z514,(R (R Z5497 u91 91) u124 124),Z514,Z514⟩,⟨Z1322,(R Z6845 u28 28),Z1322,Z1322⟩,(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),Z3756⟩,⟨⟨(R u71 Z736 71),(R Z5776 u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1651,(R Z7128 u28 28),Z1651,Z1651⟩,(R (R u117 Z2767 117) u125 125),(R Z4643 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4949,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z998 84),Z6182,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z7443,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z362 71),(R Z5363 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1172 71),Z6590,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z7735 u28 28),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3470⟩,⟨⟨Z629,(R (R Z5550 u106 106) u127 127),Z629,Z629⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6893,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R u121 (R u117 Z2551 117) 121),(R Z3974 u76 76)⟩,⟨⟨Z774,(R Z5831 u127 127),Z774,Z774⟩,⟨(R u65 Z1703 65),Z7204,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2832,(R Z4723 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4800 u76 76) u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R (R Z5868 u124 124) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1787 u36 36) u43 43),(R Z7252 u28 28),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨Z285,(R Z5036 u112 112),Z285,Z285⟩,⟨(R u117 Z1053 117),Z6322,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1986 7),(R Z7502 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3319⟩,⟨⟨(R u65 Z424 65),(R Z5415 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1221 84),Z6720,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7789 u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3551⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5632 u112 112),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1566,(R Z6982 u28 28),Z1566,Z1566⟩,Z2651,(R Z4274 u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4833 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z891 84),Z6010,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1851 100),Z7298,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z306 7),(R (R Z5220 u91 91) u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1105,Z6414,Z1105,Z1105⟩,⟨(R u71 Z2022 71),(R Z7591 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3373⟩,⟨⟨Z466,(R (R (R Z5466 u91 91) u106 106) u112 112),Z466,Z466⟩,⟨(R u121 Z1270 121),Z6788,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2403,Z3663⟩,⟨⟨Z705,(R Z5741 u124 124),Z705,Z705⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z7059,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R (R Z2689 u20 20) u36 36),(R Z4414 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4891 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z917,Z6118,Z917,Z917⟩,⟨Z1908,Z7378,Z1908,Z1908⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z334,(R Z5302 u127 127),Z334,Z334⟩,⟨(R u7 Z1143 7),(R Z6526 u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,Z7672,Z2083,Z2083⟩,Z3424⟩,⟨⟨Z547,(R (R Z5502 u91 91) u127 127),Z547,Z547⟩,⟨(R Z1339 u94 94),Z6853,(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2507,Z3795⟩,⟨⟨(R u71 Z745 71),(R (R Z5781 u106 106) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1655 u94 94),Z7139,(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u126 (R u117 Z2800 117) 126),(R (R Z4667 u112 112) u124 124)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4953 u91 91),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1004 84),Z6202,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1954,(R Z7448 u28 28),Z1954,Z1954⟩,(R u126 Z3200 126)⟩,⟨⟨(R u71 Z366 71),(R Z5372 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1184,Z6618,Z1184,Z1184⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z7743 u28 28),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3489⟩,⟨⟨Z637,Z5574,Z637,Z637⟩,⟨Z1484,Z6898,Z1484,Z1484⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z4010 u76 76) u106 106)⟩,⟨⟨Z780,(R Z5838 u112 112),Z780,Z780⟩,⟨Z1717,Z7216,Z1717,Z1717⟩,(R Z2847 u53 53),(R Z4734 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4808 u76 76) u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),Z5962,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1791 u43 43),Z7258,(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2912⟩,⟨⟨Z289,Z5042,Z289,Z289⟩,⟨(R u117 Z1064 117),Z6346,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1993 7),(R Z7524 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3323⟩,⟨⟨(R u65 Z431 65),(R (R Z5424 u91 91) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1225 84),Z6743,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2336,Z7822,Z2336,Z2336⟩,Z3613⟩,⟨⟨Z683,(R Z5641 u124 124),Z683,Z683⟩,⟨Z1577,(R Z6996 u28 28),Z1577,Z1577⟩,Z2657,(R Z4307 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4856 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z897,Z6030,Z897,Z897⟩,⟨(R u108 (R u100 Z1859 100) 108),Z7331,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z317 7),(R Z5234 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1118,Z6446,Z1118,Z1118⟩,⟨Z2044,(R Z7596 u28 28),Z2044,Z2044⟩,Z3380⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z5486 u91 91) u124 124),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R Z1282 u91 91),(R Z6796 u28 28),(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R Z2423 u43 43),Z3690⟩,⟨⟨(R u7 Z714 7),(R Z5746 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1637,(R Z7080 u116 116),Z1637,Z1637⟩,(R u117 Z2748 117),Z4531⟩⟩,⟨⟨⟨Z88,(R (R Z4896 u76 76) u124 124),Z88,Z88⟩,⟨(R Z941 u20 20),Z6134,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1919 u69 69),(R Z7409 u116 116),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z338 7),(R (R Z5312 u124 124) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1149 7),(R Z6542 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7692 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3430⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z5511 u106 106),(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨(R (R Z1363 u28 28) u155 155),Z6885,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,(R u121 Z2535 121),Z3823⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5788 u106 106) u124 124) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1663 1),Z7164,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 Z2809 126),Z4683⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4977 u124 124),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z1013 84),(R Z6226 u116 116),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1965,Z7454,Z1965,Z1965⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z370 71),(R (R Z5381 u106 106) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1203 u20 20),Z6642,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z7753 u28 28),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3501⟩,⟨⟨(R Z646 u69 69),(R Z5579 u124 124),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6905,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R Z2608 u116 116),(R (R Z4042 u76 76) u124 124)⟩,⟨⟨Z798,(R Z5844 u112 112),Z798,Z798⟩,⟨(R Z1735 u36 36),Z7227,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u117 Z2854 117),(R Z4748 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4774 u76 76) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z5855 u124 124),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1744,Z7241,Z1744,Z1744⟩,(R Z2876 u127 127)⟩,⟨⟨Z247,(R Z4990 u127 127),Z247,Z247⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z6286 u116 116),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1973,Z7468,Z1973,Z1973⟩,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨(R u1 Z395 1),Z5403,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1210,(R Z6682 u116 116),Z1210,Z1210⟩,⟨(R u107 Z2235 107),(R Z7762 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3519⟩,⟨⟨Z652,(R (R Z5610 u106 106) u112 112),Z652,Z652⟩,⟨Z1553,Z6923,Z1553,Z1553⟩,Z2619,(R Z4115 u124 124)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4819 u76 76) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,Z5982,Z864,Z864⟩,⟨(R u107 (R u100 Z1799 100) 107),Z7275,(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,(R Z2925 u116 116)⟩,⟨⟨(R Z294 u69 69),(R Z5054 u124 124),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1079,Z6370,Z1079,Z1079⟩,⟨(R u71 Z2010 71),(R Z7568 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3351⟩,⟨⟨Z450,(R (R Z5436 u91 91) u112 112),Z450,Z450⟩,⟨Z1235,Z6759,Z1235,Z1235⟩,(R Z2346 u125 125),Z3642⟩,⟨⟨Z693,(R Z5650 u124 124),Z693,Z693⟩,⟨(R (R Z1601 u91 91) u127 127),Z7017,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,(R Z2662 u116 116),(R Z4350 u91 91)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4881 u76 76) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z904 84),(R Z6062 u28 28),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1894 u53 53),(R Z7355 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z327 71),(R (R Z5270 u106 106) u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1128 u94 94),(R Z6494 u28 28),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2059,(R Z7643 u28 28),Z2059,Z2059⟩,Z3388⟩,⟨⟨Z493,(R (R (R Z5493 u91 91) u112 112) u127 127),Z493,Z493⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6840 u28 28),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R u107 Z2440 107),Z3750⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5772 u106 106) u112 112) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1642,Z7113,Z1642,Z1642⟩,(R u117 Z2761 117),(R (R Z4582 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4921,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z950 84),(R Z6162 u116 116),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1937,(R Z7434 u28 28),Z1937,Z1937⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z343 7),(R Z5338 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1167 71),(R Z6566 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z7713,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,Z3447⟩,⟨⟨Z621,(R Z5520 u127 127),Z621,Z621⟩,⟨(R (R (R Z1443 u76 76) u91 91) u124 124),Z6890,(R (R (R Z1443 u76 76) u91 91) u124 124),(R (R (R Z1443 u76 76) u91 91) u124 124)⟩,(R u121 Z2547 121),Z3866⟩,⟨⟨Z770,(R Z5827 u127 127),Z770,Z770⟩,⟨(R u65 Z1692 65),Z7197,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 Z2818 126),(R Z4703 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4797 u76 76) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),(R (R Z5862 u124 124) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1757,(R Z7248 u28 28),Z1757,Z1757⟩,Z2888⟩,⟨⟨Z270,(R (R Z5020 u106 106) u127 127),Z270,Z270⟩,⟨(R Z1046 u53 53),(R Z6310 u28 28),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1977,(R Z7477 u116 116),Z1977,Z1977⟩,(R (R (R Z3315 u112 112) u124 124) u127 127)⟩,⟨⟨(R u65 Z418 65),Z5409,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1217,Z6713,Z1217,Z1217⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7776,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3547⟩,⟨⟨Z663,(R (R Z5615 u106 106) u124 124),Z663,Z663⟩,⟨Z1558,(R Z6957 u116 116),Z1558,Z1558⟩,Z2632,(R Z4247 u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4824 u76 76) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z885 u20 20),Z5998,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z7285 u116 116),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,(R Z2929 u116 116)⟩,⟨⟨(R Z298 u69 69),(R Z5208 u91 91),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6398,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2018 71),(R Z7588 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3357⟩,⟨⟨Z459,(R (R Z5442 u91 91) u127 127),Z459,Z459⟩,⟨(R u57 Z1248 57),(R Z6783 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u126 Z2394 126),Z3649⟩,⟨⟨(R Z702 u94 94),(R (R Z5736 u112 112) u124 124),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1605 u91 91) u127 127),Z7048,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,Z2668,(R (R Z4363 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4887 u76 76) u112 112) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z909,Z6102,Z909,Z909⟩,⟨Z1902,Z7367,Z1902,Z1902⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z331 71),(R (R Z5296 u112 112) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),Z6510,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2072,(R Z7658 u116 116),Z2072,Z2072⟩,Z3415⟩,⟨⟨(R Z515 u43 43),(R (R Z5498 u91 91) u127 127),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1328,(R (R Z6846 u28 28) u116 116),Z1328,Z1328⟩,(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),Z3757⟩,⟨⟨(R u71 Z739 71),(R (R Z5777 u106 106) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1652,(R Z7130 u28 28),Z1652,Z1652⟩,(R (R u117 Z2769 117) u125 125),(R Z4651 u112 112)⟩⟩,⟨⟨⟨Z141,(R Z4950 u124 124),Z141,Z141⟩,⟨(R u84 Z999 84),Z6190,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1951,(R Z7444 u28 28),Z1951,Z1951⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z363 71),Z5367,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1174 71),(R Z6594 u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z7736 u28 28),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3471⟩,⟨⟨Z631,(R Z5564 u124 124),Z631,Z631⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6894,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2560,(R Z3982 u76 76)⟩,⟨⟨Z777,(R Z5835 u124 124),Z777,Z777⟩,⟨(R u65 Z1704 65),(R Z7205 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2834,(R Z4726 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4802 u76 76) u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R (R Z5872 u124 124) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1788 u36 36),(R Z7254 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨Z286,(R Z5037 u112 112),Z286,Z286⟩,⟨(R u117 Z1056 117),Z6330,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1987 7),(R Z7510 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3320⟩,⟨⟨(R u65 Z427 65),(R Z5416 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1222,Z6737,Z1222,Z1222⟩,⟨Z2325,Z7797,Z2325,Z2325⟩,Z3606⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z5636 u112 112) u124 124),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1571,(R Z6990 u116 116),Z1571,Z1571⟩,Z2652,(R Z4287 u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4835 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z892 84),Z6018,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z7310 u28 28),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z314 7),(R (R Z5221 u91 91) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1108,Z6422,Z1108,Z1108⟩,⟨(R u71 Z2023 71),(R Z7592 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3375⟩,⟨⟨Z472,(R (R Z5468 u91 91) u106 106),Z472,Z472⟩,⟨(R u121 Z1271 121),(R Z6791 u116 116),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2404,Z3666⟩,⟨⟨(R u7 Z707 7),(R Z5742 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z7072 u28 28),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R (R Z2691 u20 20) u36 36),(R Z4415 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4892 u76 76) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z935,Z6122,Z935,Z935⟩,⟨(R u117 Z1909 117),Z7382,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z335 7),(R Z5305 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),Z6530,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2089 57),(R Z7688 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3425⟩,⟨⟨Z548,(R (R Z5506 u91 91) u124 124),Z548,Z548⟩,⟨(R Z1340 u94 94),(R Z6854 u116 116),(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R u57 Z2509 57),Z3799⟩,⟨⟨(R u71 Z746 71),(R (R Z5782 u106 106) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1656 u94 94),Z7142,(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R u126 (R u117 Z2803 117) 126),(R (R Z4670 u112 112) u127 127)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4964 u91 91) u124 124),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1007 84),Z6206,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1957,(R Z7450 u28 28),Z1957,Z1957⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z367 71),(R (R Z5375 u106 106) u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1191,(R Z6622 u116 116),Z1191,Z1191⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z7748 u28 28),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3491⟩,⟨⟨Z638,(R Z5575 u124 124),Z638,Z638⟩,⟨Z1485,(R Z6899 u116 116),Z1485,Z1485⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z4026 u76 76)⟩,⟨⟨Z782,(R Z5840 u112 112),Z782,Z782⟩,⟨Z1729,(R Z7217 u28 28),Z1729,Z1729⟩,(R Z2848 u53 53),(R (R Z4736 u76 76) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4810 u76 76) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),Z5966,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1792 100),Z7259,(R u100 Z1792 100),(R u100 Z1792 100)⟩,Z2913⟩,⟨⟨Z290,Z5044,Z290,Z290⟩,⟨(R u117 Z1067 117),Z6350,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1995 7),Z7532,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3324⟩,⟨⟨Z436,(R Z5425 u91 91),Z436,Z436⟩,⟨(R u84 Z1226 84),(R Z6746 u116 116),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2339,Z7824,Z2339,Z2339⟩,Z3632⟩,⟨⟨Z685,(R Z5642 u127 127),Z685,Z685⟩,⟨Z1579,Z7002,Z1579,Z1579⟩,Z2658,(R Z4326 u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4857 u76 76) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z899,Z6038,Z899,Z899⟩,⟨(R u108 (R u100 Z1862 100) 108),Z7332,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u71 Z319 71),(R Z5237 u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1121,Z6450,Z1121,Z1121⟩,⟨(R Z2052 u36 36),Z7600,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3382⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R (R Z5487 u91 91) u127 127),(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨Z1288,(R Z6808 u28 28),Z1288,Z1288⟩,Z2425,Z3691⟩,⟨⟨(R u7 Z716 7),(R Z5750 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1638,Z7084,Z1638,Z1638⟩,(R u117 Z2749 117),(R Z4546 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4897 u76 76) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z942 u20 20),Z6138,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1924,(R Z7413 u28 28),Z1924,Z1924⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z339 7),(R Z5324 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),(R Z6546 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2126 121),(R Z7694 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3441⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z5514 u112 112),(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨(R (R Z1364 u28 28) u155 155),Z6886,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,(R u121 (R u117 Z2538 117) 121),Z3824⟩,⟨⟨Z754,(R Z5818 u112 112),Z754,Z754⟩,⟨(R u1 Z1666 1),Z7177,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 Z2812 126),(R Z4687 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4978 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1017 84),Z6230,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1966,Z7456,Z1966,Z1966⟩,(R u126 Z3207 126)⟩,⟨⟨Z386,(R Z5395 u124 124),Z386,Z386⟩,⟨(R Z1205 u20 20),(R Z6646 u116 116),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u107 Z2226 107),(R Z7754 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3503⟩,⟨⟨(R Z647 u69 69),(R Z5580 u127 127),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6906,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R Z2610 u116 116),(R (R Z4043 u76 76) u124 124)⟩,⟨⟨(R Z805 u76 76),(R (R Z5845 u112 112) u124 124),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1736 u36 36),Z7231,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u117 Z2855 117),(R (R Z4749 u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4782 u76 76) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z811,(R Z5856 u127 127),Z811,Z811⟩,⟨(R u100 Z1750 100),Z7242,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2878⟩,⟨⟨Z267,(R Z5010 u124 124),Z267,Z267⟩,⟨(R (R u84 Z1022 84) u116 116),Z6294,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1974,Z7469,Z1974,Z1974⟩,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨(R u1 Z396 1),Z5405,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1212,Z6686,Z1212,Z1212⟩,⟨(R u107 Z2241 107),(R (R Z7766 u28 28) u116 116),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3524⟩,⟨⟨Z653,(R Z5611 u106 106),Z653,Z653⟩,⟨Z1554,(R Z6936 u28 28),Z1554,Z1554⟩,Z2620,Z4211⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4820 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z869,Z5986,Z869,Z869⟩,⟨(R u107 Z1805 107),Z7277,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R Z2926 u116 116)⟩,⟨⟨(R Z295 u69 69),(R (R Z5056 u124 124) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1082,Z6374,Z1082,Z1082⟩,⟨(R u71 Z2012 71),Z7569,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3352⟩,⟨⟨Z452,(R Z5437 u91 91),Z452,Z452⟩,⟨(R u57 Z1239 57),(R Z6762 u116 116),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2347 u125 125),Z3644⟩,⟨⟨Z696,(R (R Z5652 u124 124) u127 127),Z696,Z696⟩,⟨(R (R Z1602 u91 91) u127 127),Z7021,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,(R Z2663 u116 116),(R Z4358 u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4883 u76 76) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z905 84),Z6074,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1897 u53 53),(R Z7357 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z328 71),(R Z5274 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1129,Z6498,Z1129,Z1129⟩,⟨(R u100 Z2062 100),(R Z7645 u28 28),(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z3390⟩,⟨⟨Z496,(R Z5494 u91 91),Z496,Z496⟩,⟨Z1316,(R Z6841 u28 28),Z1316,Z1316⟩,(R (R Z2451 u112 112) u127 127),Z3753⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5773 u106 106) u112 112) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1649,Z7119,Z1649,Z1649⟩,(R u117 Z2764 117),(R (R Z4583 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4927 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z969 u91 91),Z6166,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7435,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R Z3043 u43 43)⟩,⟨⟨(R u7 Z344 7),(R Z5342 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1169 71),Z6570,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7717,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3449⟩,⟨⟨Z625,(R Z5540 u124 124),Z625,Z625⟩,⟨Z1447,(R Z6891 u28 28),Z1447,Z1447⟩,(R u121 Z2548 121),Z3868⟩,⟨⟨Z771,Z5829,Z771,Z771⟩,⟨(R u65 Z1695 65),(R Z7200 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2825,(R Z4707 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4798 u76 76) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z833 u145 145),(R Z5866 u124 124),(R Z833 u145 145),(R Z833 u145 145)⟩,⟨(R Z1763 u106 106),(R Z7249 u28 28),(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2897⟩,⟨⟨Z271,Z5031,Z271,Z271⟩,⟨(R Z1049 u53 53),Z6314,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1981 7),Z7482,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3317⟩,⟨⟨(R u65 Z421 65),(R Z5410 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1219 84),Z6717,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7777,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3548⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z5616 u106 106) u127 127),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1560,(R Z6961 u28 28),Z1560,Z1560⟩,(R Z2636 u179 179),(R Z4254 u91 91)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4825 u76 76) u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z887 u20 20),Z6002,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1848 100),Z7286,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R Z2930 u116 116)⟩,⟨⟨(R u7 Z304 7),(R Z5209 u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6406,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2019 71),(R Z7589 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3359⟩,⟨⟨Z461,(R Z5459 u91 91),Z461,Z461⟩,⟨(R u57 Z1253 57),Z6784,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R (R Z2396 u106 106) u112 112),Z3651⟩,⟨⟨(R Z703 u94 94),Z5738,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1606,(R Z7051 u116 116),Z1606,Z1606⟩,Z2671,(R (R Z4366 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4888 u76 76) u112 112) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z910,Z6110,Z910,Z910⟩,⟨(R u117 Z1903 117),(R Z7375 u116 116),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z332 71),Z5298,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),Z6514,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2075 100),Z7667,(R u100 Z2075 100),(R u100 Z2075 100)⟩,Z3417⟩,⟨⟨(R Z519 u43 43),(R Z5500 u91 91),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1336 u94 94),(R Z6847 u28 28),(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),Z3765⟩,⟨⟨(R u71 Z740 71),(R (R Z5778 u106 106) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1653 u94 94),(R Z7132 u28 28),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R (R u117 Z2770 117) u125 125),(R Z4654 u112 112)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4951 u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1001 84),(R Z6194 u28 28),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1952,(R Z7445 u28 28),Z1952,Z1952⟩,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z364 71),Z5368,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1175 71),Z6602,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z7738 u28 28),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3472⟩,⟨⟨Z632,(R (R Z5570 u112 112) u124 124),Z632,Z632⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6895,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,Z2576,(R Z3986 u76 76)⟩,⟨⟨Z778,(R Z5836 u127 127),Z778,Z778⟩,⟨Z1706,Z7208,Z1706,Z1706⟩,Z2842,(R (R Z4730 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4806 u76 76) u91 91) u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),Z5954,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1789 u36 36) u43 43),(R (R Z7255 u28 28) u116 116),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨Z287,(R (R Z5040 u112 112) u124 124),Z287,Z287⟩,⟨(R u117 Z1058 117),Z6338,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1990 7),(R Z7520 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3321⟩,⟨⟨(R u65 Z428 65),(R (R Z5417 u124 124) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1223,(R Z6738 u28 28),Z1223,Z1223⟩,⟨Z2330,Z7818,Z2330,Z2330⟩,Z3608⟩,⟨⟨Z679,(R (R Z5637 u112 112) u127 127),Z679,Z679⟩,⟨Z1572,(R Z6992 u28 28),Z1572,Z1572⟩,Z2655,Z4303⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4836 u76 76) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z894 84),(R Z6022 u116 116),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z7322 u28 28),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z315 7),Z5222,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1112,Z6430,Z1112,Z1112⟩,⟨Z2024,(R Z7594 u28 28),Z2024,Z2024⟩,Z3376⟩,⟨⟨Z483,(R (R (R Z5471 u91 91) u106 106) u124 124),Z483,Z483⟩,⟨(R u121 Z1279 121),Z6794,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2409,Z3670⟩,⟨⟨(R u7 Z710 7),Z5744,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z7073,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,(R (R Z2692 u20 20) u36 36),(R Z4462 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4893 u76 76) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z938 u20 20),Z6126,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u117 Z1911 117),(R Z7401 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u7 Z336 7),(R Z5310 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),(R Z6534 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7690 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3427⟩,⟨⟨Z551,(R (R Z5507 u91 91) u127 127),Z551,Z551⟩,⟨Z1358,(R Z6861 u116 116),Z1358,Z1358⟩,(R u57 Z2516 57),Z3800⟩,⟨⟨(R u71 Z748 71),(R (R Z5786 u106 106) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1658 u94 94),Z7152,(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R u126 (R u117 Z2806 117) 126),Z4674⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4965 u91 91) u127 127),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1008 84),Z6210,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1959,(R (R Z7451 u28 28) u116 116),Z1959,Z1959⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z368 71),(R Z5379 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1197,Z6630,Z1197,Z1197⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z7749 u28 28),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3498⟩,⟨⟨Z641,(R Z5576 u127 127),Z641,Z641⟩,⟨Z1487,Z6900,Z1487,Z1487⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z4038 u76 76)⟩,⟨⟨Z783,(R (R Z5841 u112 112) u124 124),Z783,Z783⟩,⟨Z1730,Z7222,Z1730,Z1730⟩,Z2850,(R Z4745 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4811 u76 76) u91 91) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),Z5970,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 (R u100 Z1793 100) 107),(R Z7263 u116 116),(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,Z2914⟩,⟨⟨Z291,(R Z5045 u124 124),Z291,Z291⟩,⟨(R Z1070 u69 69),Z6354,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1996 7),Z7546,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3326⟩,⟨⟨Z440,(R Z5426 u91 91),Z440,Z440⟩,⟨(R u84 Z1227 84),Z6749,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2342 u125 125),Z7826,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3633⟩,⟨⟨Z687,Z5644,Z687,Z687⟩,⟨Z1581,(R Z7007 u116 116),Z1581,Z1581⟩,Z2659,(R (R Z4330 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4865 u76 76) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z901 84),Z6046,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R u100 Z1867 100) u116 116),Z7346,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z320 71),(R Z5245 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1124 u94 94),(R Z6454 u28 28),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2053 u36 36),Z7613,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3384⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R (R Z5488 u91 91) u112 112),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6818,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R Z2426 u43 43),Z3692⟩,⟨⟨(R u7 Z719 7),(R (R Z5752 u124 124) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1639,(R Z7097 u28 28),Z1639,Z1639⟩,(R u117 Z2755 117),(R Z4547 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4901 u76 76) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,Z6142,Z943,Z943⟩,⟨Z1925,Z7416,Z1925,Z1925⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z340 7),(R (R Z5325 u91 91) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),(R Z6550 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),(R Z7696 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3443⟩,⟨⟨Z599,Z5515,Z599,Z599⟩,⟨(R (R Z1365 u28 28) u155 155),Z6887,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,(R u121 Z2541 121),Z3825⟩,⟨⟨Z758,(R (R Z5821 u112 112) u124 124),Z758,Z758⟩,⟨(R u1 Z1672 1),Z7189,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 Z2813 126),(R Z4690 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4985,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z6246,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1969,Z7458,Z1969,Z1969⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨Z387,(R Z5396 u127 127),Z387,Z387⟩,⟨(R Z1207 u20 20),Z6650,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u107 Z2232 107),(R (R Z7757 u28 28) u116 116),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3505⟩,⟨⟨(R Z649 u69 69),(R Z5584 u124 124),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6910,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2611,(R (R Z4046 u76 76) u127 127)⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z5850 u112 112) u124 124),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R Z1738 u36 36),Z7233,(R Z1738 u36 36),(R Z1738 u36 36)⟩,Z2858,(R (R Z4750 u76 76) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30812 ok30812)
