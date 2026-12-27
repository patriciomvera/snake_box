import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s16346 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008906378532044854) (lf 155653) (lf 155653)) (node (lf 1053937981860438154) (lf 127556905664586) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 53332690034719) (lf 10201653272)) (node (node (lf 918828891648401546) (lf 963875881829974080) (lf 918828891648401546) (lf 918828891648401546)) (lf 1107989974220161174) (lf 1071985919098699946) (lf 14362001419)) (node (node (lf 118209782210711) (lf 9150566962934502342742) (lf 118209782210711) (lf 118209782210711)) (lf 954875284410613892) (lf 3187075) (lf 119856968712216)) (node (node (lf 106113677910169) (lf 90170288537626) (lf 106113677910169) (lf 106113677910169)) (lf 123709085556937) (lf 3440955) (lf 12081004596))) (node (node (node (lf 1597603) (lf 116560447045686) (lf 1597603) (lf 1597603)) (node (lf 1433647) (lf 114362363281476) (lf 1433647) (lf 1433647)) (lf 1008928926440472734) (lf 8455946251)) (node (node (lf 1140957193) (lf 116561655005256) (lf 1140957193) (lf 1140957193)) (lf 69823350956087) (lf 7449747505) (lf 16643981323)) (node (node (lf 10738671752) (lf 15033417824) (lf 10738671752) (lf 10738671752)) (lf 57729259970569) (lf 3244301) (lf 1008905279020367900)) (node (node (lf 2886000675) (lf 1310752) (lf 2886000675) (lf 2886000675)) (lf 14295916739) (lf 3342663) (lf 1008926174841929818))) (node (node (node (lf 882795696314450053) (lf 1008911876090232890) (lf 882795696314450053) (lf 882795696314450053)) (lf 16040452263) (lf 6913024067) (lf 12080021515)) (node (node (lf 14026940553) (lf 1035944476218802260) (lf 14026940553) (lf 14026940553)) (lf 35738356162593) (lf 8121147479) (lf 7822230218754297856024)) (node (node (lf 2214846491) (lf 8560172030501967134728) (lf 2214846491) (lf 2214846491)) (lf 8043708269824413548682) (lf 3244315) (lf 12885426204)) (node (node (lf 1324087980348203042) (lf 1359910) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 6376054807) (lf 3342687) (lf 954862082686664756))) (node (node (node (lf 221195) (lf 14630469690) (lf 221195) (lf 221195)) (lf 12148170899) (lf 1108016365787996326) (lf 1138746)) (node (node (lf 5704687635) (lf 8486466160781729382484) (lf 5704687635) (lf 5704687635)) (lf 614467) (lf 25233924200) (lf 105563317338136)) (node (node (lf 14966579355) (lf 130851279847436) (lf 14966579355) (lf 14966579355)) (lf 6375989323) (lf 3326247) (lf 1035945568885194780)) (node (node (lf 11879620745) (lf 127554758180906) (lf 11879620745) (lf 11879620745)) (lf 122610245066907) (lf 3539321) (lf 8043744285419708792884)))) (node (node (node (node (lf 548899) (lf 100064014319670) (lf 548899) (lf 548899)) (node (lf 103915728511147) (lf 1900648) (lf 103915728511147) (lf 103915728511147)) (lf 69825364451407) (lf 100064886702108)) (node (node (lf 1302673) (lf 9150593972437638709312) (lf 1302673) (lf 1302673)) (lf 34638576050203) (lf 8523735087) (lf 128657491320922)) (node (node (lf 7896026205551489900678) (lf 136353804124246) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 6912925763) (lf 3293443) (lf 9150593950447406153752)) (node (node (lf 123705863905425) (lf 104463939911706) (lf 123705863905425) (lf 123705863905425)) (lf 1008921229322191048) (lf 3309887) (lf 12215222326))) (node (node (node (lf 4630585349) (lf 9150566945342316298294) (lf 4630585349) (lf 4630585349)) (node (lf 3154468903) (lf 8781695136252470034526) (lf 3154468903) (lf 3154468903)) (lf 193520556818512) (lf 13691617419)) (node (node (lf 2214731785) (lf 117661166649416) (lf 2214731785) (lf 2214731785)) (lf 69823216672815) (lf 7047094321) (lf 136348771008632)) (node (node (lf 85232590831888008332066826) (lf 15436071014) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 114362699776136) (lf 3244303) (lf 98964502642716)) (node (node (lf 12013887651) (lf 8781505950983259668512) (lf 12013887651) (lf 12013887651)) (lf 14430134419) (lf 3391829) (lf 1117015864433901664))) (node (node (node (lf 1122313) (lf 105561572507706) (lf 1122313) (lf 1122313)) (lf 1369129474381430800) (lf 15504007331) (lf 864791188308672523)) (node (node (lf 188435) (lf 1035947774753685594) (lf 188435) (lf 188435)) (lf 175926222913568) (lf 8523800631) (lf 9150395792063801491480)) (node (node (lf 2080595991) (lf 6272586616372495335436) (lf 2080595991) (lf 2080595991)) (lf 114912724082829) (lf 3391773) (lf 112163608395804)) (node (node (lf 12282290339) (lf 114360350015526) (lf 12282290339) (lf 12282290339)) (lf 1108007568553951382) (lf 3514795) (lf 7822284277342989189172))) (node (node (node (lf 1269899) (lf 1916986) (lf 1269899) (lf 1269899)) (lf 103366241173668) (lf 7047274569) (lf 963875879145439243)) (node (node (lf 5704687645) (lf 9150566961834990714964) (lf 5704687645) (lf 5704687645)) (lf 1017928978064244931) (lf 17181909224) (lf 9150485864056349065240)) (node (node (lf 1318945) (lf 90170020102166) (lf 1318945) (lf 1318945)) (lf 14027448523) (lf 3178801) (lf 15033171996)) (node (node (lf 96768164659336) (lf 127555160834096) (lf 96768164659336) (lf 96768164659336)) (lf 990912328639266970) (lf 3359103) (lf 963869284760207412)))) (node (node (node (node (lf 1335429) (lf 8265006136212335362102) (lf 1335429) (lf 1335429)) (node (lf 97318390243469) (lf 130857453863016) (lf 97318390243469) (lf 97318390243469)) (lf 123710025162959) (lf 116557561364508)) (node (node (lf 1433739) (lf 136352327729216) (lf 1433739) (lf 1433739)) (lf 1414162721943142426) (lf 131407344877742) (lf 15033171979)) (node (node (lf 1677910025) (lf 126458467762266) (lf 1677910025) (lf 1677910025)) (lf 1646665) (lf 3547567) (lf 136349643374616)) (node (node (lf 1008894837821472912) (lf 104463939911706) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1008921229187940496) (lf 3440961) (lf 1409082))) (node (node (node (lf 303109) (lf 126456051843126) (lf 303109) (lf 303109)) (lf 11879702699) (lf 123710025113761) (lf 1409035)) (node (node (lf 5436088337) (lf 981894678385999944) (lf 5436088337) (lf 5436088337)) (lf 106115691372703) (lf 2023635) (lf 10200776728)) (node (node (lf 119857371897994) (lf 1117021365884354662) (lf 119857371897994) (lf 119857371897994)) (lf 1486230763019452426) (lf 3162391) (lf 100064014286876)) (node (node (lf 160531180961796) (lf 96768029491236) (lf 160531180961796) (lf 160531180961796)) (lf 186922681647172) (lf 3359067) (lf 1409150))) (node (node (node (lf 1188989885655154697) (lf 126457528238138) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 11879686289) (lf 7449944167) (lf 1008906381418037302)) (node (node (lf 12013723795) (lf 15436709990) (lf 12013723795) (lf 12013723795)) (lf 141300197630113) (lf 16712130743) (lf 100065759117336)) (node (node (lf 6375596055) (lf 90169349013516) (lf 6375596055) (lf 6375596055)) (lf 990906280989769868) (lf 3195173) (lf 126457528238108)) (node (node (lf 15503646887) (lf 8781650069469870669862) (lf 15503646887) (lf 15503646887)) (lf 1794139) (lf 3391859) (lf 109963242962996))) (node (node (node (lf 9887580933094851559428) (lf 136347898544186) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 1499191) (lf 15638257865) (lf 105561572507659)) (node (node (lf 10256632915856673923090) (lf 1008922873220038740) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 117111747289283) (lf 17181671612) (lf 8486457120597125791768)) (node (node (lf 35736342732825) (lf 127553416003606) (lf 35736342732825) (lf 35736342732825)) (lf 16040714443) (lf 3375413) (lf 15435874332)) (node (node (lf 127555161342088) (lf 8560289146082511536176) (lf 127555161342088) (lf 127555161342088)) (lf 14832853197) (lf 3506559) (lf 123157382692916)))) (node (node (node (node (lf 1335435) (lf 864791192469504054) (lf 1335435) (lf 1335435)) (node (lf 792728653582860428) (lf 122058542137406) (lf 792728653582860428) (lf 792728653582860428)) (lf 1008928926708973774) (lf 229387)) (node (node (lf 1433759) (lf 981896882375311432) (lf 1433759) (lf 1433759)) (lf 1564735) (lf 909393) (lf 15435874315)) (node (node (lf 88520954929289) (lf 1117012562812010586) (lf 88520954929289) (lf 88520954929289)) (lf 7047094345) (lf 3227913) (lf 819754091852234780)) (node (node (lf 1335331) (lf 130852219371546) (lf 1335331) (lf 1335331)) (lf 6107619411) (lf 3195205) (lf 13423181896))) (node (node (node (lf 13221568645) (lf 1035927978309894198) (lf 13221568645) (lf 13221568645)) (lf 11745452199) (lf 9445746397716005126304) (lf 112162266054667)) (node (node (lf 11879456909) (lf 15705112648) (lf 11879456909) (lf 11879456909)) (lf 105565935485086) (lf 1728691) (lf 11543969816)) (node (node (lf 18143888236557) (lf 122054918258696) (lf 18143888236557) (lf 18143888236557)) (lf 129206375243971) (lf 3293463) (lf 475164)) (node (node (lf 11611185285) (lf 111061680865316) (lf 11611185285) (lf 11611185285)) (lf 14295908548) (lf 3539291) (lf 8264961099116549947444))) (node (node (node (lf 13490069641) (lf 1117009263874179130) (lf 13490069641) (lf 13490069641)) (lf 3959857203) (lf 1108016365787996386) (lf 105557411708939)) (node (node (lf 945853788618670227) (lf 126457528434790) (lf 945853788618670227) (lf 945853788618670227)) (lf 1153027620231053472) (lf 2039929) (lf 10201022488)) (node (node (lf 12819112095) (lf 114358605185036) (lf 12819112095) (lf 12819112095)) (lf 663631) (lf 3211559) (lf 1035944469373550620)) (node (node (lf 15637733541) (lf 104465013653546) (lf 15637733541) (lf 15637733541)) (lf 1558297154224275482) (lf 3424633) (lf 116560312827956))) (node (node (node (lf 112711552868493) (lf 13691781184) (lf 112711552868493) (lf 112711552868493)) (lf 100617327796375) (lf 130857656139978) (lf 119860458373131)) (node (node (lf 118207768879251) (lf 14228111444) (lf 118207768879251) (lf 118207768879251)) (lf 117111747289221) (lf 17249018081) (lf 8265105198911463276568)) (node (node (lf 53330676293649) (lf 127553416003606) (lf 53330676293649) (lf 53330676293649)) (lf 53331750363153) (lf 3424567) (lf 128658296324124)) (node (node (lf 1342097980609806346) (lf 130854635290686) (lf 1342097980609806346) (lf 1342097980609806346)) (lf 1826911) (lf 810731504870522904) (lf 136351522422836))))) (node (node (node (node (node (lf 286725) (lf 12214288438) (lf 286725) (lf 286725)) (node (lf 1053936882281627786) (lf 1704016) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 69825498701911) (lf 11543863324)) (node (node (lf 918828891447050372) (lf 119859653066816) (lf 918828891447050372) (lf 918828891447050372)) (lf 1107986125593821334) (lf 1957999) (lf 117656200593419)) (node (node (lf 6715326495144419672198) (lf 123159664394326) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 954875284611965060) (lf 3195139) (lf 1053962169773408280)) (node (node (lf 123705863954585) (lf 91269800181786) (lf 123705863954585) (lf 123705863954585)) (lf 114912724066449) (lf 3506491) (lf 128654941454388))) (node (node (node (lf 7158066364012550996100) (lf 954863185017077814) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288719403) (lf 127556503011396) (lf 3288719403) (lf 3288719403)) (lf 1004422578034032798) (lf 9329164316)) (node (node (lf 2214731789) (lf 954873080621727816) (lf 2214731789) (lf 2214731789)) (lf 69823350956079) (lf 860241) (lf 16644137080)) (node (node (lf 1269787) (lf 1035951068054077536) (lf 1269787) (lf 1269787)) (lf 12101532530700077006856) (lf 3293453) (lf 12080021532)) (node (node (lf 11208532131) (lf 122056528871456) (lf 11208532131) (lf 11208532131)) (lf 14295916691) (lf 3457353) (lf 14631141466))) (node (node (node (lf 1122439) (lf 12885426234) (lf 1122439) (lf 1122439)) (lf 16040583343) (lf 6913024035) (lf 12080734260)) (node (node (lf 11879587985) (lf 14362968150) (lf 11879587985) (lf 11879587985)) (lf 175926223028272) (lf 8121147447) (lf 8043591147639215128600)) (node (node (lf 2214846487) (lf 114358336749576) (lf 2214846487) (lf 2214846487)) (lf 8634004080183119200394) (lf 3277083) (lf 128655745875996)) (node (node (lf 1324114368627269666) (lf 104464745218086) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 12618104422856248672278) (lf 3408225) (lf 12080070708))) (node (node (node (lf 352267) (lf 15033172026) (lf 352267) (lf 352267)) (lf 12282388643) (lf 1108016365720846502) (lf 15704612922)) (node (node (lf 3557007385) (lf 963886876946251860) (lf 3557007385) (lf 3557007385)) (lf 13624713411) (lf 140754200477928) (lf 9150449835259330035736)) (node (node (lf 12819095703) (lf 84672461881366) (lf 12819095703) (lf 12819095703)) (lf 7449731147) (lf 3162411) (lf 1008926169741606940)) (node (node (lf 15637815461) (lf 130853293113386) (lf 15637815461) (lf 15637815461)) (lf 999920078253867210) (lf 3187075) (lf 8265105214304626065460)))) (node (node (node (node (lf 9518817198302440800260) (lf 7379562420672666271798) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 97318390292621) (lf 1949806) (lf 97318390292621) (lf 97318390292621)) (lf 105784551419033653416149022) (lf 3892543499)) (node (node (lf 1433745) (lf 1008911878103760960) (lf 1433745) (lf 1433745)) (lf 1414164371814629418) (lf 131407411994831) (lf 1117012563684425818)) (node (node (lf 7896026205551422750854) (lf 14362329174) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1468220762757857346) (lf 3318163) (lf 1008889887871205400)) (node (node (lf 123708011454617) (lf 1261594) (lf 123708011454617) (lf 123708011454617)) (lf 941365585509941392) (lf 3350935) (lf 100067101884470))) (node (node (node (lf 106501) (lf 981884782781349942) (lf 106501) (lf 106501)) (lf 4228243499) (lf 193520556818464) (lf 116559776407636)) (node (node (lf 3288473609) (lf 963880279876485192) (lf 3288473609) (lf 3288473609)) (lf 69823216672799) (lf 679987) (lf 810731499300290584)) (node (node (lf 120407194820755) (lf 16644915320) (lf 120407194820755) (lf 120407194820755)) (lf 127556839309448) (lf 3260687) (lf 864791188308672540)) (node (node (lf 15235113123) (lf 107762877497376) (lf 15235113123) (lf 15235113123)) (lf 14698569923) (lf 3359063) (lf 15436447846))) (node (node (node (lf 1188963496839159812) (lf 13422362682) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 11879702701) (lf 15772442819) (lf 864791193341919286)) (node (node (lf 221203) (lf 15034056800) (lf 221203) (lf 221203)) (lf 106115691421873) (lf 7986667575) (lf 810731504266543128)) (node (node (lf 4228112411) (lf 7453178237092054122508) (lf 4228112411) (lf 4228112411)) (lf 112713566560397) (lf 3211553) (lf 13422362652)) (node (node (lf 15503515811) (lf 127554489745446) (lf 15503515811) (lf 15503515811)) (lf 135254360342678) (lf 3539297) (lf 105565196386356))) (node (node (node (lf 1400971) (lf 16643981370) (lf 1400971) (lf 1400971)) (lf 12617949362) (lf 8121032777) (lf 981890277923356683)) (node (node (lf 5704687621) (lf 981901275455766612) (lf 5704687621) (lf 5704687621)) (lf 1613893) (lf 2105565) (lf 13691453464)) (node (node (lf 18144022470681) (lf 93468555034646) (lf 18144022470681) (lf 18144022470681)) (lf 14966989007) (lf 3211569) (lf 1035951066443415580)) (node (node (lf 127555161342116) (lf 104465416306736) (lf 127555161342116) (lf 127555161342116)) (lf 999919527894007962) (lf 3383707) (lf 8265123228703135580212)))) (node (node (node (node (lf 1597573) (lf 105565330604086) (lf 1597573) (lf 1597573)) (node (lf 103915728511117) (lf 107764890763326) (lf 103915728511117) (lf 103915728511117)) (lf 123710025162911) (lf 117653515763723)) (node (node (lf 1695883) (lf 12885934144) (lf 1695883) (lf 1695883)) (lf 12953559221) (lf 131407344681134) (lf 15033524320)) (node (node (lf 18143619768329) (lf 15705260122) (lf 18143619768329) (lf 18143619768329)) (lf 5436416069) (lf 3383707) (lf 10201579544)) (node (node (lf 1008911880453079192) (lf 111061009776666) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 1728595) (lf 3522881) (lf 11543756858))) (node (node (node (lf 565253) (lf 15704965174) (lf 565253) (lf 565253)) (lf 11879702695) (lf 1153045214564942032) (lf 15704883339)) (node (node (lf 5436219409) (lf 123158724870216) (lf 5436219409) (lf 5436219409)) (lf 864796144030826654) (lf 2023603) (lf 1035911484024258584)) (node (node (lf 119857170497674) (lf 136355146350712) (lf 119857170497674) (lf 119857170497674)) (lf 120410416455883) (lf 3211543) (lf 105557411708956)) (node (node (lf 11611185315) (lf 1343524) (lf 11611185315) (lf 11611185315)) (lf 121510330785989) (lf 3391835) (lf 7084369478396991160372))) (node (node (node (lf 10268778629) (lf 981901273039798330) (lf 10268778629) (lf 10268778629)) (lf 12953460881) (lf 7047274535) (lf 12214951990)) (node (node (lf 14161207443) (lf 1917132) (lf 14161207443) (lf 14161207443)) (lf 869299194305052832) (lf 16577781975) (lf 819738703521300504)) (node (node (lf 6375858207) (lf 93467883945996) (lf 6375858207) (lf 6375858207)) (lf 990904631520952460) (lf 3227941) (lf 981901273039798300)) (node (node (lf 8486322024707295297670) (lf 96768432144426) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 52232909905947) (lf 3252619) (lf 900818889976905780))) (node (node (node (lf 9887580933094851559428) (lf 918844288031850560) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 34638307581975) (lf 16712016073) (lf 105562445430848)) (node (node (lf 10256777031044749778962) (lf 126458065109076) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 117111747322053) (lf 1720444884563640414) (lf 9150539907251877609496)) (node (node (lf 53328528777241) (lf 104463671476246) (lf 53328528777241) (lf 53328528777241)) (lf 16040845519) (lf 3391797) (lf 1916956)) (node (node (lf 127555161325704) (lf 1556542) (lf 127555161325704) (lf 127555161325704)) (lf 15101305045) (lf 3539327) (lf 1008905281033994292)))) (node (node (node (node (lf 1597579) (lf 109963377180726) (lf 1597579) (lf 1597579)) (node (lf 846773498580123788) (lf 127556100358206) (lf 846773498580123788) (lf 846773498580123788)) (lf 8265145767599913156766) (lf 1138716)) (node (node (lf 1695903) (lf 13691846728) (lf 1695903) (lf 1695903)) (lf 35738356244535) (lf 909361) (lf 15436177510)) (node (node (lf 10738671766) (lf 126458870415456) (lf 10738671766) (lf 10738671766)) (lf 5436416009) (lf 3293449) (lf 98959939239964)) (node (node (lf 2617548835) (lf 90170691190816) (lf 2617548835) (lf 2617548835)) (lf 6107586627) (lf 3227973) (lf 1671340))) (node (node (node (lf 11074117765) (lf 900825483422728250) (lf 11074117765) (lf 11074117765)) (lf 12819226795) (lf 1153045214564843680) (lf 954862086109429812)) (node (node (lf 14026940557) (lf 136352864600136) (lf 14026940557) (lf 14026940557)) (lf 864796144030826654) (lf 135255098540210) (lf 1116987275789402136)) (node (node (lf 1946378253) (lf 127552476479496) (lf 1946378253) (lf 1946378253)) (lf 129207314784459) (lf 3326231) (lf 136347495383068)) (node (node (lf 12148056197) (lf 114360215797796) (lf 12148056197) (lf 12148056197)) (lf 120960574963908) (lf 3244383) (lf 100067638165556))) (node (node (node (lf 13490135177) (lf 116556688949306) (lf 13490135177) (lf 13490135177)) (lf 3959873587) (lf 9076870068535266394278) (lf 13690683403)) (node (node (lf 1946361875) (lf 8043744303011894837332) (lf 1946361875) (lf 1946361875)) (lf 1153027620096835744) (lf 206716307161192) (lf 128653061472280)) (node (node (lf 14966595743) (lf 1146892) (lf 14966595743) (lf 14966595743)) (lf 6376005711) (lf 3227943) (lf 1117009263874179100)) (node (node (lf 11879637129) (lf 111062083518506) (lf 11879637129) (lf 11879637129)) (lf 1558297154224209946) (lf 3449251) (lf 8486457135990288580660))) (node (node (node (lf 112711552835717) (lf 116561118134336) (lf 112711552835717) (lf 112711552835717)) (lf 105015642742935) (lf 130857656139946) (lf 136353133191288)) (node (node (lf 100615985504407) (lf 1035944470984310868) (lf 100615985504407) (lf 100615985504407)) (lf 954875284611965122) (lf 17249018049) (lf 117657945423896)) (node (node (lf 87045020344130017658339344) (lf 130851950936086) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 114912858317001) (lf 3522871) (lf 126452293746716)) (node (node (lf 129204361732267) (lf 114362363281476) (lf 129204361732267) (lf 129204361732267)) (lf 53332690034775) (lf 810731505138958360) (lf 12080627764))))) (node (node (node (node (node (lf 548869) (lf 1035927976698921014) (lf 548869) (lf 548869)) (node (lf 1053937981793255562) (lf 127557308317776) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 69825498701903) (lf 98965106622492)) (node (node (lf 9961593105864873607178) (lf 981890280339488832) (lf 9961593105864873607178) (lf 9961593105864873607178)) (lf 1107989974220062870) (lf 8523735143) (lf 1008926172627337306)) (node (node (lf 7895918115861830975622) (lf 9150593984532266614870) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 6912811075) (lf 3219847) (lf 981868290106933272)) (node (node (lf 123708011454623) (lf 93468823470106) (lf 123708011454623) (lf 123708011454623)) (lf 123709085556881) (lf 3522875) (lf 100067101327414))) (node (node (node (lf 872488965) (lf 963870384271835190) (lf 872488965) (lf 872488965)) (node (lf 3288719399) (lf 127557308317776) (lf 3288719399) (lf 3288719399)) (lf 1843297) (lf 100067101990966)) (node (node (lf 3288473613) (lf 8043744296414825070664) (lf 3288473613) (lf 3288473613)) (lf 69823350956063) (lf 860209) (lf 1032203)) (node (node (lf 50031738724379) (lf 15705358438) (lf 50031738724379) (lf 50031738724379)) (lf 114912455598217) (lf 3162383) (lf 1035926877187244060)) (node (node (lf 11476967587) (lf 127554087092256) (lf 11476967587) (lf 11476967587)) (lf 14698602707) (lf 3244363) (lf 128657491591258))) (node (node (node (lf 1237127) (lf 1035933474257109050) (lf 1237127) (lf 1237127)) (lf 1450033) (lf 15772475619) (lf 98964502642699)) (node (node (lf 14027071633) (lf 1035945575730430038) (lf 14027071633) (lf 14027071633)) (lf 175926223028256) (lf 8523800679) (lf 98966247473176)) (node (node (lf 4228128799) (lf 127552476479496) (lf 4228128799) (lf 4228128799)) (lf 8634058124478226456714) (lf 3293467) (lf 1116998268757737500)) (node (node (lf 1324114369164197927) (lf 8560145025396877279270) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 135254830145746) (lf 3440993) (lf 1116991671687921716))) (node (node (node (lf 614411) (lf 123153758814266) (lf 614411) (lf 614411)) (lf 12282388627) (lf 1908841) (lf 112163071459339)) (node (node (lf 5704491033) (lf 8265123246295321624660) (lf 5704491033) (lf 5704491033)) (lf 14161584323) (lf 17181909238) (lf 864774699795087384)) (node (node (lf 14966579351) (lf 87970996813846) (lf 14966579351) (lf 14966579351)) (lf 909391) (lf 3195179) (lf 14630469660)) (node (node (lf 15637717129) (lf 114361021104176) (lf 15637717129) (lf 15637717129)) (lf 999920078253867162) (lf 3219847) (lf 117659824472116)))) (node (node (node (node (lf 1138821) (lf 7822284278442500816950) (lf 1138821) (lf 1138821)) (node (lf 103915460059277) (lf 127558247841886) (lf 103915460059277) (lf 103915460059277)) (lf 123710025195735) (lf 105557411463179)) (node (node (lf 1695889) (lf 126456722931776) (lf 1695889) (lf 1695889)) (lf 1414164371814629402) (lf 131407411994799) (lf 119855223881739)) (node (node (lf 1253401) (lf 123159932829786) (lf 1253401) (lf 1253401)) (lf 1468229558850879554) (lf 3449251) (lf 126454038577176)) (node (node (lf 123708011454609) (lf 122056126218266) (lf 123708011454609) (lf 123708011454609)) (lf 1008921229322190992) (lf 3375425) (lf 105564659515450))) (node (node (node (lf 2483134469) (lf 123157516910646) (lf 2483134469) (lf 2483134469)) (lf 4228243495) (lf 1585320401457250336) (lf 117659288035414)) (node (node (lf 5435957257) (lf 8265123239698251857992) (lf 5435957257) (lf 5435957257)) (lf 96111964126363120197550110) (lf 1666396739890462770) (lf 83566776254488)) (node (node (lf 86871821664394) (lf 1917054) (lf 86871821664394) (lf 86871821664394)) (lf 127557309112456) (lf 3293455) (lf 12214255644)) (node (node (lf 8338730055520019054755) (lf 111061412429856) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14698569875) (lf 3424599) (lf 1917100))) (node (node (node (lf 9740205143287027277828) (lf 109959619084346) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 12953460911) (lf 15772442787) (lf 954863182198259723)) (node (node (lf 1812127763) (lf 1035951073288568928) (lf 1812127763) (lf 1812127763)) (lf 106115691323553) (lf 16712130791) (lf 819738698957897752)) (node (node (lf 6375596059) (lf 84671790792716) (lf 6375596059) (lf 6375596059)) (lf 114912724033677) (lf 3244321) (lf 109959619084316)) (node (node (lf 12282355879) (lf 130853024677926) (lf 12282355879) (lf 12282355879)) (lf 135254830145686) (lf 3285391) (lf 864790092957876276))) (node (node (node (lf 1663115) (lf 1032250) (lf 1663115) (lf 1663115)) (lf 12148162724) (lf 136904835915977) (lf 1008911876090232843)) (node (node (lf 1237015) (lf 123159530176596) (lf 1237015) (lf 1237015)) (lf 1459205866317692932) (lf 2105533) (lf 8043735262827291246616)) (node (node (lf 35736342749213) (lf 96767089967126) (lf 35736342749213) (lf 35736342749213)) (lf 16040730831) (lf 3244337) (lf 1117015860944044060)) (node (node (lf 1044931881714614408) (lf 107763951239216) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 15101305051) (lf 3408255) (lf 119858847760436)))) (node (node (node (node (lf 1335431) (lf 8486367065097252634678) (lf 1335431) (lf 1335431)) (node (lf 103915460010125) (lf 111063425695806) (lf 103915460010125) (lf 103915460010125)) (lf 122610245099727) (lf 119852807454731)) (node (node (lf 1433735) (lf 1035933475868033088) (lf 1433735) (lf 1433735)) (lf 12953559213) (lf 131407076245678) (lf 123153758814219)) (node (node (lf 2214797321) (lf 136354072559706) (lf 2214797321) (lf 2214797321)) (lf 7047028805) (lf 3178761) (lf 1409052)) (node (node (lf 1008911880453079184) (lf 114359544709146) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 5839167571) (lf 3547567) (lf 12886310976))) (node (node (node (lf 9463472261) (lf 136351656640566) (lf 9463472261) (lf 9463472261)) (lf 12819243183) (lf 1013431976714698912) (lf 136350985707640)) (node (node (lf 9731940489) (lf 1008916276150272072) (lf 9731940489) (lf 9731940489)) (lf 105565935550638) (lf 1859795) (lf 1116976278524887064)) (node (node (lf 981871590588432522) (lf 114358336749576) (lf 981871590588432522) (lf 981871590588432522)) (lf 129206509478091) (lf 3227927) (lf 116553870163996)) (node (node (lf 12148056227) (lf 127554355527716) (lf 12148056227) (lf 12148056227)) (lf 120960574963908) (lf 3440987) (lf 7822239241346715402292))) (node (node (node (lf 13490004101) (lf 1008922871206674490) (lf 13490004101) (lf 13490004101)) (lf 864788446912544912) (lf 7449927719) (lf 1116992772475125814)) (node (node (lf 12013756563) (lf 16644669560) (lf 12013756563) (lf 12013756563)) (lf 1153027620231151792) (lf 16577781943) (lf 864774695634288664)) (node (node (lf 10805829787) (lf 96766418878476) (lf 10805829787) (lf 10805829787)) (lf 990906280989720716) (lf 3309861) (lf 1008922871206674460)) (node (node (lf 11879637157) (lf 1392682) (lf 11879637157) (lf 11879637157)) (lf 52232909840411) (lf 3375481) (lf 13691682868))) (node (node (node (lf 1206973497100812292) (lf 109964048269376) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 11437512784544503578662) (lf 136355080093896) (lf 13422911560)) (node (node (lf 10256777044239291973655) (lf 15705210964) (lf 10256777044239291973655) (lf 10256777044239291973655)) (lf 112713432342661) (lf 1720444884563640382) (lf 954846692342661144)) (node (node (lf 53330676293661) (lf 111060741341206) (lf 53330676293661) (lf 53330676293661)) (lf 1712209) (lf 3424565) (lf 16643981340)) (node (node (lf 1400875) (lf 122058542137406) (lf 1400875) (lf 1400875)) (lf 15101305037) (lf 83571943637016) (lf 126455917625396)))) (node (node (node (node (lf 1335443) (lf 900819989488533558) (lf 1335443) (lf 1335443)) (node (lf 846771849111306380) (lf 130854635290686) (lf 846771849111306380) (lf 846771849111306380)) (lf 1008928926708973726) (lf 15704612892)) (node (node (lf 1695919) (lf 1035940077903855688) (lf 1695919) (lf 1695919)) (lf 35738356244527) (lf 7449944145) (lf 1916939)) (node (node (lf 10268885128) (lf 15705309280) (lf 10268885128) (lf 10268885128)) (lf 7047028745) (lf 3178765) (lf 864790088797028380)) (node (node (lf 2885984291) (lf 91270202834976) (lf 2885984291) (lf 2885984291)) (lf 14430150867) (lf 3162439) (lf 14228488276))) (node (node (node (lf 13221601413) (lf 954868679756480570) (lf 13221601413) (lf 13221601413)) (lf 16040452267) (lf 1153045214430625952) (lf 954862086377865268)) (node (node (lf 10805715081) (lf 13422805064) (lf 10805715081) (lf 10805715081)) (lf 105015575691422) (lf 2023543) (lf 810731499703140376)) (node (node (lf 2214830093) (lf 104462731952136) (lf 2214830093) (lf 2214830093)) (lf 120410416439491) (lf 3490073) (lf 8456192028)) (node (node (lf 99517413499013) (lf 122056797306916) (lf 99517413499013) (lf 99517413499013)) (lf 14765695172) (lf 3277151) (lf 819754096684089396))) (node (node (node (lf 7379382255801213173892) (lf 14362001466) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12282405043) (lf 1071984270166999206) (lf 117653516009483)) (node (node (lf 3557007379) (lf 8265105231896812109908) (lf 3557007379) (lf 3557007379)) (lf 565315) (lf 206716307161192) (lf 83571339903000)) (node (node (lf 10671579287) (lf 127552744914956) (lf 10671579287) (lf 10671579287)) (lf 7449747535) (lf 3260711) (lf 116556688949276)) (node (node (lf 15637815463) (lf 114360618450986) (lf 15637815463) (lf 15637815463)) (lf 1558295504352788506) (lf 3473785) (lf 9150539922645040398388))) (node (node (node (lf 774698310208405636) (lf 954868682575216704) (lf 774698310208405636) (lf 774698310208405636)) (lf 855784546461073558) (lf 130857655943338) (lf 14228217940)) (node (node (lf 118209782161559) (lf 1117009264277127252) (lf 118209782161559) (lf 118209782161559)) (lf 918844288368394372) (lf 17248821441) (lf 963853891597418520)) (node (node (lf 87046200935750735069642768) (lf 7010483408616565243930) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 123709085573325) (lf 3359035) (lf 136347898544156)) (node (node (lf 129204227498147) (lf 1605700) (lf 129204227498147) (lf 129204227498147)) (lf 53332690034767) (lf 954846692946640920) (lf 900819985864540214))))) (node (node (node (node (node (lf 286739) (lf 1116992771199549494) (lf 286739) (lf 286739)) (node (lf 97318390292645) (lf 1818718) (lf 97318390292645) (lf 97318390292645)) (lf 69825364451415) (lf 98965375057948)) (node (node (lf 1187979) (lf 123158187999296) (lf 1187979) (lf 1187979)) (lf 9076653868811560468630) (lf 8523735119) (lf 14630469643)) (node (node (lf 7896026202252887867526) (lf 126458199326806) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 6912925769) (lf 3260675) (lf 123155503644696)) (node (node (lf 106113677861009) (lf 96767358402586) (lf 106113677861009) (lf 106113677861009)) (lf 123709085524113) (lf 3277119) (lf 864791195556511798))) (node (node (node (lf 73733) (lf 119858981978166) (lf 73733) (lf 73733)) (node (lf 4228259887) (lf 130857453863016) (lf 4228259887) (lf 4228259887)) (lf 53332689952801) (lf 11543863354)) (node (node (lf 5435957261) (lf 8265105225299742343240) (lf 5435957261) (lf 5435957261)) (lf 69823216705591) (lf 663601) (lf 1138814)) (node (node (lf 85231410240267290920763402) (lf 136354877866086) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 127557309112516) (lf 3211535) (lf 1116991671687872540)) (node (node (lf 11476983971) (lf 104464342564896) (lf 11476983971) (lf 11476983971)) (lf 14430134467) (lf 3342667) (lf 15033794656))) (node (node (node (lf 1368199) (lf 1116998268757737530) (lf 1368199) (lf 1368199)) (lf 4362477615) (lf 15504007363) (lf 100059450884107)) (node (node (lf 14027202705) (lf 14631403610) (lf 14027202705) (lf 14027202705)) (lf 1441187619047604256) (lf 8523800663) (lf 8486313005409049673752)) (node (node (lf 6375612447) (lf 82472767504396) (lf 6375612447) (lf 6375612447)) (lf 114912724082885) (lf 3375389) (lf 105561572507676)) (node (node (lf 10847144912193109418018) (lf 8781505954281794551846) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 122060220809366) (lf 3490145) (lf 98964502691892))) (node (node (node (lf 1155211) (lf 15435874362) (lf 1155211) (lf 1155211)) (lf 169328347856932) (lf 8121032807) (lf 954868679756480523)) (node (node (lf 5704687641) (lf 119860995244116) (lf 5704687641) (lf 5704687641)) (lf 15235326147) (lf 16712122600) (lf 109961363914776)) (node (node (lf 14966841503) (lf 87970996813846) (lf 14966841503) (lf 14966841503)) (lf 7449862223) (lf 3244331) (lf 119855223881756)) (node (node (lf 15637815433) (lf 1441840) (lf 15637815433) (lf 15637815433)) (lf 999920078253801626) (lf 3416479) (lf 8486466143189543338036)))) (node (node (node (node (lf 1204357) (lf 7896071254737473241142) (lf 1204357) (lf 1204357)) (node (lf 103915728511141) (lf 130856782774366) (lf 103915728511141) (lf 103915728511141)) (lf 123710025195727) (lf 116557292929052)) (node (node (lf 1302667) (lf 15705047104) (lf 1302667) (lf 1302667)) (lf 1414164371814563866) (lf 131407344877774) (lf 119856096591962)) (node (node (lf 2214797335) (lf 9150593986731289870426) (lf 2214797335) (lf 2214797335)) (lf 1468229559387799618) (lf 3514795) (lf 15704719384)) (node (node (lf 864779649745617040) (lf 127553684439066) (lf 864779649745617040) (lf 864779649745617040)) (lf 1008921229322158224) (lf 3408193) (lf 13691617338))) (node (node (node (lf 4630618117) (lf 1008906380545622070) (lf 4630618117) (lf 4630618117)) (lf 7449468967) (lf 193520556703776) (lf 119858311290970)) (node (node (lf 3288604689) (lf 119860189937736) (lf 3288604689) (lf 3288604689)) (lf 106115691372719) (lf 2023651) (lf 864774695634042904)) (node (node (lf 981871590588432522) (lf 16644030584) (lf 981871590588432522) (lf 981871590588432522)) (lf 1663051) (lf 3326223) (lf 1116992771199516700)) (node (node (lf 1351717) (lf 8560226086891635212320) (lf 1351717) (lf 1351717)) (lf 1744981) (lf 3490135) (lf 16644407416))) (node (node (node (lf 1188989885118226436) (lf 1671226) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 12953460909) (lf 1892455) (lf 981884783653765174)) (node (node (lf 10403111059) (lf 1117015866581385312) (lf 10403111059) (lf 10403111059)) (lf 106115557105825) (lf 16712130775) (lf 7084369463003828371480)) (node (node (lf 4228112407) (lf 87970325725196) (lf 4228112407) (lf 4228112407)) (lf 990906280989769924) (lf 3277089) (lf 1671196)) (node (node (lf 15503581351) (lf 8560289140584953397286) (lf 15503581351) (lf 15503581351)) (lf 1108007568553951382) (lf 3482023) (lf 918844287226544180))) (node (node (node (lf 1155085) (lf 126452293746746) (lf 1155085) (lf 1155085)) (lf 12617949348) (lf 16712016103) (lf 12885426187)) (node (node (lf 47832447000599) (lf 9150593983432754987092) (lf 47832447000599) (lf 47832447000599)) (lf 117111478853827) (lf 1810621) (lf 116558433779736)) (node (node (lf 53330676293663) (lf 1228822) (lf 53330676293663) (lf 53330676293663)) (lf 14966972619) (lf 3260721) (lf 123153758814236)) (node (node (lf 127554490237064) (lf 130853695766576) (lf 127554490237064) (lf 127554490237064)) (lf 14832853205) (lf 3441023) (lf 981883683269722164)))) (node (node (node (node (lf 1204363) (lf 9150449851752004452406) (lf 1204363) (lf 1204363)) (node (lf 846773498580123812) (lf 114361960628286) (lf 846773498580123812) (lf 846773498580123812)) (lf 122610245099679) (lf 123151744991243)) (node (node (lf 1695879) (lf 954875284611039304) (lf 1695879) (lf 1695879)) (lf 12685058221) (lf 909417) (lf 123154631475296)) (node (node (lf 1261025489527685128) (lf 14630764634) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 4899512329) (lf 3211529) (lf 136350985551900)) (node (node (lf 1008911880453030032) (lf 127553684439066) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 6107603027) (lf 3178821) (lf 105564660023360))) (node (node (node (lf 11074084997) (lf 12214845494) (lf 11074084997) (lf 11074084997)) (lf 16040468655) (lf 1153045214564941984) (lf 864790088797028363)) (node (node (lf 10805715085) (lf 126457259802696) (lf 10805715085) (lf 10805715085)) (lf 105565935550622) (lf 1859763) (lf 83571339657240)) (node (node (lf 2214830107) (lf 1114120) (lf 2214830107) (lf 2214830107)) (lf 120410282221763) (lf 3277079) (lf 119852807700508)) (node (node (lf 12148121765) (lf 104464611000356) (lf 12148121765) (lf 12148121765)) (lf 14765695186) (lf 3490139) (lf 8043600170231632674868))) (node (node (node (lf 10268844169) (lf 14227767354) (lf 10268844169) (lf 10268844169)) (lf 3691421747) (lf 131407277777063) (lf 100064887291958)) (node (node (lf 14161240211) (lf 1671294) (lf 14161240211) (lf 14161240211)) (lf 1153027620231151776) (lf 16577650871) (lf 954846689523875864)) (node (node (lf 10805829783) (lf 104463000387596) (lf 10805829783) (lf 10805829783)) (lf 1695823) (lf 3162407) (lf 14227767324)) (node (node (lf 11208532105) (lf 127554758180906) (lf 11208532105) (lf 11208532105)) (lf 1558297154224275530) (lf 3408249) (lf 8043735278220454035508))) (node (node (node (lf 95117487743109) (lf 900825487046672448) (lf 95117487743109) (lf 95117487743109)) (lf 11437512784544503578646) (lf 131407411765419) (lf 116561923440651)) (node (node (lf 100615582834835) (lf 136353669906516) (lf 100615582834835) (lf 100615582834835)) (lf 117111478853765) (lf 1720444884563509310) (lf 8043744270026546003992)) (node (node (lf 53330676293657) (lf 114359276273686) (lf 53330676293657) (lf 53330676293657)) (lf 6510223433) (lf 3359031) (lf 1032220)) (node (node (lf 10994520702000933650442) (lf 127556100358206) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 14832804045) (lf 83572212072472) (lf 15704948788)))) (node (node (node (node (lf 1597587) (lf 13691699254) (lf 1597587) (lf 1597587)) (node (lf 846773498580074636) (lf 8781695118660283990078) (lf 846773498580074636) (lf 846773498580074636)) (lf 1008928926708908190) (lf 136348770959388)) (node (node (lf 7600842271574581133446) (lf 1117004871196672072) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 69823350956091) (lf 7449944113) (lf 1917067)) (node (node (lf 87971199107208) (lf 136354475212896) (lf 87971199107208) (lf 87971199107208)) (lf 44535120437257) (lf 3195149) (lf 981883680853491740)) (node (node (lf 6644080675) (lf 93469226123296) (lf 6644080675) (lf 6644080675)) (lf 14698586323) (lf 3293511) (lf 14362706006))) (node (node (node (lf 13221798021) (lf 963875879145439290) (lf 13221798021) (lf 13221798021)) (lf 12819226791) (lf 1859683) (lf 963869282075574283)) (node (node (lf 11879456905) (lf 14228750420) (lf 11879456905) (lf 11879456905)) (lf 1581121) (lf 8523817079) (lf 7084360455804573614104)) (node (node (lf 1279039888305635340) (lf 107761266884616) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 129207314768067) (lf 3195163) (lf 954868679756480540)) (node (node (lf 810742502000967812) (lf 96768163708966) (lf 810742502000967812) (lf 810742502000967812)) (lf 1761367) (lf 3318163) (lf 864790088797077556))) (node (node (node (lf 106507) (lf 117656200593466) (lf 106507) (lf 106507)) (lf 12148170915) (lf 1108013067185963174) (lf 475147)) (node (node (lf 5704491027) (lf 117661971955796) (lf 5704491027) (lf 5704491027)) (lf 5033730115) (lf 25233924214) (lf 7822284261949826400280)) (node (node (lf 12819095707) (lf 114358605185036) (lf 12819095707) (lf 12819095707)) (lf 647243) (lf 3309863) (lf 14362001436)) (node (node (lf 15637733513) (lf 122057199960106) (lf 15637733513) (lf 15637733513)) (lf 12765570287405265141786) (lf 3506553) (lf 954862085505450036))) (node (node (node (lf 918813498284261508) (lf 117660629778496) (lf 918813498284261508) (lf 918813498284261508)) (lf 1107989974220161190) (lf 129207784521898) (lf 116556688949259)) (node (node (lf 118209782145171) (lf 119861129461846) (lf 118209782145171) (lf 118209782145171)) (lf 954873085387358340) (lf 3162371) (lf 8265123213309972791320)) (node (node (lf 87046201075363972919787536) (lf 87971265249306) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 123709085573321) (lf 3391803) (lf 112162267037748)) (node (node (lf 783720904639398026) (lf 1654858) (lf 783720904639398026) (lf 783720904639398026)) (lf 69825498701915) (lf 954846693215076376) (lf 963870381587251254))))))
set_option maxRecDepth 524288 in
private def p16346 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x5ee0a08137004e05ea2b1c063033a158a173c19d00620b9a2e4c19d05cf2b9c0fc42e585ce0b9425d45c78b7a10a22b5c225014a00b42b54285850a041228bc5170a3e01ca142c4d704fd09f613e84b30509170655b830c8ac7088c2b1456b80be15aa28ec05f0a3901c602f80708b7f050c5724001828600022d0c3590b4116b602f85d08a0b08a4282412780c2049a03ac05f00e907e603181f882530184094433180ca0cc2039c05f00e516562ed85ac8af3176c2bc45498bce1522296c5e30a5913fe2f184fe8b2716542c945858b2a16122dec5c90b8d16de2e485b68b47173c2d1458b8b1617022aac5bf0aa916662e685bc8a9f17342a745038bca140a2a8c5e50b31141e2f285508017141c00545038a06002a27fc4ff001505ee054817a855b0a240a5822b05592abe0668aae95d705045754aed899e139253cc06b14f129360628a4c868301b41a0408380ce020a1a1c06d0685074e02381d2840b01ac10241ff80d607fa100c06b0401290e0358a42840701ac1014103808a040a084c0450211042e022810a80bb010c02e407f80ce01fa03ec06700f902060338080820f01140834105808a0412097c069025d04b6034812c826701a40994a2d808e28b20bdc17b00952bae03080cb026e049a574c44b00452b9e2a985668ba7107c21085a7874a0fa216cc4eb09de0b52169c2d909da0b4a2afc58b0b4d154e2e985530361142600585090abd2b96064810f01e10c0600f830095c701a40b08ae08a57055c04f40d981ee0362192c039064912b604d84ac810b14ac0424ae1818e2b7e1b5809e8a3b147403a4add849a027a2cec59d0a292a8e1148aa295b701ac118809e868b01b41a24ad981860642558c085156203ca13dc27b05792b5e0238233013d2a9e1b584228ba3009403a41f780c207da2d0c31b061914be29780848a4b021429285e30a2a013a296c5250109146e29681c2895b026424941138bce174425640078a3215b2000c1130152089400085bf0abe07040038003154d000628d85390001161e2e685868a8314d42a045278016021429385028a8b052c03085448b37174c2cd45898b1616822a2c2ad024e16242df85448a3b1474042453f8512021429f81268a9b2b24164417b8a9a05ea038c0a100e2013456ac5190a4107de14481f695a70e641fd83d895a3018c0fb4acf853e0b0a566c5ed0aff179c2bf4aa9897e08461ff8a748173019c05c821115512b2e0c5843c959316bc2c845098b7e14221c8c39108552b1e25f84dc8bb317b42d9c5e70b6516be2ed85d88b5316bc2e485f08b1b179c2d4457d858616342be4ac5849e1eb2549ca9304cd2b0e263840309ed2b0612c82668bd7096c153828c8bd317ac2f48a94957f0dcc2494abd86da027a55dc373083d142e05a850a8acb07e404285270ac9156e2e9855a8a9b153428cc5d30a312ae62f5857c956b026c15e45699526137228fc5e50a3d141603185048aaf17942b245058342141455a451d8a4a178c28e450b80ce00d403e45018aae157c280850b0a2a167c2b445298a5202122b4c569009d2ade2af85bf0b3d2ad60d081c28a0b1564282856503f10006025800101e115ae03882490a3e17942b54ab380da0da404f4a5d94ba021229ac5d30a692ac629a85d30a5129762958a5d01e115a6002830c8ac709242b485010ac607e22a1c5cd0a852abe0a480f0955b178c2ab459d8bc6167229fc53f0a4f17942934aab82b208d416682b8955300ec03e45378a6e17342ae4aa781e2012c298c5310bc61452552c50b0abd14b62af80850a1614b2098c069026104d60348134954706840e04135819e04d2550c249010a15a42f18524953f022c15e4a9d9472136a51ec4bf14790ade23387aa856b0adc04c82b494eb0ddc2358a748af70bcc1dac3f707691446288857a95372a1c289c5130bd12a660b9842a89570a3425583d8952f03f41414a95897e13da53fca7f0af92a4e2eb85738bce15ca286c5d90a1a164416145138a26175426f4a9184ba09aa547c16705722a3604e8420951713442d84a89897e137a2c6c5130b192a1e26484f6950b16342bbc5eb0aed15c62f485eb0ae12a0e02d832c81df03bc13b45b189f6139229ec5b10bd6151a287c50f0a792a062f585b094ff17ac2ea4a7d8a1a15e413b45ab8bd616aa2bac5db0ae929ee07783c294f308ec0ff4a7787e20cec1a74a7589b629ce21483918bb2176c2e24389871202341c84a71872a0ec2537c4eb09de0fcc0c9819102b20b52536c29304d129ae46a846711a129a618c894294cf13e42744a658aae178c2b44a638112023420f4a61852a13c252fc08d0136064252ec5cd0a6d296e0ad841e812f024c04b802294b3133c20c4a57817a055c08c818e94ab0dcc04f4a5387ea0d42528c4fb09d1293e26684e6832f02f40ab81190321064e0cb8089032529362188a4b86d60e3a524c099032929160618254879b08dc24a43c7879a12c41e3441d80da0b8c5224419883a026c20c4a4782b610c41b5841e864b010c060832500b929161a383690681290e0d381fe94830fd42784a3f897212c40e8828286ff0dfc1c3809e947b137451dc4f51473175451bc5eb0bd128d626084de825f035c0974a338986137a518c3a10746008a517c25b05360a2a516c1a70472074a515c3fb07320f5a467c377119d) (q (ReplayFast.packedGroup 6 0x12fc54e84f293eb112c19c847893a3009c5ab44918346074a247c48f013a124203ec03d00f9273e0c88655031d169622a85a487630e5c1d845138a2613ca2c5c143015e2ac209ec13d026e2532143c4d7050d14ee205858b0a7526a60cd81c093130c6c501431d86360c74512497d89ae2dba4b2c5e9158d255e59984228eaf12d425783ca88c31214279445d88c212bc22e46ef87ee2c92354c4bf09e51a5e19d84788a37066c28d430d821e10aa004c00900060c32316c4d10c591a3e23984e68d17045408889648d131a244e7845113a11a2622984551451171e2e385f08beb0b0c29ec5930be501c629e85f4805300a418b80708a37089428d45018a02070a342c4b5097206b233dc19b0b4b08bc0e14035806a02d402e459b8b36169213dc23f04f519ce1718340838f08a40e3441587e20ccc20a466388662d741bf463b818a10da307c5f90c0b17f435880e70ead17f607180e90ddd17e6362872301ca1f622fac5f50bfa03a42fc453d8a7a1814073860e8a7b0394071863a827f14f409f4657873a135c25d465589fa29821a9c33b06a5192e26b83c48c7b098413443d787fe0f5a180c00f060118d615082c48a9701b4035854a8c671334316c4fb09c518ae1c9806700d6093c0db8218883706dc13743938c4e106c27e839309ca18cc312c06d00d612bc23f4623896213921c9c3930c69106e1c9863508362dcc316441b877e18940498091011e01a4315841b057a18f44c689f5054e25f409286228c7b18f434284030d1d18f61fd84070d2d149e17085268c570efc27d862b09c918be049808700da019c5bd462b8126023c0368069096210841f546298316046a30fc18b05b50e061c0843c8c23016c08f460380da019c00d800d0c2110fe02d847106550e4e31286030c56096c261806d00d6137c2eb86290726044c21f847f0c650e4e036806907260e5c583862e8c07169c31780690c061876092898a8c230d4c1a8838105fd181e14a86088bff134c1e545fb87e62c922fbc5d70ae62b022d3c06d00d20fbc2d344cb899617dc2fd80e90bfd17de07280e30c79132e2fb860701ce1842077c4cb01dd1826033806b0435169e1cf83e88a23019c035821c85670acc048808f0a22192c15e8017011e042c5b989570c3d0ace32585110cc6005c047810b01220acc30485a70c3e096c03680690c3a161414681250d160e94583867a8c3b01a42f9861d0d16194609289888c3b01b403483a507d61aa41fc8a868b4f024c048806d00d62bb427585a715ce11f45ba861d024a1a22327c1751351182600b808f0216021c32a8aed09d613e42d381950c12193a325c6630c961444331865109f6195a328c08f002e042c2888aed0c6a0a54033806b0ca1195e32a82a70d51192e3398657053e192a4bec68f054e193a328c24f0435182603486090c961944092817512f909de261827692af019c4ab8b7580d22642339c29b0ce529f653e85ee8a23198c0768b750c12144414c8b788a23130c12d827784ee137c28885e08ce70a9c3394b7b871e0d422d3c06d00d2169a5bcc06b00d2262c4ea828913e5198e049809100da01ac573847d0cc52d0614a8b4096ef13bc16d4b7580ce01a42984b73899e16c24a7c13b129d2dc64c489578276255a298c98b0276256a078c53101e12dbe07e8b6d873a0f2a0d4c1a9035612ea5b5c5b30b8610aa5b4c42101120e325b3c4c509e92d960ac809e96c7056c04f42078462081c5b0c1a503fd2d7e01b805c8bd317a42ea4b5d808a0f1a5adcb17146517662ec83d896b313e42784b578156012a2a0c0c90276049e0a481270a8203ca568c1a115a12d5601f802296a706745684b51888e135425d4b4f811a022c2494b4d82ba033c0854b4b89a213922bac5750b212a6e1538a9a969308d415e4b4782d210aa5a2cac308562d0e2de85f09683093c16d4b3f89f613c259ec3f307752cee1d283e496730e7c2bd430386e6125217dc2fb00260c0a59bc4f909c92cd61ff842a96670fbc1cf83b687bf101c1ef4b31872a16341d84b2f873e0eea596c29f051d0f3e26b83ce9657135c1404b29873a0ee2593c05b02412c961ce83b696470a4c278426d84ba09b2590c29304d52c7e1f8833b07c52c762e184288793135c07e83c896370ffc1ed4b1984760ae258bcac905892c5612c82909627093c16a4b1180c2017c587c175027d2c362d784de96170e5c1ee4b0980ce02dc04f4b0787e20fa2582c03d00fd0c36186859d009d14762228478805f0294017851c887700d403f4415882a0e941f143e182ba033c096412f87c204ba21ac43b09d610d2581c3a507da10341f14b0182aa04b257fc12d0262035c1f14afd813a0e2a574c44d15d1161e04c818e8a7f018c115853e85a30b4416784f08a7309cc29c42ad8b0e0ab257dc25d04d12be60228163013d2bde0b2810295eb08dc12a4a85950a0b0a29cc5bf0a722a94551452b808a14aa28bc0a1004a145a579c0a1004a012a578c3f709e12bbe144814b024d29560b38a5495cf1254249854b888a11fa0bec39d0af501ce0be80730a3e152a572c2e505fd2ade1b985da94ab090c52a4aaf888a117a28bc5170095154e12c828a8a43154c29045e787ee0eda2f2c08b01120ae22f1c47f089a06fa2edc2430929174612182b88b9f0074068826b037d17365518537155d) (ReplayFast.packedGroup 6 0x412026c22304910096012804c988f022404d838a86870da41a14c3f801e30fa146c25b0519311624b8512988705840964c4182ca04224a4c06300c2252261fc01f05f930f60318223154106b6268868e82bb11cc01a40b98172082c0d640cf819e05721b3c36706ba10a2279c33b160d121e243840509e52ede2078bb707c530ee01f81be9873133c2734c37959a09aa57dc3f907c52b7e1498afa94fb00fc6064349899229f4543430b94ce0e3a170c0c10086059c56f420186be0b8418541ab840207fc0d5847880ff02ec1b4834900fe004c1a04c2f985e163a530c3ef14c130d64e0827313e5013e055804e98672e0c618c53d0b15070e1b2819b03850cbe1978478985f15fc6154c2d824a2b4a615c259051930a6022804302392fa6238845e953b0a5c54845098336142454e4143821e050a2e0c47117d101d60528074881b0fb420641c388aa17042d241438286302a001c04b0006070a613c3f30879309614b84f09847042c610c26104d52c5e58b84dc983f016c07e811c822324dc088896e983b0ffc5434c1b88f6290c231456b93ce26cc4ad856b1381306607f8756982f03fc1e54c1581ee0a0a609c0fd079212e45954b51896e12bc140490f839206b2482c3f9086d1b3614f86cc91b7241446d890e967709745a84571853e15c4560440d881a2cea345c68b126d30360368c0c8f0b0a8414f878498230dac2104c0f8962117a2e9c5d307cd08c611881fe82bb05740824c0d85c6008a605c0c901e53026141827f02c604121c2c08907090f4e2bf811307a60a322a2c22b0a891fbe3f783e88a8b0a242a2458b853e0b12142c28504f90d8e03283630b1500064b7893713ce270400089a0980f13544f084ba8ffb0a7c3fe4c058506300e06984ba959b097c130802293c3098c4f04a3b82ca047a4f0c2650045265e25f8a3a9203278450d8289132d144e25f851291b7100c48046f991b61be246ec85b15821f7a3ffc0fd04f9145e49b851712b51c1625c827e851f0a7c566828e8dff0a7c15087fe858327cc4f382c113411b7614d86dc8df3237420388e48def1bdc37f84070df11bf638283fb0df9203641e82a710190f3e08083ce9803099413f4bff82b610825fec15905712fee2fb8ac696cf0a7c5b34bf981fa184257bc3cb15ee0f125fbc4f916952fd60f88b5f03d529ee2038a7a964713f45914beb97d609a25f9c2a1058529ee1cc8a7a97e3131c1e184f297df14f427a45d9898e101c1cc85d909e50e16046842286fb0e141be809e8a8b032c2a241cb8892072a5f6cbcb004516a617883ba878716a41e145e9897e17a25f5c1b50376008a5f4c4d503a2111e223845e97cf135c54b4595873216541ec4be5810a16642054be3898e0e6420385d909ed1bde1ff84030ded16562ca83c287070dec1c14be187f610aa5efc08d084128ee51d84de97bb026c1c64597880611820e5c1cb08bd13fe27f859705d92f6e26a845e8017150c0054a7394e6137a143c0fd050d2f6612b84c304e91fbe1b784208fd3106450347e18fc21fbc1fd87e88fc3100c1ff87e0963b0a641694427934e285c2138a1886870b8c1a14a2b87f62c745154bd78806171c35445f58bea13d25eac4070d512f4e5d282a10be928a62018a288c6711bc3194a4f88de293a5e8c3ef165d2e662018a988b6b0e745cc45958b2a16d25e7c46b11712f360ba842a961b0ffc5864bcb89aa112425d4905880e0ffc4824bc9880e240a5e3c39109bd2f1626984ba8a3702bc28d450d8a1a13725e1ca73158d2f0601f82fe977f03943654bbd880613ca5ddc4d505052ed626a8bb48b1703242c54a93952628ca5dcc18b086d099e12b8266807700ec03f4bb786d210ca5dac1d108bd2ece0f9843b043d2ec626984589527095c5494baf899a118a5d6c17502e21c1a5c7c295171d2eae092874a9753126c1614b8d971a1d0215dc09b05752c3620188fe8b03160425f8b0c974f0a5459f4b1d8b662c721c1c383013d15362a684de974b132415084f49747134c1e24a7f853e2b1c53f85529743119c2308b850bdd2e7e25a84af078915c62b884f4973b12142338a3c826b057409a4b9b818a0e3a262ca9309c1118626284609733133c1e24b97899a116246dc3ff0806236a5cac0e901ce1ada4a2c39707ad0c7618e894492cb0ffc4b24b938a02047a00ac015012a08122f4c5e909bd2e4614f886a968b100c14f817516892e3e127821e96cf12145b34b8d82e61b8211cc47108b9069e0d3823904092e2e0aa81949713094410f4b87854e17ac566cacd09e92e162d78ac69537132454d4073814601ca29fc14b0a7d2da61b58b6880eb00b403a435387e20d4a093c0cd024d0f7e1cc83de82f704540bd41f7845607da301c3f50c0509ee0b1827a97070a8454345ad814216b25c0c4f915d904be0b0812e948708e45214b7f807606fa1a2c34506860e7c17183ba96fb2dec32f400988aa00225bdc06100c62c525bcc373047a027a33cc679166619da5bac47314a12dbe26a828316bb12dc22f494f89720a0a280c121021100260048500838f06840e3486788ce219a492c467124904f609e894f12fd29a61f983b688d311a42358926863b0c745344945863a25125abc7d1114203a43a545379176119c45b40f58a6e03d254ec19b045a070221dc0b5087529861cf83e49453))) (q (q (ReplayFast.packedGroup 6 0xa6c398458b82ea162a650cca109ae0e946258297195b2ccc3074bef82ea2fba2c0c581176d105e1d28b8b032a105c1f24cab81d21b7a36bc6d70e6a039c35646d781d2038c36b434987f203b41a442c782ea0b1c2164ca196660a5c14a84ef193632843a787d5195303a445f4ca1993e328419d8bbc99430e941f183e907f2048c6508ca78f7632964108ca381d21cb2650cb830bda15fc2f58b04993f21ec3a08c9d81d21f2a64dc8f919331ddc07487fa90d321a44478acf125932162778b2498d712cc1e54c51826e162a607c0e90e65301614f85e897971d04074887a8f0f23e407487768f0b1e143c34bbd8ee61fdc07488f4976f0a7c6154b058f86215e42b80e90e711b1e36383e881ab03540994825854e2a1a369c4c3097e2092116c0c50da5070611681c09283131c5de440f8632250219bc337081d0136052804c94f7018c628494983160482458c3ed176d22b625a8c0e914b031c28f467b89fa32121c3c38718d5173e1fa86548b530fdc2d4433387da0cca012c0a10049111e26984468b4b017c4a445a181762c122c4c3f3077915861328c048ab3131c53d4507801e173a1c0c3f5070112461318bca8697229445884031159070e24881f081e705240794005833616942ac85070696070c00281b0869712844f342fd807a0b8c1a582fc8387115433d85610b12070c2d08319126e079c504494f8962253a64bc3f309f210ca63dc4fb18f532562c58ac915112f0e2388a828d1f133c34744ff89322f0a221c44309fd324e1538b9c87230e4451a4c0382b6300a648c1750a79323e17b83b8991b11cc5334c8b97ee042a644c1d104f9321e26684e4858f129c16346d386da1b4a642c3f317712466092829f0fb51df648c81250ef924c624289308a3f0db41c740758ab2147c03a4449888a11241024c8388fe11e4640c23d09291596031856498ff07a463ec23f03a531ee14982690966139254cc3ff153131e61d28b1e98ef2af425a84f28bef17dc5444bed8daa116a561c29f15852bbe12982da8e7f038c073873e8fb72a54378c5ed095715fc2d984aa8d8f04b4099816107c5161e04585868d671acc37880e501d21b1a378c6f101c61f6a040c0b701012b9601e8ae490ef0a6c1538876801701840ce800b15dd0d7e032835e97cf021c047819496d707245f34815902a09f251fca3f07952cee12e8b3b17d92a5e26981d1152e03f425c83ca901f1bfc407453787fe2dac1ec446988d214da63ac05b08e207ca101c02103fe080c11e89f498e70be41da4c71852609ba637c4eb06a908e60e8823898af13b42778c5698db00dc08e4c6b831210d23ebcc6b0ea6038c3eb4c6b81ca039c38f4b6380da0dbc5b14c639486317e23d87ac9807297c2104bbf896212e41404b91888a11d25b2c2f30add2d560b38420957b0cec23f46d5896e12bc13f452d86b6054c29646d384862d92366c6cd0da60a8415386d48a1309cc2844aa585262a42532c48f092a0dc423f4943866a147249fc38b07ea0e3a437c0c710dd070613981c090df08dc55e483982c6042a295c0c30a5520560ed82d281a30344601459f82ce11dc631842285cb0b945aa430f861e11542cf8aa50cf5201653281c486870d1c1a1430f88aa0b741b2830e8f2f1e5c49f831b14411e5e189831712851e4e5c888908f1b21ec14f88568f172054437829b10711e1e41b8893053621b23c2c78510260a9c421478585420a7c40146e5902a0a8414f88048dbb1b743c3878d054e1e5a36ec7850f160a6c3c946d38d9a1b743724491892207ca366c6cd0da5210651988369023204415388408deb2e5437a475982ae0412115c06304551c96299855703ed1b3e17182fe8d671acc3ac80e70e491b3636686ce972b2e545df872890030a7c15088009103107c2e9809e90fb035409647fd85421ff2411c82310b60a6c43e485f90be209414d888092830c6c18989408023004401082fe978b0e745e2469f83a207c234dc69f18be119c34d453d8a7a2e0a52ec06d00ce0d422e9c093011e01b403485d2843b019c03584ed043908ae1158a5c8d3f152c34f4459896612dc22c4c6995ce11f2633c4d109cd149e048808f05710d7e1af852698cb0244043825498bf317c3514b5d89662d72631c42118c30fb41f44c5f98be189434f4c5f88ca139a62ec06d00d611fa621c46515b52c4e14a8b1295b7074422f84b704fd18f6149863c802b087410f801515b5103e00f83ab160e310c1f143338666103c1f14bef853e2fbc2c54c2f853e30bc2c54ad595aa16b262dc0bd16bd16761fc8b1e8ad3118c23a4267898615a413342018b3a080205ac32b065a02d4582c34d1609316623c88d298af060c2098436962f130c58b46638822198a3adc75b01ce1c9a62ac46711e51c2e3f286fd81d21d7a05ac0bb016a0cb237bc6f70dfa1c2a59fc3f7167d314e05e819098a302ac627c2230109313626b8c4b81fa0f2a354c3ff0d510f0e26383c309ed166e16f83310b360bb2557c39d07912256153825b0515211611681c48e0b12c43824815912a2114153881480130d94004452f828a02c4297457d945e0a6c2be463b83a207aa2b7c3f7077914f629e86348aab18ec219449389262abc24a4521805a148403a45238aaa148a2a7c54f0add03ce06680f2835306a40ff467386de19ca624c3b70746) (ReplayFast.packedGroup 6 0x50c0a48175192a13bc5928297024a01bc235813880df05d412c84e1098a175c2f081af0a9215fc2c98b0f05220b2403780f2829313bc5928143001632840a4816b11ca04943aa416b8016053607487688293002c0a18581029203a43b741498286002c2778b250b0223c20a1c4ef164a0522039c14300e60ebc0a4c2971609050e277807302862c9439a414389de0a5414b80730286130c0058ca1164a21544298175029213740398297029a0ffc015414d89de0a5414b80730286128c21685cb0b261294164414980e6002c14a829709de050c42a81750bc2164c31a802a82871ccc3df80e9164a20f2039c297052a050c0a48c9d00e505260a184ef052a2c9443d414384b6130c1df829b14662d6c13b85d70baa050c2bf85770a660524517414b8536130c2c785d70586129426e414984ea155c11481a103f104ee1b883408273228c3a680e90fa500a626b83cb177e00a415c412780ce0862087c2c515922b1a079c1f51969037e5ca86f50eba038c3ef40dd824a043a04ac4ed15d901ce14a874080e3123428e4047824a1f6a014c4d701bd002e14b829500e2315c014804700e6002c3df897d181e20f2005c29500e2315c014800b008f03f426b8047012a0f2c15c84b9050d01ce039800b80e2315c27684ef001610cc21e841100520a54650813101fa135c08e80dd01bf0f2c5df823f129d03760c482b9013e1ffc035869b03be2402039c071005203f42768aed04e23284277800b087a10cc1fc8c57026204341df8297052a17ec015807301be120c06e8977132a285c0798541054614cc4af8557041a08544ee8b531375037e01580df0a261f14074885881bf144c39d40dd81b60824109820f0b4a03741ae80df0196049c4b9896b128e029c09d853e824f03cc09385410a662dc44a989510aae0a8c5a940df9322258c4a682a5054603240538ab081bb25ec4b085411331036e253849913dd01ce55582b91632088411f824300e626544c384a1133101ce065807312ee27742e689c880e701cc4b684a112f501ce030814901e614cc2ab807306ba2ac405989bf15a2274a039c9e315a22732014c0710016328414b8295170200a2015c7c70e7a03a442d402989da315c15a84ef087a05a421983f9026200a403987330f7e211c015884880e701cc4048807097e144c24d854c80e714f43e388710e7a036c5ad402982d200a4039829b16b62644619877c80e700a4039882b0c3a1cc206dc0e90bf6208a039cc05053e1cbc3288828805300a440c88170e561ecc015c5e901d217ec4064029931627cc03982a7024a2212005cca100e2315c098898b0052279c276807109de002c21b802b0232048c086821300ff14c428b402980e2002c14a8029078e03f415a402980e213bc276800b086e04342128ca1077e0a54014807f041a085406d814b01ba037c0b5813913be05344b5416b937a25a40a6c3d506c214ec0794139821a0efc0ce81f70ace14d4079896e81bf276c4dc8975033a1c9407940dd877e04644ff8227029624dc0558a0700c20f541b08be481b7286450a89d9029a0f541b0840b0b76166429a8a7b01e624f452b8972805327cc038800b0246328414a895b182600a4503853107aa01cc39b402989da01c4277800b086e048c0868ca1005604644ff841d126e27f42988028817706cc0dc802280570f1c005c02b12b601c421889a102821044209810d084a0a54033820d042a084c2d080bb0242010c04f8221023603f415a82c101b627ac4e989b113da032c018813705ba002a06dc0af0492153c0bf4073995e036c3a3402b886201c4212810d134204e40a0802b00e5036e153872a80e317ec36586af19421554209841100e201140988297052a036c2c38b0905be0ae45b840db852e0a240878125099604c414a84ef09da10f409e807f041a085410980bb013e08844bf8993130e26144c080af0062067406e816b01b60d7a06ec0dd0d7e1b040b680df06bd037607480dd0dbe05b41af410f8fae1bb407486c280e332842aa841302620a5c35783bf052a13bc27680710bca0ae458c8235031e0884121843d027a01fc23e8289021e04943eb870280e332842aa84130262104414b86cb0d5e0a5427784ed00e210f44e780b716e20b7e144829f05be038c65542df8d7e03943e442898e361b5c35e4071994204c414b83bf148e04f4033807f041a085410985a1017601c404f822105be090423e810f026e269c4cf82890e361b6a087c97f12c6264c4c38999021e0d8a16fc2df12fe258c4c889850a72260a16fc061026e032c4b389a7135a266c4d5899d05be00c4284471b81c603943e046cb8d961abc14b85fb196d1bce26b8b6c8d971abc14b86cb01ca17ec3ef46af852e0a54357872909da1c6c38e86f315da1c9a379c4ef09da1bca357c29709da1d6c2aa83f90fba0a6435785e915da1cea357c555052e1d6c1fc86af180a13b457687748d5f13bc276855508260a5465087dd0bca063c21e82b904862c64357873f073a2cf420e847d0e851f7627684ef052a0a5c3ad86af0bf61b5c39f829f13e5155627684ef0aaa10dc4e78157078d1d6e5ca85fb0eb91abe35686b715da1abc35a86f3992a30140b489048d931b243ad80e501c61f72364c6f30d6a03a43644cb781c61bd265ac245043132ce14c828099630a6c1464caf853e)) (q (ReplayFast.packedGroup 6 0x8d423582b7057222f44258333115e145c1c34333856e0ae426a81d108ca22b444d845d15b60ccc12184928573062c593423588d608d43af88a90aee1bec15c826d81c61f9211ac46b046a22f43a58875068209b445784071232212a1a0c46b09b20d02136c1d108ca22b4235874b0d3609b43e880e916662282136c4d503a215d41368442870f125c2ec4283880e0e6413f8283053203b41e142358b0208d44498883070b101c62242358b020adc11a8a350bc2164c1c282990ac90e1625182c50eee05c438942358b82074426a869b08ca016c2ba869f03de02ec11a8255070a0e1a11ac4d5046916062bb8cad0573074426a825d050615940b182b9048608e22bbc5c103a2135434d846500b61a7c0f78575017604845228235846a08dc5f6457584ca30522b4cac10aea2b3a2b3c4070bd1159626a8c428ac305f453544a3951217842c98997093e0b0a15bc2b70ee6128c15b892489470adc23588b909460adc0e88465176a08e436a84ad0ba1128e15b846b11720adc2328aa509461fdc071870e8947016c562869e86bf158460442f38946125c5eb426d837609b215bc4d9056e15a423442b785e615a415b42f386be1a6c23282f3153a119c2b385650ee1159e23384d90d3611942b387f5049e038c386805b03e606e40d983630af629aa2b3c69b08ca159626a844503a217042b242f386be159c26c856905e51596127863b0ac202ea1afc4650aca0d7c15b456588ca2a74233835f0aca23ca2b4c46506bd159e232846712360d7e0e8844517b50bce53583f702fa0bcc5978467111a1dc4488890702ea0d7a2b2c7f501d21dc22abc18d15dd036e06d8a028aab19544594551894a125c5e9450d947a126c286454f854e30741ff81250de115360c582d28a830d2c1ff8407114d0a3602388ba82970a9c51b8ab9150e0fe4146812314c1011e425881b117a14dc3a5814b0a120a9c02383ff11661e6429fc3f30ca9052e40d88bd109614dc43a8b330a2e17ac2bf814a8a7704dc2f545378a6e2d5a29cc4fd0c3d14de0bf87988a6b0fd46124517975622ba1eec48b091a027a039c073101601cc43b883a80e701cc14d87fd103904fe09f83dc8a132ccc45744cb86c60eda262c4a50a990d0642588bb10ea1d2c45486e7146a05c426285e10b260b143cc829b068113163a586e7094f038c3e844a198e6008a128c08b15f9092e1258251013d12660458a4889030a942404409896a118a0fcc2530811010e02181f882f3010c0bc41a18086068205dc043017508b6021822c88a7010c5b1444380862cea220c04315650b9602182e48863010c437442d8086301a205c043110110260218adc880b010c61b43d5808630321e9c04315990df6021837c879f010c4f0438380860e0a1d7c04316110eb60218a548757010c571439180862b8204fc043013d0dfe021837e8047010c0114363808628c21afc3fb07210d7657f83e686832a7440d42ed888a306a16fc33b157a11f42228ab685bb12ec152c04315d108be0218bea81a303440824009845e0022151c293052313f40c582d6808b0fd459140439852011402181110c010a2e25c8c6a850f287c22989c684ef30d44b742758d2e12d458f42738882110a12dc513093229ca11fc3c112f507de0fb897282db30a46388b2109720ee41db83f704c205b453e817f096e12cc25c822b8352234a114c1d90ad106a623c847f047a06a20b6c25f1641029e3f0816d0fd50296052895901662552052c0a5014e2792111c00b043d088651183131449086602f80651295070623c81c0842b04945f142138192067a107c5330aa20bb2104c4c10da507e651883ba83ef0f0450c41c1834e086a0d0c3ad0756008a0cfc14f0455067621e815b086505fe14b841a81eb053c13980f5038105e60358b788143057c43e4009814200220b7c08901360e3a0b6c7f3080e1f8a0b5cbc9124105261ff83fb1155050e5198a39174904e623484751411012e01380a9022a012a094c0c7071d001650589b3140600144e040f3926224ca06cc4b3096e116a03ec35100fa0d3a06bc1fd089a243a04ac33b0a3901be13280d8801702540378775001601bc04a812901e613bc07480d681e704a4074813902ea01bc6508095190a23a442c812500de025409c885901e604a209cc29500de02544484129812a0a5c03787f881e730bc47e40d7964a23ba057c17d11a501ce3fe884c80df01cc65080af052e01bc0a180f3131604943f640af8266035c05740f380de0a5c0058ca102860a5438e87210e3e03cc394407380de01cc14b8719190a1ed465087b7052a002c3d987b902ea050c09283970a6e1ef2057c13102c20f3a037c06f052a02bc1d78bca815f321414a887b00df02bc03984ef164a03a441080af00de13bc5928c1f0bf9032e14f810e815f050c12c800b1942032c094876f053e12fc64a8c05151210242fb85810282175c2f0857f07a6164c145819f159e088c0578564825332840058143019603cc3bb40cb84b218543b18767053e32546028a89080a16040b781790bae1784065812880df050c12c814900de03a40708777053e32546028a89080a1604079816f02f2175c2f08061025304a42bf85930a860a2c6278ace80df05242778b250286328403787530eba03ce1ff8c0480df052465084ef164a050c0ba8c9511d6) (ReplayFast.packedGroup 6 0x8be13584b909660f12115cc21020504a62228bc4820f007c17f408386c60ee2004c26902da0a4c0048601010e094c05e822f05b613ac1db40098ac209a41498009025208ac0418577020e18f456f8a6d03e618ac12f83d3051a08c4126825305e2115a083c107154a18aa083c009052609a404181b505c6041c2bb822b0ac205b4202844b154a0d54224848196c211fa171c57700da0b8c2024457863a311c24040838526020c137435583e218d40e18c7d09fa0d52115c1b70acd04a652880098ac209a414980090aee172c5c881290c7a2b7c536862b097212cc12f85fd07aa11d4115824f0a3a076622b81e8825309a42b080090b962e441498577036e2a943158405045e0b8c13584b303510026134800901062b7c536862b09720a342fe8b3d07121e5a041c269036e2a94315822f0bfa2cf41c486d2801331ec1348293167e18cc27d816d036e06ec0da81d903c62a941c9808306c61abc5e88b3d09ca146452f8a59092a04a40a48009127111763cb828c86ab14641694269852609bc1348561052600dc0f081d703ca06d40db850b08ba2d7c62d8a510c76022c04680c105b613ac1aa861f05262d74135461f88d212544e58651144d187646d892e88bb09a40db850b0ac211743cc45c180da0ce4202445d8526078429c861d03ca117423485c107120bec11045c183ca187422e84690526078429c8057036e06d401b854104420bfc171801f08960d4436d8a7905b115061c7809306da27d4202445d8526078429c81b7036a00dc552862b080a11741c482fb0da1117622283390b8109a622e82930a821b5c56f826903e6187c23a46d78ac206ec0da81b70c7617343cc40099382256c0048a0a8c770bec17f82e313ea112c35f847e8a830a4c1378561037606d40db863b0a821e6231dc44505fe0b8c2e0c47f00e207fa2a0c797154a18cc2a0804505f6173436145418c762a9422e85c10a820b4a22ec29304de041e36f81390dbe2a9431581e303aa09341298561020e1b5c0c283dd08b91b5e37286bc820f078c0ea85610c761b7c552824d04a6041c34586e90dda011436b831c8ddb1a2c37486e50dd91ba602386e88ddb078c18e46e582de2294220851c8dbf078c528461f89f618cc30f46db87aa11fa31dc2930c760482240c38b06da110404984808daf0e2c1b6845c80a302b4028463b830218ea369c7970f311b46501831313f91b2e4c489368d87011c44f46c194ca11ea35fc23d03fd1af618e828c88fb11ec23e806d05491abe14984fb05b518ee548863a8ca31154468461d8c3a294231dcc230239146604585188a8317a40b78a9f071d146604c8190800702ac11282490ada14642ad800285c30b8421b410785262a44083449389aa09fa1a5c243092505262a0834b029222d2094c1290f2d18d60f88c7d05a9187e63f82d48c3b079463d440f86d610da190c40f064118065af826e8aaf13f42ab45fd87ee08bc1db45eb896e09aa2e6c5cd13f904a60948b9b05b517a604e8ab48ba315843fb438d818a0e322e6c317126d172e14985b1096609aa2e0ca5f17350c865028935064227ea2ddcc51176d13d641984c30a2613d22d4c29b196204dc58b45a589362fca2cfca2d03d108ce11981d28b2b26842ca8bad171a221a19bc3f1066d0866030821887430e842d4459986e6167a2cac7410d6205dc3b445818da2038c3964107820e0984590407980f22e2227ac4dd0baa178451b859310d2126c3c284f5125915de0dd826e845f0a4c25c83a3074208ba2b3c24f03e5144e2b085128acb06ec638456182fe1eb228fc4fd15950e0627e818b0701145e14a824f0a71144e5de8bcf16ca234a262c0d91041010e01182ef00851306372878a895b12e41308af684d3097c134403b8076085a10dc0b70435129e48b83fb1215128e25f84f4892712b415e412b834204ac58344498116073c5fa4443811a0952210c07906a10ef6069828087530ea41de43e9811602741c6427984f204721e1cb4f0a3d0b461688438877b135c60b403b8076086a1c3c3fb12450e16046809b03290d3e15c807c86831e04199c0e90f3905ae0b5890c835706ac23e42b981122f7a15bcb310bd908ee11d844884db0fdc1db83f706c60be41de4239884205841f44237896a0eda0f6c34f15ca0d420e5c4bf07fe29ca06cc0d909b207b40e58469046e1584233870d01ca23ca11bc1cb01b2136460f8468839707b423580d9152e072c373823710ea2a94253423781b2072c2358a970dce07b40b8846b117a12fc26241ed88ce1dc4235874b0397036426b869b08ca07442e08bb50472072c2228c19173e008c55f8055046e0cac01f81ec81b3119c06c892908ce0364483877109b211a415b826d05720e1448842b988ce0ae41f6833316461fd2199c46701c61c3215cc69b08ca062c02d811f01f60ae41bf8a8285730abc126854c84db119c446826d1222101c48c886684db119c13687f5153a1eaa136c4d908d2119c07488f3167229aa11ac18d04a60b4a06cc46b056e08d406c875f11520ae4552826d0df5036611a833303a21194552834101b20f0c22187ed0f8604941c3444388860a64249856710c1124e07182150e01110e2608c8901da038c38086d9080e04942ca43c38ff60a0e071871281b313543bb8765080e0a0c289848301b10d065528cac8667)))) (q (q (q (ReplayFast.packedGroup 6 0x8c42ae898b055a275229ec0df090a1aca0bdc4190d161bdc49c89a302f626320bfc92f02fe0854435421b8a7a24ba01dc295059a086c01d44ff89fe28a225dc3f1174d0ef61de84ba8a830dbc21c453d923e24243ba8711124e2e645a18596891b123417645318cc6027a293c3f106761b1a291c40308c310a45a184608a4330ec1dd435187aa0d421eec4830129023622283dc80fb023419a807d035505ce3d486bb02e61c5a231c4ef09d6118c16c415598060552231c2d714be07e206bc26301ad0f761ee84628673111419c451d896a12e41af4413819e104c0bc42b7856e2502269c08b15e905e61f784d281af06cc06b4161963e1a5c55e84f3057205840bc451988e21a7a269c39f036d12b658f833b038504de09b8ad2894f098c5b544a1867629dc1bd8c83096a13cc58f816118210106029804089270bd4194449183a213541698c8918021d62240c805049111f61218462866f0e7c19b84910941010603d82f900810ce617882e986720ba2093c06b024d119600e826303923022223c447042d115e01c82fe884311142104455888a11c4210c3dd176106960df81a50bc5070e0e18478881310244ad4383927610244ae435388aa27120bbc1770d2e16142418456869f2e941a78b8284eb0fe413a4071888a0fc41a9833b066e01c428e8abd03fa008c09583dd0706108222ec12309e50f5e02d824f052a085c63a859e86a701ec17a8352865f1aa419783d68197058c3ea88d708ca036413488790e9e117446581750196213a232c26910f21d3c22e88cb103e235c07488bf19220ffc59988c688bb058c3ea88d704d221e43a7845d103e03645638459109d117615080e908ba22fc4618b33118e101c5f181370a79117607485fb117d11662eb85e10afe164c2dd44578be62e92216c445085909a6134846508b90d5606c835484d3235c22b816304d211643ea445d8f360a541278bb288af115c0b187d484d309a429f879a84d309a40b187d508ba1baa095c00f02550b4627e82d08257023c095415582aa2982237c57f0aa5117607388be88b32b1c2eb85b308b2116e37580e30e9d1166465874f109e2ccc463854f185a207c4be88c288af32a43a7444989fa2ee2207c40f08790cbe241832e888f069c0f4444381fa1d5a211c18b083f03f408d441b85a6046413e41498832281c501893706360522209c16514c1059e27e843705a6059c211435d8a6215aa0d8c33b0d2e0fc4641837301360d72016c02d126e06c429185ac88132b5457943e589de087a1e9c121023a0f0e0ab810a80fb0db403e43938a42279a044c08917b90dfe2228462836b00cc2cd4163836a058c1bf8a9082c706d454e81630f5d021e043805c83af075c13e437f89da2d2a0bfc793125d00de0e481cd006d058e0bf816284070a94101802284bb1a2c35c41c386e6320a0b1c1b504ba070c1bf84d503a2124c5dd856102c6111425d85270bca0f74204437f836a03640e184e10baa28dc3ca87910f622d9c3d5435588ce20c20bbccb102ee28ba137c26f100220420bbc1f5024631da0b8c17106aa05dc3b643558dc605c43a2434f87f2120c13a434b888a11ec521845a85c70b8c35a434580720172084cc410212055c21b4097889a025a19fc2b906b90cf61ea8a52865b28ec5c9432798220d3a18ac385173506d60da829703861b7415a89f280e701cc11983070981025e04b82a4857713e4643429b813a0aea114c46f172d080e101822884df2194445829b105d022e045808d092908ce42f880f054e1bfc41f422191e2238c51588ea83e7088418a8319144107660ec81f2836b106c0da87ac837707cc11981ee836b1e6c0da826e812f01ac0488096836b06ec0da85c10bd611fc35f84788643233c44f428b87420fbc14586c7067a0d120b8c17302e22222171c70902ea1b8a151c3f516b10a4e04e8442817f02fc10f428b803e0fbc19f86c684ab0264044825484d3145c3cd4261866e0fc42e9802281e703cc50741c382fe1eb41498a910c560a4c137817f0aca10140e185c10f35097e1bf832c847b12dc2598be882db10640b6422f864e07941944097889611f404b8494845711cc3164229867211fa0e7c0d90f5d070e225847908fe08f424041b78fde0f920b6c61d140d05ae2228071090101160b58b0d094d00de0ff86c08013002402282930aae180429c81e104dd0026552817f008a31c40eb81e1006e0e4c004829303ca06d413584b9096612dc1e9844702da29e42f485db18bd05b6169819707950116552816d09fa002414980450a720b6c0c2822b051609aa022c00902da0a4c1358c7103860b340f184fd039e01140db41cf97020a342fd832105f60fd421c84131691070e25984b909fa0a4c15182d7030a08ac1e541b7988e2d220b6c00916e62a9431581cf02da00241498565080a0cdc23a81b70386026404e8228836f15941498c71036e094c11785410f5908be23a86bc8453107c11741cf84be05b4149828d18e206dc0da81bb04d612dc13083d3040608a45ae845903aa073c13483c30b821202134c3210d9e1b6c1714229801206dc10184d303c608a4134847f07860b8e1a582d9169e01f2134c3390f59097e0b6862b0bf905b6552816d16e600220b6c16d071211d418e86c282db097c14980090bd62f14269816d0959097e1c482fb08b9) (ReplayFast.packedGroup 6 0x12620182f309fd00de20185c7128100660b187fa800f0f4420c4003800e000c0b180010bf6183a006c1630c1d000e00180190c0e000c157800c8033019c0348aab027a186a003c003055e145c003800d812601b40358ae70355001e0c5851700060ac415784fd000e003405581ab003210e41b983ad00ae2b9c24a8b6103b100660d5836d013e015c045816b03b10036003851700060ac4157800d086206aa006c003056207e4003818b0a2e0abc0d583730869001e0c584fd000e02ac21e80030562145c157837d0f35001e0c5800305620abc12981f908820dbc21a400389fa08d45898003000e0a440c5854d09de0934006803701f607e400c81ab0882150200cc43106e610e2006c06900d601b434d847f0daa07744808626800f058c000806b002e01b4047810516a211fa001c4d700062efc1e540038092061427e8b130032003400181630bf6135c5c0805505aa09340fc833506e20bb400381d5040e1b54360405587c21034024818509fa0034001823509de01f40e6870500aa291c325405581fe0064024818509fa08d458985fb001a000c27782cf00fa0734142826307c210345c084330102028c10180550925028e0b18673045e001a040c4fd1626135c24681cd003208d45fa8b8108e901f622984410865012627e8b13001a000c11a82d705a613bc12680370202110404f836f05a100de13e8b51191200da00cc0fd0316205408f400d82c6006427e8b13001a06fc5c085fb0c06032c35140038846135c27e8b13000612e425b81a8800717ec27e8b131606135c5c08235057e2cac13f8135020207440e68a43013e104400182d305b206ac03e853100860204051847508d202945af8048800707340e88b8102c607740ed825f08d22404144800281bb062c055851e81b730c456140d3878225e2043c00d010d03462c985850b75033e11289a8819b0f2c1e383a514c500ce1ca840312820adc5f885f10b7a10ac01985bf0612083a05bc403072a25045f885f10b7a0c32054c4f90a69003e00781068143087c3cd408d83ce079410f405987ee1e6a027c00103261652026c49508f5010e1b68494800f032c36440018c1e001c0218000809327a44da856313ad010e1f98a690b1212c41d182f708ca010a003c00104560134003804f0092093c0f381cf1411013e1158471009d0126000822b009a001c0248059011a0a6411586c901be14f44cb408d814e0b64169827d0daa05a407680cf02ae06dc068841902da12f450380d909b61bdc2ef850f022d0166000822b009a001c0ef804e809b00040038059045601341fb802703c20332026c0550996072405383b6804f29bc05540078002001c26a81d10a3211c4232824f03de06fc007823d1811001e3078027000e0004053824f04560afc02682b105960b3404680b7015205e41f7812d003a1482046c3b707ee0332026c22b04fa104c0468157043601340f183b707ee09a2046c463076d009e00381dd000208ac013804f941203643644027800e093c01382cd04f60972013c007049e290c0ea81dd000208ac0138b33009b106410d80d9134a24ec50681150ded009e126822b15b2297c2958155079a2efc5a8847b014215ec134400780020c44046893713ce0afc013804f000e0132053c4b10a390236046827b13ce25bc0538151140e2d541b5837301b502ae2758b76815304c40bd40a1891e1064050408d800202344f989e712de053c053c96f126e09c408889d1019203c2050c04501e5023616c82d30622033c0ab810501a606dc20c808d140e27cc4f389371316054c37b80a70156089c030802701ce149437c836106b60882046c2d905a6055c624400384e227dc4eb8545131d000605482b103220744046800104a6079c02e800f020a2dba000c08d0152000427e8003055e0b6c27782e1087902360c8800109fa000c5a081d101520ac426a8a8b0142094c04687ac814313f45a084d508ca07440f481af037e2dfc0078105025a1a2c09e86b50d5a1adc2fb86aa800706440e880a900020afc0c682cd000600d462d805d001e2c041ae400381520ac41578001031a027c166819103a2113c15f80a1022224dc4f380031381028615884fd019e041406988b114d2262c05080dd0511033606588d48153000427e8a8b04e22c4c0e282d305ae0934277843d086e0e441d58165191209f440a868b08ea11a452189a51276263c0a489f712e2275c05480cd033d07160008185032213540e88c89180204120c8ca8b027105ce00e800f037d05261ab849506ca284205bc5070209028e23a846913ee27a45fa8a0d140a24ec11380ab1486054c1ad89d700c62a82050c9c1057e09c416689e7044a07142ad856d009a00d462d856a809b27044f38225126e02ac124400195160afc1388001006a256c05082af0562314c4d080a30272113c26a81d108ca2704026824f13ce0894240404d857e09c40ff89d5038e156c2b6804d13ce079c50480d902e50286118813880032a2c00081388097036451e400184e213540e8846504620abc158804b13aa29e411d8205049e0d7c068837f0972028400084770b3208b41f58148809708c415881d1138224dc15f82711546156c556856d0a2a02dc02589a0816f2b640c880b713ce01344ad423183a2270426a8465089e0afc13889f31912124442280cf049e)) (q (ReplayFast.packedGroup 6 0x2de055805709f613942598b210c661aca055c4fb09ca12c42f380570c661d4427d84e50962015c31985e711b213ec27284b10bce29a404a80570c6623340a48850812b015c27d84e5096218cc576809511c2179c462409589f613942598b2115da18cc02b87e701d21d8202bc4fb15da02545ba88a900ae139427484b111be29a42f383890d96079421d8b8f0f35025627d84e908e601f6183802080af015c27d84e509662c8464c405780ae01f427d84e509662c845768a8b0e460394362818b129218a428b8b4d0129015e03e80e901ce1ac427d84e908e62bb4545818b129218a428b805703ce0b4c06e80ab1072103c21b801d14f2059c1c582df0f5901f627d84e509662c8403e80b709f62bb43f240b780fa13ec57686fc812b142c09e407d872a13ec27284b31642121403e87f1016e100c2cb86c517e217c407685bd168e046a03ec07d09f6139425e80e901c203ac12b8769090a0e542cb8115056e17b4089861904e501f6545809509f613942598b2100f9025604a8a8b1041025627d84e509622a2c2f3881e811f24240bf891480ab058c3f8404798aa23da01bcac110c500ce01b8033009224aa01bc0370066244c092854f17c620cc14f8a8b111d00de0198149009224ac5a2888f09761eb2019c0330292100c04a803700aa2d1402380d50bda209406f4047877e10941f8833b094206c417a84b5008e2c7c04b83270976223202acb45012a00dc23684cd0292152c222805500e22af4521845e80ab025401b846d099a111420183bf084a10640478125185a17642d984830b8611ec5d7834b1732138c24d849709f627c4370820b03b60152047c46d099a138c27d8882806f02540478133088a00841bb8037029b120c11441338066100c06a85ed104a2b0c06fc88d151620c206ac0330b6630b4488408f812a05241df842507e20cec04781b1096a12dc2578b1f0572292c59981ec811f0cec1f88445011e13340b084b9073e07b41c7816f067d02560a4803300920efc2128927088a037c06a83f1067602540b08483096212e41cf81ed06ea00da06ac0490806131c1df842501a9037e0a480330092249c2228403098e0efc21280df01ab10640a685ed09ee209414c8915106a049426a898d026603541de414d809216cc616891481bf152c03887ae8067052402483bf089e12142cb81150bda17c4010857f0b6616f46168033029a037c47b8b331229037e06f8b6511cd037e21283f106762ce40d884b5095e2c7c27980df0b620ae45c58373151e1e34327887a829b04542cb85ed0afe12142f885bd006616cc6168021029223d459c89128293053c0a4814d02a618cc46841498292054e5a2887882930524319814f809223520a6c5970bde16bc0a788d50b2e17c42de85f30b26100c5ba8879053e0b1a019c403006614ec21541498806131c0aa814d02a622742428ba117de227c43980090f9e03a40a4889682a70454468414d82aa054c0a641558ea204543a441538806049461685d90b6612142e1889d06ee10a20a7c4c705e6136a0a6c8c9022a22620a4c3ef174e1e6a00bc01d002e09b40074137826e2f82095cb2509d62bb208ac3770a45007e1cf801e812f0074095408f8916250a023c445012d007e00f828a804314dc59980471036008443a88af011e045454588ba811f023c1fc802110ea2dcc45d839d008e206c45e8675174222dc45c889b18e60522047c047103622f404788bb097e036426e85df0b7a045455786e70bf622cc54c874a822b22f425f80471036036426e85d5146e175c2d9802110ea22a45ea83990906121445c88b7088a135444d83f7065e1554176408f808e206c0108a8b10e9011e29b8271008e22ec01088750f32226c14a8b3e804322f4425829f022a023c01088ba811f04545fb808e822b212c40d828d117a1e6444d88b90e96053445b844502ee22bc092854f022a22cc454800b0545023e0b1808e829b22f45b385f302c603443e8408f917a22cc425829f0e96162c2c7808f0a122d5a0a4c39d067210b208ac2a717c5041e07488ec81e72a6c36c4055821a0e0a017c125179a05d458783fd08020b14164829d005d003602a8105001a058c03ecca30f75003608280f3001a2a743fb80e90ee5003600680f300fa036427085d70b1a041428b8149124204543f880e9020d052600680f300fa036428b84e10bae15fc0a4890b10ba053425f825a829b0fe40228b1f07e20cec25a847f07ce2a740fa8123162a1f920a4c0f3153a05242018c9a829303cc54e80d909fe326a082c0f300fa015400688df098a23e428b810511d901f60b18055194e01f408bc87b11f21e34010407d82c6326c385807d01d21d04010829f10ad01560b181170986137c2f08593193e015464d4117822e050e0b18c9a822f03cc00681630a2e045c096c7f1023f0534476411780921c2c46f411580120e0414a88ed123a1a4c4818a7105d631c459081bd097212dc1748404820f1d7c3b48105880613fa079c71502c60d02010c0d901e5004e0108013037d03ee14f804a81e7012c56385e10b262ea2078c3f50195037e11c8418814b0f4420e40a389662cda012c2010049027e0b187d8811f0ffc09284aa8103123c1208a2d0d8101f63e58a3500cf17842c980550f760364033849b147a0a7c3e14067959e1f0a02ac5a50285) (ReplayFast.packedGroup 6 0x3ac05f40f185061dda075c00901b603ac1278295194e2a4c3c38a89035e175c10b857f03ea225442b40eb81d600841fb80f9105a24842358ac70baa28dc5928863104a03c402240f987ee008408380f9155200ea07cc3f7020e12fc010839f01f2040453a41078042036c41b87770986137c54985d70bbe06bc2d985bd164a2e3c485813700760e7c5e882fd15f629d2080c59d106503e654485d507ee052c592804910b903c60a5886281d7036c010846b09fa0a5427880f1035e0fd407540db8012008406d80f90a2e14fc2fc40f98f76130c3fd87f70fe229d41fc840307fe1f9401d83a5163e1f5206dc0090f01018614f80f914fd00ee01d888301b62454030886102020aec48841018eca058c3f680d1122d036e083810101b602a448b876508b22182089c5d50bc228dc2c98ba90945040601d80ed104d036e01d888280c300ec4418107121a1d9448b817510c2036c07488c711fe1bbc473403b80c204043d0803b00061e94080c061121a19541fa88c680c3015c48a89170202041c01d87a3003e0182083c1630fd900ee02b8915104e00ec3d14101809223fa01dc1630fda1d94080846b004200ec07488e68077245c01d853f11fe01244864101852a058c3f6891700c2099c0d780cb07ee2c9447f8049121a13f452040ed820203b443c410182c609c40768741020221fc3e580e910f6224c421878516660854441410181da1d04377887b02c63272076c2710202041c0b180ec820f130c26e85d70afe04043bb85a910d9040626182a10aa2143207fc29f097e03fc0188497094617d42f682470b9211ba07fc569093e15c207cca3d17f6122417340ed8f0a1fec449883710da119c252857d058614142c8857917b1023e047877481a32d9c06885f281d7099c40f40e18fe2154c43140df801a1e6a057c1af015d037606581af0ae61f54560884e81ab06bc1eb40ab978202aa05fc0cb035e1f54549881e81771e0c1998772815f02bc3bf40b783ee241c01bc0b7050d00be01b87f0805b26cc4e0819b005900ae05485e10b26177c2de85d70b1a15cc2a4891711ba00ac3f887cd0f8e1ca401783b080572b0401540b788a20d4a057cac10f1d02a606c84e080ab015428d40a380aa14b2048c0550a5d021602a850281070154042407780aa14a2036c2430085019614d8b5480c724bc3ba891f0a9e21aa030c8e701d21d9202fc4c9170d013609880990136013202ac05500be137c02a84bf0d49017e2eb857f02c62df432040558c621a8405480630c421a5402a867f01d2191414b80a304d5015635080a900c61a5427c862100aa1a34030806500be2bb43418399027e05a4041406381521a4402a868701521a84036806100ca018c33282a30016024433485830b6e0f7a031c6a100da018403180b70b7216dc2c285f1165a02ec057840717c62fdc5c1807681771a84151865a816f01840328b0b07be02dc0058680816f1a8427c84f105460fcc33b40af80161972054c05500c2019405786210c2a2c6c2dc8585015102be03680550d420184032805f015e1a343388b1102ea151c09f8a81072e0e641ed867f0d060fe42da40af82c6018403280af1622151c5408b1b00aa1a1a057c05500da018403286370cd62c6c2dc858516f6196202ac0550c422ccc02a867f01d2058c322405580da19bc030806300aa1864588854715722cb432f40558d4201b402a860d0cda13e41f68c250c6e03a4599866680ab197c34e8055015e185c0748b3311d902be0308063165a16142f98b670d3211143508b81015e184c263814d051d02be0308063165a16142f983d10d4203a433c8b33069e2fdc326405580c2018c59685850be62d9c34c869d0d42015427c83ed1702309431f84c7051e0f7431c40a980da0184031860b165a1832048c6a100da1964332866d16f602a431b408387e6309c2c48a690b42107421b812f043101de324829f0c8d01b602b86a080d701ac0368091012631a201ec6cb004100ee01a816302fa116c3ea403596520e74647817d003e0bbc057803b164a0fcc1f78035007a0f1c308838514b500f607c82b3004500d6226803480772c9401e80af02fa007c2758b4102b200ec0fd82bc807b2c942758b12806b07f401e401f803e1bbc469401f803e06e401a403d88f604ec23f4035803e0e7463980cb02562352013c035017e017200fc027096e317401382630106009c1318265004617ec25b801f007a135c1ce83d508f20f2c0808aba807b0e743254027807a009c2fd86570896113409484d700160e7459485e7164a13ac37980ff00ee1444065802305ee064c1c48b4b016e2e4423480d480ef0b9434d860903c6282201ec4430cad009e26b839d1896195c225800b004e0ea401e40278752009a01ec24f0c1202ea013c4d700160e7428882dd049e2e3c03b803d004e0eea06ac321135d02de0b882e281570bfc01e821e802f005c61f40958b9a008202bc05709f613942598b210c661fd404a80ab00ae18cc46080e9012a015c3198750812b02dc055805709f613a427284b10c662bb4545809501aa0fd40c586291292173c2078b4d03ce142c0b38c61067604f43bc40958c66015c05580dd084a025206ec77b01d223ea06ac1070ed5025604a805709f6139425784b10c662bb420180d501d21de425687e881ab18cc02b80ab11e5))) (q (q (ReplayFast.packedGroup 6 0x2974006826d12b60724578820d0d0a179a001c00916ca013400c8003064a168426c895b005a074409c4019801201345b280030b420bac1ba80a90bba168c06c8021021a1024191400d8012013400681d1003e006405385e680330064004804d001a074410e800305f20bc41e78b6507ee04341368017046e2eec0f48337026a02e403f40198012013400681d109aa113c10e800305f20bc41e784ed00362d941fb805d04fe005c11b847d1776270419b8bb5026a2be408c81e713160d5c4d089b300aa279a006c00916ca136409c40038ade0022000c00100762ccc00440018002000c00680a90bae15cc004801916ca00843d38aa90f6100660b180af0195000e000800d00061eb2006c0010012002e026879a80030024000804d02c602fa000c295049e058c05485d70afe000428b800d035e00640128217088e07d40d3841b0532154c00580e0804b035c00c800d035e000428b80a90bae15fc00480cb16ca010401a800b10c5006600085170012007c0b187e5003201243f8400d8002145c05485d70ae6002400f8163005e002c56087e500920062005c009003e2174024886c8003002400f80d902c6002c0d780010cc2190c5fd86a68003002400f81630001002e1278163024e0002004c0450c0a009402f804500960184005800907ae06bc0068a930e59003602380248017011407480a90bae058c02f85171936093c3b480dd001a00ac0058b1c80c3050c076804500c2204c03180ff1005018e56387850225018601280d902860114074874100c21ce2006c047001a1d3a023c0e9008900960128009022e009400488f900be093c28b88ed020a002c169829911ea00ac45f4025808e0094082404780c6017c12780451042011c63a81af1525018e08b80ed1041017e3ce804501d21c52022c04502c61e02022c1630e46027c321801900ce06cc0dc85d100c6093c14a806f0fe2011402f803b03421f5400683a90a4d01be0b1853901ca1b12022c1630f76002432187f100be00ec02280710fa9019e0b1809f00321fdc065816300c6093c14a8b8f0b9e085c03c807b0fe207f40fd805f009200ec3f2833b07e2098463c8415012e102a031c16301da1f2c3dd80670151017e25f8a890baa28dc24385d70b6616345548945036a0ec2028cacf093603ea026cb650011012e3b988f501d21742022c7f519261f0a01ac03518ba169c25a8044806b0e8401183cf06c603dc0378045085a048c01a8cb3185501161d083f718e629a4317842d004603dc037812302622c540af81f516a2013201ac4af036100ae05485d5146e03640258a9512ca120c02f402987c600ea012cbf900170094005818b030603f4014400b804a03f426b8a3f0015006e03c80ca8017006c0128163006a02a42ef85bd0bae15cc0b480510076002c0d7802f166a00aa005c01b004a12645fe80fd177e011400580cb00f206540ad83c880a3006c24c805117fa0114005802500c6032c03c83f1082d018e26b80fd0502075c13c4051803612645fe87ff0049006e01284a7008a006c0dc824f019601ec111401b804a0ea4012801b00460e9c626401b808a002c012803509b2006c0498be7049e307c23a8b9b015607cc010404582c600d41a08714806b25f4012c009004a060c0c4818b09ea03b43298169106e115440983550f0a043a012c025001200d45b2879a804b00241888169021a058c09680250f761fec26184df178e177c1fc83ff0b7a00ec21783a517461fd402d8937015a01445ce85150552028a012cca5004a186c074867c804b002402d804501221e1c0c3818102c604b418883bf021a018c0238bc308e210fc21080b50a260d0c4ae8a01004a24ea023c4d90012011c13380d50f39018e04884bf0302061c0048169178e03a403183f907fe1dc401d83a5090a1d3c5058b1f091d018e5e1847106ea10842178513170a1712022c2bf0089017e13a803a806700cc047889101be038c28b87ae8067037c071805f1212247c435892f00661dd202fc05f01be1dd44be80ea80bf20d4031803b074a03c4493886b125e2354242892b08ba017a078c86b125e20d415380df04b20e945d183490bfd03be54280ee81d703a447b408f811e037a073c1250075023e15f877501d223dc073891f0bf62ccc04740e78eea039c0748b3311ed039e3ba8175007621ac0928c2f125d038e38880e30ee9037e0b187f881b71e5c1948020807f0bec01f800f067901560a0805481770ad405b823304de13041fd868881070c7401040098012020c048c0ed1025020e004816301da1cb43dd883710061164544404582c603b4653400981b603ac00480450d72039c3ce40458012036c0788045166600ec00480eb01b62a242ea85ab0b0217ec3cf8559080e03ca022c0eb0f1200840758b33007601142ef85bd0baa28dc2eb85b30f4e1ec41ff8a9b07fe307435481cb166a0aac154836706f20244041855f0a862bac58d83d907360cc2022ca89108100260228b330012036c08080bb19362a6c42b40bb81f2011400480eb07f202ec63c80de8203002465340458042036c02281010f0e12fc08f821100750406022800901d603e41fa844907f2326c6538a9b0f21011602284fd0316309c33d8101154e19ec0b2862882031bbc07c404581f20fdc59280eb004201141048a750f4d03e63cd80eb8012) (ReplayFast.packedGroup 6 0x1c048804d0017015c031800980de11841fc83ff00160f12003c001008e0134000807d00d1000603380051406000c003802f00de02440b78001001e0024081800d078a292c0608120801b00bc00183a708ae0482000c0070002000c055801f03ce0b02004c06f019a292c1e3400780060b040028a03008e031c003838904a2311c03c8043088201642578c58800f001450180c7048a011c00381e703b601ec02f808d013213ac258816f114a024c04e801d015600dc019802c800f00240018005140605bc5c98501000d0026001807907ea10dc1968109000f1a2c0044005800e00140488011001a24844008062801b0014069800c802327cc0038066800b0014022801100c6001c002804106ea01240098163008a00443838a090fe220b44818257095203ba008c00706ea004c008800300ce109a008c007000a011c022801100ca004c02080d88027001c0554011806a0c0a002c003008e00444d080b1000e0dd40128359002628240f3803903ca077c4f389b3000a27040cd808b00ba043400b80150bb632044f982c113aa051461e401581360dcc2f4810b140e27cc4b783c101e9001e003804b002300ac4fe40078146011c025801303be270403880070aea014c0f281e704e20dd400189a101620d644f389b3000a0894067848f0ab601d403582a500ee256c0a382fd0386281a003c007012e012c0b1804f010e004a003c04b06ea028c04784eb0752000c20f8007005e004417d80130072027c1a840078006107c025808f09da028c1ba801903ce079404f8c6f0141000e0018015000d00664fe8019126d001e00180b90122000c2f480070082011c01d89f2802b025c05c40038006001c02080151736060c048800700822934503801b00fe02bc00b809480370104023896f02a20f04483802112de043408e81e503be032460589b3138214cc0cd803101090056001810d000e010450180130232079c0f281df13ce02cc4b78a03008e00142ed8c8106b227cc13b821313a9000e001809100a1004e00d8936800701440098003000e010404b801500f205640ce83f505f602a200ac047000e01040098003012e02dc05681d300c20ebc06180bd03d200fc06d40138006009c0288079016a06744ab4003800e01045cd809700ce031449f80790212293402380ad092a004c0ef81e50005004e0888009814e27ca001c041068a02ac0fb8002800f0234028805f096201ec2758001011a004c0118049018a0024003801506f62ffc0148347065500561f4808916d21104014400996ca02e41c6400780020234051801300460cac003830107a5001e04680090026008c024832b014a03141bd834d000e055c08e4007808e01ec02f84af1906123c2768015000e07540e040078002023400380a3008e07c405d82b30495008e06b8082802702340518067000202f402d80130046001c03980ab1431008e02f84b100f613ac0518001011a007450180ab01b900760b78c11071e0da401440138002028c05f808d00ce037406b8a028013002406f805f095e12c403d84eb01460234023816301aa0204045848f03d607c4312801302e6016c0298023034a0edc05b8371071d00260518001011a011c07080cb00aa030c0688ad717fe00240b18197003a042a070c0a30002058c07081730786058c06f805f096201ec27580a3000202340238c6d037e068c0f8805b017a0edc0048a4b016d038602f84af18c607aa06fc08d00a103760128a1a81b327dc24e89f88013019c00440b78022019c054c0ab142e00ac5094009816e02a405f80090d1101ce1fd8407124100ee01d8072817700ec05d40658076019206bc03b0629000661c800081ab00ec26940d38d1e0002068c03b18c9032e01d8254817f00ec11940b980760e1205acc97000102be6458000815b00ec2c340ab80761e12054c03b0981029e01d86cc8147319c000409f82ba000204cc30b0001025e5fb800081232e04000408f96960002046ca67000101fe01d8a5680f713a4000407989f20002038c4d1000101be267800080d300ec43f406780760ad2031c03b110d018601d818e80bf139c000405989ca000202bc03b1125015601d829280a300ec0c9404980920002026c03b1119012e0d68000809311cc5414047949e0002022cc8d000101062398000803b00740b981ba807b00ec44380d110c500ee02b8000803f284c00f893c804f000427584e9000211cc013800100b213ac27284b100822d2c1fb802f09de30fc1e9843b0119009e02c8027000213ac3118040804f0fcc1fb802703ca00f2013c3f7076600ec1f984ef004e00f61c4803c80832cf41dd83b50082000427584e901b610ec0f281e707c9010600084eb09d211cc1c4403b991e0ee41db83f30bce0e2401c803c806b02645464033920e101c1c3402f82560002016c9eb07222862010c305004100ae1898020804b0c64010401f862e008200dc31b0041006618f8020801b0ddc010400b874a00ea004c23f08a2034a001ca1d142626dc18789c2800300cc00180090016000405485e10b26000c3d8879500a21e42001c1630006003405480dd0bad0036000800301da207a001c009000606cc13680690b4e186c33080e71315000e00483f70006297402680d9001a00641368a09136606640f38392803300245b2803c801b002402683f70006)) (q (ReplayFast.packedGroup 2 0x1f44854003801200145018001012e011c0018485141601b445282c08013001c034804700fa0132003c047000e01340038001012e011c48d8007008e000c4d081750ee1001e0008097001224840038003134205d43bb4009800a000404b816300121fc401e8768800f000404b80050015000600280470002) (ReplayFast.packedGroup 1 0x2012c0338001009602ac4f94001800a280c000809702de001c60880470006241c50389290806246a001c0070006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16346 : (runProg 6 (evenMask 217) (s16346,get4 s16346 0) p16346).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h56 h64 h74 h78 h84 h92 h93 h99 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u122 := (R (R (R (R Z6554 u28 28) u44 44) u92 92) u108 108)
  have u125 := (R (R (R (R Z6556 u28 28) u44 44) u92 92) u108 108)
  have u10 := (R (R (R (R (R Z7133 u28 28) u44 44) u74 74) u92 92) u108 108)
  have u35 := (R (R (R (R (R Z7750 u28 28) u44 44) u92 92) u99 99) u108 108)
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s16346 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5424 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1073 u93 93),(R (R Z7757 u28 28) u92 92),(R Z1073 u93 93),(R Z1073 u93 93)⟩,Z2405,(R (R Z4026 u50 50) u114 114)⟩,⟨⟨(R Z297 u78 78),(R Z5624 u127 127),(R Z297 u78 78),(R Z297 u78 78)⟩,(R Z1390 u92 92),(R Z2771 u125 125),(R (R Z4599 u50 50) u114 114)⟩,⟨⟨Z538,Z5794,Z538,Z538⟩,(R Z1763 u114 114),Z3318,(R (R Z4877 u50 50) u114 114)⟩,⟨⟨Z790,(R (R Z7316 u44 44) u108 108),Z790,Z790⟩,Z2067,Z3593,(R (R (R Z5202 u22 22) u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5467 u50 50) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1129,(R (R Z7808 u44 44) u108 108),Z1129,Z1129⟩,(R Z2452 u127 127),(R (R Z4119 u78 78) u127 127)⟩,⟨⟨(R u7 Z335 7),(R (R Z5666 u50 50) u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1560,(R u56 Z2888 56),(R (R Z4687 u50 50) u114 114)⟩,⟨⟨(R (R (R Z598 u74 74) u92 92) u108 108),(R (R (R Z5842 u50 50) u114 114) u127 127),(R (R (R Z598 u74 74) u92 92) u108 108),(R (R (R Z598 u74 74) u92 92) u108 108)⟩,Z1834,Z3375,(R Z4945 u78 78)⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z7449 u28 28) u44 44) u92 92) u108 108),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u121 Z2117 121),Z3651,(R Z5285 u22 22)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z5514 u93 93),(R Z87 u74 74),(R Z87 u74 74)⟩,(R u71 Z1174 71),(R u57 Z2521 57),(R (R Z4291 u50 50) u114 114)⟩,⟨⟨(R u71 Z367 71),(R Z5712 u38 38),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1614,(R u57 Z3021 57),Z4789⟩,⟨⟨(R u7 Z707 7),Z6861,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1919,Z3445,(R (R (R Z4985 u50 50) u78 78) u114 114)⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R (R (R (R Z7593 u28 28) u44 44) u92 92) u108 108),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,(R u35 Z2207 35),Z3757,(R Z5330 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5560 u50 50) u93 93) u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u121 Z1271 121),(R Z2664 u99 99),(R (R (R Z4400 u50 50) u93 93) u114 114)⟩,⟨⟨(R u10 Z450 10),Z5756,(R u10 Z450 10),(R u10 Z450 10)⟩,(R u35 (R u1 Z1672 1) 35),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z4832 u50 50) u114 114)⟩,⟨⟨(R u71 Z746 71),(R (R Z7033 u44 44) u108 108),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u7 Z1992 7),Z3506,(R Z5024 u78 78)⟩,⟨⟨(R u84 Z1008 84),(R (R Z7683 u44 44) u108 108),(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z2334,Z3864,Z5382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5430 u93 93) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1104,(R (R (R (R Z7764 u28 28) u44 44) u92 92) u108 108),Z1104,Z1104⟩,Z2415,(R Z4064 u78 78)⟩,⟨⟨(R u71 Z320 71),Z5636,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1461,(R u56 Z2834 56),(R Z4636 u53 53)⟩,⟨⟨Z544,(R (R Z5805 u50 50) u114 114),Z544,Z544⟩,(R u35 Z1779 35),Z3325,Z4887⟩,⟨⟨Z802,(R (R Z7353 u28 28) u92 92),Z802,Z802⟩,(R Z2077 u120 120),Z3611,(R (R (R Z5216 u22 22) u50 50) u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5486,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1141 7),Z7852,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z4212 u22 22) u38 38)⟩,⟨⟨(R u7 Z339 7),(R (R Z5674 u50 50) u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1571,(R u56 Z2897 56),(R Z4732 u127 127)⟩,⟨⟨Z621,(R (R (R Z5856 u50 50) u114 114) u127 127),Z621,Z621⟩,(R (R Z1866 u99 99) u108 108),Z3385,(R (R Z4951 u78 78) u127 127)⟩,⟨⟨(R u65 Z854 65),Z7460,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u121 Z2125 121),Z3708,(R Z5296 u22 22)⟩⟩,⟨⟨⟨Z141,(R (R Z5520 u93 93) u127 127),Z141,Z141⟩,(R (R Z1203 u20 20) u22 22),(R u121 Z2548 121),Z4319⟩,⟨⟨(R u10 (R u1 Z389 1) 10),(R Z5727 u38 38),(R u10 (R u1 Z389 1) 10),(R u10 (R u1 Z389 1) 10)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z3031 57),Z4797⟩,⟨⟨(R u7 Z716 7),Z6920,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1954,Z3452,(R (R Z4991 u38 38) u78 78)⟩,⟨⟨(R u84 Z945 84),(R (R Z7623 u44 44) u108 108),(R u84 Z945 84),(R u84 Z945 84)⟩,(R Z2238 u108 108),Z3763,Z5342⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R (R Z5573 u50 50) u53 53) u93 93) u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R (R Z1336 u92 92) u122 122),(R u56 Z2672 56),Z4435⟩,⟨⟨(R u10 Z459 10),Z5766,(R u10 Z459 10),(R u10 Z459 10)⟩,(R Z1706 u99 99),(R (R (R Z3123 u92 92) u108 108) u122 122),Z4847⟩,⟨⟨Z758,(R (R Z7211 u44 44) u108 108),Z758,Z758⟩,(R u71 Z2007 71),Z3545,(R (R (R Z5036 u50 50) u78 78) u114 114)⟩,⟨⟨(R (R u84 Z1017 84) u92 92),(R (R Z7695 u28 28) u92 92),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,(R Z2346 u125 125),Z3880,(R Z5389 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5436,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1114,(R (R Z7768 u28 28) u92 92),Z1114,Z1114⟩,Z2432,(R Z4084 u78 78)⟩,⟨⟨(R u71 Z325 71),(R (R Z5641 u50 50) u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,(R (R Z1472 u30 30) u61 61),(R (R Z2873 u120 120) u127 127),(R (R Z4651 u50 50) u114 114)⟩,⟨⟨(R u10 Z548 10),(R (R Z5823 u50 50) u114 114),(R u10 Z548 10),(R u10 Z548 10)⟩,Z1818,Z3339,(R (R Z4892 u50 50) u114 114)⟩,⟨⟨(R Z806 u78 78),(R (R Z7366 u44 44) u108 108),(R Z806 u78 78),(R Z806 u78 78)⟩,(R Z2082 u120 120),Z3616,(R (R (R (R Z5229 u22 22) u50 50) u93 93) u114 114)⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R (R Z5494 u50 50) u114 114),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u71 Z1158 71),Z2489,(R (R (R Z4231 u22 22) u50 50) u114 114)⟩,⟨⟨(R u7 Z343 7),(R Z5686 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1585,(R u121 Z2956 121),(R (R (R Z4745 u50 50) u78 78) u114 114)⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z5864 u53 53),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,(R (R Z1894 u38 38) u53 53),Z3422,(R (R Z4965 u78 78) u127 127)⟩,⟨⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R (R Z7518 u44 44) u108 108),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3733,(R (R (R (R Z5302 u22 22) u50 50) u114 114) u127 127)⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),(R (R Z5537 u38 38) u93 93),(R (R Z166 u3 3) u20 20),(R (R Z166 u3 3) u20 20)⟩,(R u84 Z1220 84),(R u35 Z2619 35),Z4344⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5738 u38 38) u50 50) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1652,(R u121 Z3048 121),(R (R Z4807 u50 50) u114 114)⟩,⟨⟨(R u7 Z723 7),(R (R Z6955 u44 44) u108 108),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1974 u118 118),Z3489,(R (R Z5007 u38 38) u78 78)⟩,⟨⟨(R u84 Z952 84),Z7631,(R u84 Z952 84),(R u84 Z952 84)⟩,Z2295,Z3835,(R (R Z5357 u50 50) u114 114)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R (R Z5586 u93 93) u127 127),(R Z268 u22 22),(R Z268 u22 22)⟩,Z1341,(R u84 Z2702 84),(R Z4467 u127 127)⟩,⟨⟨(R Z514 u3 3),(R Z5773 u127 127),(R Z514 u3 3),(R Z514 u3 3)⟩,Z1743,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z4863⟩,⟨⟨Z770,(R (R Z7255 u28 28) u92 92),Z770,Z770⟩,(R u71 Z2019 71),Z3563,(R (R (R Z5042 u50 50) u78 78) u114 114)⟩,⟨⟨(R (R u84 Z1021 84) u92 92),Z7730,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,(R u126 Z2382 126),Z3885,(R (R Z5397 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5442 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1125 u118 118),(R (R Z7791 u44 44) u108 108),(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R Z2448 u127 127),(R (R (R Z4099 u50 50) u78 78) u114 114)⟩,⟨⟨(R u71 Z330 71),(R Z5655 u38 38),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1553,(R u56 (R u54 Z2881 54) 56),(R (R Z4675 u50 50) u114 114)⟩,⟨⟨Z577,(R Z5837 u127 127),Z577,Z577⟩,(R u35 Z1824 35),Z3353,(R Z4937 u78 78)⟩,⟨⟨Z811,(R (R Z7394 u44 44) u108 108),Z811,Z811⟩,(R u57 Z2095 57),Z3633,(R (R (R Z5252 u22 22) u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5502 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1167 71),Z2504,(R Z4271 u38 38)⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5694 u50 50) u53 53) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1603 u93 93) u127 127),(R u121 Z2963 121),(R (R (R Z4778 u22 22) u50 50) u114 114)⟩,⟨⟨Z654,(R (R Z6845 u28 28) u92 92),Z654,Z654⟩,Z1903,Z3428,(R (R (R (R Z4973 u50 50) u78 78) u93 93) u114 114)⟩,⟨⟨(R u84 Z902 84),(R (R Z7553 u44 44) u108 108),(R u84 Z902 84),(R u84 Z902 84)⟩,(R (R (R Z2186 u74 74) u108 108) u122 122),Z3741,Z5320⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z5549 u93 93),(R u84 Z186 84),(R u84 Z186 84)⟩,(R u57 Z1242 57),(R Z2660 u99 99),(R Z4371 u93 93)⟩,⟨⟨(R Z436 u74 74),(R (R Z5746 u38 38) u127 127),(R Z436 u74 74),(R Z436 u74 74)⟩,(R Z1657 u92 92),Z3071,(R (R (R Z4820 u50 50) u93 93) u114 114)⟩,⟨⟨(R u71 Z739 71),(R (R Z6996 u28 28) u92 92),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u35 (R u7 Z1984 7) 35),Z3500,(R Z5016 u78 78)⟩,⟨⟨(R u84 Z1000 84),(R (R Z7656 u44 44) u108 108),(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R (R Z2318 u46 46) u61 61),Z3860,(R (R Z5376 u50 50) u114 114)⟩⟩,⟨⟨⟨Z289,(R (R (R Z5602 u38 38) u50 50) u114 114),Z289,Z289⟩,Z1381,(R (R Z2766 u118 118) u125 125),(R Z4523 u38 38)⟩,⟨⟨Z523,(R (R (R Z5778 u50 50) u114 114) u127 127),Z523,Z523⟩,Z1756,(R u126 Z3302 126),Z4869⟩,⟨⟨Z778,(R (R Z7288 u44 44) u108 108),Z778,Z778⟩,Z2048,Z3575,(R (R Z5047 u53 53) u78 78)⟩,⟨⟨(R (R Z1046 u22 22) u53 53),(R (R Z7740 u28 28) u92 92),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,Z2401,Z3986,(R (R Z5406 u50 50) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5425 u50 50) u93 93) u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1074 u93 93),(R (R (R (R Z7759 u28 28) u44 44) u92 92) u108 108),(R Z1074 u93 93),(R Z1074 u93 93)⟩,Z2407,(R (R Z4056 u22 22) u78 78)⟩,⟨⟨(R Z298 u78 78),(R (R Z5626 u50 50) u114 114),(R Z298 u78 78),(R Z298 u78 78)⟩,(R Z1391 u92 92),Z2825,(R Z4619 u127 127)⟩,⟨⟨Z540,(R (R Z5796 u50 50) u114 114),Z540,Z540⟩,(R Z1764 u114 114),Z3319,(R Z4879 u53 53)⟩,⟨⟨Z791,(R (R Z7328 u44 44) u108 108),Z791,Z791⟩,Z2069,Z3595,(R (R Z5204 u22 22) u53 53)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5472 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1132 7),(R (R Z7813 u44 44) u108 108),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2453 u127 127),(R (R Z4120 u78 78) u127 127)⟩,⟨⟨(R u7 Z336 7),(R Z5671 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1562,(R u56 (R u54 Z2890 54) 56),(R (R Z4688 u50 50) u114 114)⟩,⟨⟨Z599,(R Z5846 u127 127),Z599,Z599⟩,(R Z1844 u44 44),Z3378,(R (R (R Z4946 u50 50) u78 78) u114 114)⟩,⟨⟨(R u65 Z840 65),(R (R Z7450 u28 28) u92 92),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u121 Z2119 121),Z3656,(R (R (R Z5286 u22 22) u50 50) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5515 u50 50) u93 93) u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1175 71),(R u57 Z2522 57),(R (R Z4292 u50 50) u114 114)⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5719 u38 38) u50 50) u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u57 Z3022 57),Z4791⟩,⟨⟨(R u7 Z710 7),(R (R Z6874 u44 44) u108 108),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1920,Z3446,(R (R Z4987 u53 53) u78 78)⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R (R Z7601 u44 44) u108 108),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R Z2212 u44 44),Z3759,(R (R (R Z5334 u50 50) u93 93) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5566 u50 50) u93 93) u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u121 Z1276 121),(R Z2665 u99 99),(R (R Z4408 u53 53) u93 93)⟩,⟨⟨(R u10 Z452 10),(R Z5760 u127 127),(R u10 Z452 10),(R u10 Z452 10)⟩,(R u65 Z1692 65),(R (R Z3119 u92 92) u122 122),Z4836⟩,⟨⟨(R u71 Z748 71),(R (R Z7184 u44 44) u108 108),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u7 Z1993 7),Z3517,(R Z5029 u78 78)⟩,⟨⟨(R u84 Z1009 84),(R (R Z7684 u44 44) u108 108),(R u84 Z1009 84),(R u84 Z1009 84)⟩,(R Z2342 u125 125),Z3866,Z5383⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z5431,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z1105,(R (R (R (R Z7765 u28 28) u44 44) u92 92) u108 108),Z1105,Z1105⟩,Z2423,(R (R Z4067 u78 78) u93 93)⟩,⟨⟨(R u71 Z321 71),(R Z5637 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1469 u30 30) u61 61),Z2863,Z4644⟩,⟨⟨Z545,(R (R (R Z5806 u50 50) u114 114) u127 127),Z545,Z545⟩,(R u35 (R Z1787 u3 3) 35),Z3326,(R Z4888 u127 127)⟩,⟨⟨Z803,(R (R (R (R Z7358 u28 28) u44 44) u92 92) u108 108),Z803,Z803⟩,(R Z2079 u120 120),Z3613,(R (R Z5221 u22 22) u127 127)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R Z5487 u127 127),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,(R u7 Z1143 7),(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z4216 u22 22)⟩,⟨⟨(R u7 Z340 7),(R Z5679 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1572,(R u57 Z2947 57),(R Z4735 u78 78)⟩,⟨⟨Z638,(R (R (R Z5858 u50 50) u53 53) u114 114),Z638,Z638⟩,(R (R Z1868 u99 99) u108 108),Z3386,(R Z4953 u78 78)⟩,⟨⟨(R u65 Z856 65),(R (R Z7464 u44 44) u108 108),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u121 Z2126 121),Z3716,(R (R (R Z5298 u22 22) u50 50) u114 114)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R (R (R Z5526 u50 50) u93 93) u114 114),(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u84 Z1209 84),(R u121 Z2550 121),Z4320⟩,⟨⟨(R u10 (R u1 Z392 1) 10),(R (R (R Z5732 u38 38) u50 50) u114 114),(R u10 (R u1 Z392 1) 10),(R u10 (R u1 Z392 1) 10)⟩,Z1634,(R u57 Z3034 57),(R Z4798 u127 127)⟩,⟨⟨(R u7 Z719 7),Z6926,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1957,Z3470,(R (R (R Z4996 u50 50) u78 78) u114 114)⟩,⟨⟨(R u84 Z947 84),(R (R Z7628 u44 44) u108 108),(R u84 Z947 84),(R u84 Z947 84)⟩,(R (R Z2239 u99 99) u108 108),Z3764,(R (R Z5346 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5575 u50 50) u93 93) u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R (R (R Z1337 u74 74) u92 92) u122 122),(R u56 Z2683 56),Z4439⟩,⟨⟨(R u10 Z460 10),(R Z5767 u127 127),(R u10 Z460 10),(R u10 Z460 10)⟩,Z1712,(R u126 Z3202 126),(R (R (R Z4853 u38 38) u50 50) u114 114)⟩,⟨⟨Z759,(R (R Z7234 u44 44) u108 108),Z759,Z759⟩,(R u71 Z2012 71),Z3546,(R Z5037 u78 78)⟩,⟨⟨(R (R u84 Z1018 84) u92 92),(R (R Z7701 u44 44) u108 108),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,(R Z2347 u125 125),Z3881,Z5390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5437 u50 50) u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1116,(R (R Z7772 u44 44) u108 108),Z1116,Z1116⟩,Z2434,(R Z4087 u78 78)⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5642 u50 50) u114 114) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,(R u126 Z1539 126),(R (R Z2875 u120 120) u127 127),(R (R Z4652 u50 50) u114 114)⟩,⟨⟨Z551,(R (R (R Z5824 u50 50) u53 53) u114 114),Z551,Z551⟩,(R u35 Z1819 35),Z3341,(R (R (R Z4893 u50 50) u114 114) u127 127)⟩,⟨⟨(R Z807 u78 78),(R (R Z7384 u44 44) u108 108),(R Z807 u78 78),(R Z807 u78 78)⟩,Z2083,Z3619,(R (R (R Z5234 u22 22) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R (R (R Z5495 u50 50) u53 53) u114 114),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u71 Z1161 71),(R Z2501 u108 108),(R (R Z4240 u22 22) u53 53)⟩,⟨⟨(R u7 Z344 7),(R (R Z5687 u50 50) u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1600 u93 93),(R u121 Z2957 121),(R Z4746 u78 78)⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z5871 u53 53) u127 127),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,Z1899,Z3424,(R (R Z4966 u78 78) u93 93)⟩,⟨⟨(R u84 Z891 84),(R (R (R (R Z7527 u28 28) u44 44) u92 92) u108 108),(R u84 Z891 84),(R u84 Z891 84)⟩,Z2167,Z3735,Z5314⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5543 u93 93),(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z1225 84),(R u35 Z2623 35),(R (R Z4348 u50 50) u114 114)⟩,⟨⟨(R u65 Z428 65),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1653 u92 92),(R u121 Z3058 121),(R Z4812 u127 127)⟩,⟨⟨(R u7 Z725 7),(R (R Z6978 u44 44) u108 108),(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1975 u118 118),Z3491,(R Z5013 u78 78)⟩,⟨⟨Z969,(R (R Z7639 u44 44) u108 108),Z969,Z969⟩,Z2308,Z3854,(R Z5362 u127 127)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z5587 u38 38),(R Z269 u38 38),(R Z269 u38 38)⟩,Z1358,(R u84 Z2712 84),(R Z4468 u127 127)⟩,⟨⟨(R Z515 u3 3),(R (R Z5774 u50 50) u114 114),(R Z515 u3 3),(R Z515 u3 3)⟩,Z1749,(R (R Z3232 u61 61) u64 64),Z4866⟩,⟨⟨Z771,(R (R Z7261 u44 44) u108 108),Z771,Z771⟩,(R u71 Z2023 71),Z3564,(R (R (R (R Z5043 u50 50) u53 53) u78 78) u114 114)⟩,⟨⟨(R (R u84 Z1022 84) u92 92),(R (R (R (R Z7737 u28 28) u44 44) u92 92) u108 108),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,(R u126 Z2386 126),Z3886,(R Z5402 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5448 u50 50) u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1126 u118 118),(R (R Z7792 u44 44) u108 108),(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z2449,(R (R (R Z4100 u50 50) u78 78) u114 114)⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5657 u38 38) u50 50) u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1554,(R u56 (R u54 Z2882 54) 56),(R (R Z4676 u50 50) u114 114)⟩,⟨⟨(R (R (R Z595 u74 74) u92 92) u108 108),(R (R Z5838 u50 50) u114 114),(R (R (R Z595 u74 74) u92 92) u108 108),(R (R (R Z595 u74 74) u92 92) u108 108)⟩,(R u35 Z1825 35),Z3357,(R (R Z4938 u78 78) u93 93)⟩,⟨⟨(R u1 Z814 1),(R (R Z7407 u44 44) u108 108),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u57 Z2100 57),Z3635,(R (R (R (R Z5262 u22 22) u38 38) u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5509 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1169 71),(R Z2505 u108 108),Z4274⟩,⟨⟨(R u71 Z364 71),(R (R Z5696 u50 50) u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1604 u127 127),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4782 u22 22)⟩,⟨⟨(R u10 Z657 10),(R (R Z6846 u28 28) u92 92),(R u10 Z657 10),(R u10 Z657 10)⟩,Z1905,Z3430,(R (R Z4977 u78 78) u93 93)⟩,⟨⟨(R u84 Z904 84),(R (R Z7557 u44 44) u108 108),(R u84 Z904 84),(R u84 Z904 84)⟩,(R (R Z2187 u74 74) u122 122),Z3753,(R (R Z5321 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z5550 u93 93) u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,(R u57 Z1248 57),Z2661,(R (R Z4379 u38 38) u93 93)⟩,⟨⟨(R u10 Z441 10),Z5753,(R u10 Z441 10),(R u10 Z441 10)⟩,(R Z1658 u92 92),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z4822 u53 53) u93 93)⟩,⟨⟨(R u71 Z740 71),(R (R (R (R Z6997 u28 28) u44 44) u92 92) u108 108),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u7 Z1986 7),Z3501,(R Z5019 u78 78)⟩,⟨⟨(R u84 Z1002 84),(R (R Z7674 u44 44) u108 108),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R (R Z2319 u46 46) u61 61),Z3861,Z5377⟩⟩,⟨⟨⟨Z292,(R (R Z5611 u50 50) u114 114),Z292,Z292⟩,Z1384,(R (R Z2767 u118 118) u125 125),(R Z4548 u38 38)⟩,⟨⟨Z525,(R Z5782 u127 127),Z525,Z525⟩,(R Z1759 u114 114),(R u126 Z3303 126),(R (R Z4870 u50 50) u114 114)⟩,⟨⟨Z779,(R (R Z7289 u44 44) u108 108),Z779,Z779⟩,Z2057,Z3579,(R (R Z5050 u78 78) u127 127)⟩,⟨⟨Z1053,(R (R Z7743 u28 28) u92 92),Z1053,Z1053⟩,Z2402,Z3988,(R (R (R Z5407 u50 50) u114 114) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5426 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1075 u93 93),(R (R Z7761 u28 28) u92 92),(R Z1075 u93 93),(R Z1075 u93 93)⟩,Z2409,(R Z4058 u78 78)⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z5631 u127 127),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,(R Z1392 u92 92),(R u56 Z2830 56),Z4624⟩,⟨⟨Z541,Z5800,Z541,Z541⟩,(R u35 Z1768 35),Z3320,(R Z4882 u127 127)⟩,⟨⟨Z794,(R (R Z7339 u44 44) u108 108),Z794,Z794⟩,Z2071,Z3596,(R (R Z5208 u22 22) u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5480 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1135 7),(R (R Z7844 u44 44) u108 108),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2454,(R Z4196 u22 22)⟩,⟨⟨(R u7 Z337 7),Z5672,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1563,(R u56 (R u54 Z2891 54) 56),(R (R (R Z4691 u50 50) u114 114) u127 127)⟩,⟨⟨Z609,(R (R (R Z5853 u50 50) u53 53) u114 114),Z609,Z609⟩,Z1857,Z3382,(R Z4947 u78 78)⟩,⟨⟨(R u65 Z843 65),(R (R Z7451 u28 28) u92 92),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u121 Z2121 121),Z3665,(R (R Z5288 u22 22) u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5516 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1182,(R u121 Z2544 121),(R Z4311 u127 127)⟩,⟨⟨(R u71 Z369 71),(R Z5720 u38 38),(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u57 Z3029 57),(R (R Z4793 u50 50) u114 114)⟩,⟨⟨(R u7 Z713 7),(R (R Z6879 u44 44) u108 108),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1921,Z3447,(R Z4989 u78 78)⟩,⟨⟨(R (R Z942 u3 3) u20 20),Z7603,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,(R (R Z2236 u99 99) u108 108),Z3760,(R Z5338 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5571 u93 93) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u121 Z1277 121),Z2666,(R Z4427 u38 38)⟩,⟨⟨(R u10 Z453 10),Z5761,(R u10 Z453 10),(R u10 Z453 10)⟩,(R u65 Z1694 65),(R (R (R Z3120 u92 92) u108 108) u122 122),(R Z4837 u127 127)⟩,⟨⟨(R u71 Z749 71),(R (R Z7192 u28 28) u92 92),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u35 (R u7 Z1996 7) 35),Z3519,(R (R (R Z5030 u50 50) u78 78) u114 114)⟩,⟨⟨(R u84 Z1012 84),(R (R Z7692 u28 28) u92 92),(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R Z2344 u125 125),Z3868,(R (R Z5384 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5433,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1110,(R (R Z7766 u28 28) u92 92),Z1110,Z1110⟩,Z2428,(R Z4071 u78 78)⟩,⟨⟨(R u71 Z322 71),(R (R Z5638 u50 50) u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1470 u30 30) u61 61),Z2864,(R Z4647 u127 127)⟩,⟨⟨Z546,(R (R Z5817 u50 50) u114 114),Z546,Z546⟩,(R u35 (R Z1788 u3 3) 35),Z3333,(R (R Z4889 u50 50) u114 114)⟩,⟨⟨Z804,(R (R Z7359 u28 28) u92 92),Z804,Z804⟩,(R Z2080 u120 120),Z3614,(R (R Z5222 u22 22) u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5488 u50 50) u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u7 Z1146 7),(R (R Z2478 u46 46) u64 64),(R Z4220 u22 22)⟩,⟨⟨(R u7 Z341 7),Z5680,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1574,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4737 u78 78) u93 93)⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R (R (R Z5859 u50 50) u53 53) u114 114) u127 127),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,(R (R Z1869 u99 99) u108 108),Z3388,(R (R (R Z4960 u50 50) u78 78) u114 114)⟩,⟨⟨Z859,(R (R Z7475 u44 44) u108 108),Z859,Z859⟩,(R u121 Z2128 121),Z3719,(R (R (R (R Z5299 u22 22) u50 50) u53 53) u114 114)⟩⟩,⟨⟨⟨(R Z163 u3 3),(R (R Z5531 u93 93) u127 127),(R Z163 u3 3),(R Z163 u3 3)⟩,(R u84 Z1213 84),(R u121 Z2551 121),Z4331⟩,⟨⟨(R u1 Z398 1),(R Z5733 u38 38),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1640,(R u121 Z3046 121),(R Z4799 u93 93)⟩,⟨⟨(R u7 Z720 7),(R (R Z6928 u44 44) u108 108),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1963,Z3471,(R (R Z5001 u78 78) u127 127)⟩,⟨⟨(R u84 Z948 84),(R (R Z7629 u44 44) u108 108),(R u84 Z948 84),(R u84 Z948 84)⟩,(R (R Z2240 u99 99) u108 108),Z3823,(R Z5351 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R (R Z5576 u50 50) u93 93) u114 114) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R (R (R Z1338 u74 74) u92 92) u122 122),Z2700,Z4443⟩,⟨⟨Z493,(R (R Z5768 u50 50) u114 114),Z493,Z493⟩,(R (R Z1735 u38 38) u50 50),(R u126 Z3203 126),Z4860⟩,⟨⟨Z761,(R (R Z7244 u44 44) u108 108),Z761,Z761⟩,(R u71 Z2013 71),Z3547,(R Z5040 u78 78)⟩,⟨⟨(R u84 Z1019 84),(R (R Z7708 u44 44) u108 108),(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u126 Z2377 126),Z3882,(R (R Z5391 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5438,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1119,(R (R Z7783 u44 44) u108 108),Z1119,Z1119⟩,Z2438,(R Z4091 u78 78)⟩,⟨⟨(R u71 Z328 71),(R Z5646 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u126 Z1541 126),(R (R Z2876 u120 120) u127 127),(R Z4671 u127 127)⟩,⟨⟨(R u10 Z557 10),(R (R Z5826 u50 50) u114 114),(R u10 Z557 10),(R u10 Z557 10)⟩,(R u35 Z1821 35),Z3351,(R (R (R (R Z4931 u22 22) u50 50) u78 78) u114 114)⟩,⟨⟨(R Z808 u78 78),(R (R Z7388 u44 44) u108 108),(R Z808 u78 78),(R Z808 u78 78)⟩,(R u57 Z2086 57),Z3620,(R (R (R Z5241 u22 22) u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5497 u50 50) u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u71 Z1163 71),(R Z2502 u108 108),(R Z4248 u22 22)⟩,⟨⟨(R u71 Z361 71),(R Z5692 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z1601 u93 93) u127 127),(R u121 Z2961 121),(R Z4749 u78 78)⟩,⟨⟨(R Z651 u93 93),(R (R Z6843 u28 28) u92 92),(R Z651 u93 93),(R Z651 u93 93)⟩,Z1900,Z3425,(R (R Z4969 u78 78) u93 93)⟩,⟨⟨(R u84 Z892 84),(R (R Z7529 u28 28) u92 92),(R u84 Z892 84),(R u84 Z892 84)⟩,(R (R Z2183 u108 108) u122 122),Z3737,Z5317⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5544 u93 93),(R u84 Z183 84),(R u84 Z183 84)⟩,(R Z1232 u120 120),(R u35 Z2632 35),Z4364⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5741 u38 38) u50 50) u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1654 u92 92),(R u121 Z3059 121),(R Z4813 u93 93)⟩,⟨⟨(R u71 Z733 71),(R (R Z6982 u28 28) u92 92),(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1976 u118 118),Z3495,(R Z5014 u78 78)⟩,⟨⟨(R u84 Z997 84),(R (R (R (R Z7648 u28 28) u44 44) u92 92) u108 108),(R u84 Z997 84),(R u84 Z997 84)⟩,Z2310,Z3858,(R (R (R Z5367 u38 38) u50 50) u114 114)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z5592 u50 50) u114 114),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,(R Z1363 u28 28),(R (R Z2713 u114 114) u120 120),(R (R Z4492 u50 50) u114 114)⟩,⟨⟨(R Z518 u3 3),(R (R (R Z5775 u50 50) u53 53) u114 114),(R Z518 u3 3),(R Z518 u3 3)⟩,Z1751,(R (R Z3233 u61 61) u64 64),(R Z4867 u127 127)⟩,⟨⟨Z774,(R (R Z7279 u44 44) u108 108),Z774,Z774⟩,Z2030,Z3566,(R (R (R Z5045 u50 50) u78 78) u114 114)⟩,⟨⟨Z1023,(R (R Z7738 u28 28) u92 92),Z1023,Z1023⟩,(R u126 Z2388 126),(R Z3974 u78 78),(R (R Z5403 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5453 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1127 u118 118),(R (R Z7793 u44 44) u108 108),(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R Z2450 u127 127),(R (R Z4108 u53 53) u78 78)⟩,⟨⟨(R u71 Z332 71),(R Z5658 u38 38),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1555,(R u56 Z2884 56),(R (R (R Z4679 u50 50) u53 53) u114 114)⟩,⟨⟨(R (R (R Z596 u74 74) u92 92) u108 108),(R (R (R Z5839 u50 50) u53 53) u114 114),(R (R (R Z596 u74 74) u92 92) u108 108),(R (R (R Z596 u74 74) u92 92) u108 108)⟩,(R u35 Z1828 35),Z3372,(R Z4939 u78 78)⟩,⟨⟨(R u1 Z817 1),(R (R Z7419 u44 44) u108 108),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u121 Z2112 121),Z3642,(R (R (R Z5271 u22 22) u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5511 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1171 71),(R Z2506 u108 108),Z4276⟩,⟨⟨(R u71 Z365 71),(R (R (R Z5697 u50 50) u114 114) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1605 u93 93) u127 127),Z3018,(R Z4785 u93 93)⟩,⟨⟨(R u10 Z663 10),(R (R Z6852 u44 44) u108 108),(R u10 Z663 10),(R u10 Z663 10)⟩,Z1908,Z3437,(R (R (R Z4978 u78 78) u93 93) u127 127)⟩,⟨⟨Z907,(R (R Z7561 u44 44) u108 108),Z907,Z907⟩,(R (R (R Z2188 u74 74) u108 108) u122 122),Z3754,(R Z5326 u127 127)⟩⟩,⟨⟨⟨Z189,(R (R (R Z5553 u50 50) u93 93) u114 114),Z189,Z189⟩,(R u121 Z1265 121),(R Z2662 u99 99),(R Z4387 u93 93)⟩,⟨⟨(R u10 Z446 10),Z5754,(R u10 Z446 10),(R u10 Z446 10)⟩,(R u35 (R u1 Z1663 1) 35),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z4825 u93 93) u127 127)⟩,⟨⟨(R u71 Z742 71),(R (R Z6999 u28 28) u92 92),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u7 Z1987 7),Z3503,(R (R Z5020 u78 78) u127 127)⟩,⟨⟨(R u84 Z1003 84),(R (R Z7678 u44 44) u108 108),(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R (R Z2320 u46 46) u61 61),Z3862,Z5380⟩⟩,⟨⟨⟨(R Z294 u78 78),(R Z5616 u127 127),(R Z294 u78 78),(R Z294 u78 78)⟩,(R Z1388 u92 92),(R (R Z2769 u118 118) u125 125),(R (R Z4568 u50 50) u114 114)⟩,⟨⟨Z529,(R Z5788 u127 127),Z529,Z529⟩,(R Z1761 u114 114),(R u126 Z3306 126),(R Z4875 u127 127)⟩,⟨⟨Z780,Z7298,Z780,Z780⟩,Z2058,Z3589,(R (R Z5056 u78 78) u127 127)⟩,⟨⟨Z1056,(R (R (R (R Z7744 u28 28) u44 44) u92 92) u108 108),Z1056,Z1056⟩,Z2403,Z4010,(R Z5419 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5429 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1103,(R (R (R (R Z7763 u28 28) u44 44) u92 92) u108 108),Z1103,Z1103⟩,Z2413,(R Z4060 u78 78)⟩,⟨⟨(R u71 Z318 71),(R (R Z5632 u50 50) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1393,(R u56 Z2833 56),(R (R Z4627 u50 50) u114 114)⟩,⟨⟨Z543,(R (R Z5802 u50 50) u114 114),Z543,Z543⟩,(R u35 Z1773 35),Z3323,(R (R Z4883 u50 50) u114 114)⟩,⟨⟨Z801,(R (R Z7349 u44 44) u108 108),Z801,Z801⟩,Z2074,Z3610,(R Z5209 u22 22)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R Z5482 u50 50) u114 114),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u7 Z1137 7),(R (R Z7851 u44 44) u108 108),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2463,(R (R Z4200 u22 22) u93 93)⟩,⟨⟨(R u7 Z338 7),Z5673,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1566,(R u56 (R u54 Z2894 54) 56),(R (R (R Z4692 u50 50) u114 114) u127 127)⟩,⟨⟨Z620,(R (R Z5855 u50 50) u114 114),Z620,Z620⟩,(R (R Z1865 u99 99) u108 108),Z3384,(R Z4950 u78 78)⟩,⟨⟨(R u65 Z849 65),(R (R Z7457 u44 44) u108 108),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u121 Z2123 121),Z3670,(R (R (R Z5292 u22 22) u50 50) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5519 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u56 Z1191 56),(R u121 Z2547 121),(R Z4315 u93 93)⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5726 u38 38) u50 50) u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1630 u30 30) u64 64),(R u57 Z3030 57),Z4794⟩,⟨⟨(R u7 Z714 7),(R (R Z6913 u44 44) u108 108),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1951,Z3451,(R (R Z4990 u78 78) u127 127)⟩,⟨⟨(R Z943 u3 3),Z7604,(R Z943 u3 3),(R Z943 u3 3)⟩,(R (R Z2237 u99 99) u108 108),Z3762,(R (R Z5339 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5572 u50 50) u93 93) u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u56 Z2671 56),Z4431⟩,⟨⟨(R u10 Z456 10),(R (R Z5762 u50 50) u114 114),(R u10 Z456 10),(R u10 Z456 10)⟩,(R u65 Z1695 65),(R (R (R Z3121 u92 92) u108 108) u122 122),(R (R Z4843 u50 50) u114 114)⟩,⟨⟨(R u71 Z751 71),(R (R Z7198 u44 44) u108 108),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u7 Z1997 7),Z3521,(R (R Z5035 u78 78) u127 127)⟩,⟨⟨(R u84 Z1015 84),(R (R (R (R Z7693 u28 28) u44 44) u92 92) u108 108),(R u84 Z1015 84),(R u84 Z1015 84)⟩,(R Z2345 u125 125),Z3875,Z5385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5434,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1113,(R (R Z7767 u28 28) u92 92),Z1113,Z1113⟩,Z2429,(R Z4082 u78 78)⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5639 u50 50) u53 53) u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,(R (R Z1471 u30 30) u61 61),(R (R Z2872 u120 120) u127 127),(R Z4648 u127 127)⟩,⟨⟨(R u10 Z547 10),Z5821,(R u10 Z547 10),(R u10 Z547 10)⟩,(R u35 (R Z1791 u3 3) 35),Z3337,(R (R (R Z4890 u50 50) u53 53) u114 114)⟩,⟨⟨(R Z805 u78 78),(R (R Z7360 u28 28) u92 92),(R Z805 u78 78),(R Z805 u78 78)⟩,(R Z2081 u120 120),Z3615,(R (R (R Z5224 u22 22) u38 38) u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5493 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u7 Z1148 7),(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z4224 u22 22)⟩,⟨⟨(R u7 Z342 7),(R (R Z5681 u50 50) u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1584,(R u121 Z2955 121),(R Z4738 u78 78)⟩,⟨⟨(R Z647 u78 78),(R (R (R Z5862 u50 50) u114 114) u127 127),(R Z647 u78 78),(R Z647 u78 78)⟩,Z1871,Z3390,(R Z4964 u78 78)⟩,⟨⟨Z864,Z7481,Z864,Z864⟩,Z2136,Z3722,(R (R (R Z5301 u22 22) u50 50) u114 114)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R (R (R (R Z5536 u38 38) u50 50) u93 93) u114 114),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R u84 Z1219 84),Z2613,Z4340⟩,⟨⟨(R u65 Z424 65),(R Z5736 u38 38),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1646,(R u121 Z3047 121),Z4800⟩,⟨⟨(R u7 Z722 7),(R (R Z6942 u44 44) u108 108),(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1971 u118 118),Z3472,(R (R (R (R Z5006 u38 38) u50 50) u78 78) u114 114)⟩,⟨⟨(R u84 Z950 84),Z7630,(R u84 Z950 84),(R u84 Z950 84)⟩,(R Z2241 u99 99),Z3830,(R Z5352 u38 38)⟩⟩,⟨⟨⟨Z247,(R (R Z5580 u93 93) u127 127),Z247,Z247⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),(R u84 Z2701 84),(R (R Z4447 u50 50) u114 114)⟩,⟨⟨Z503,Z5772,Z503,Z503⟩,Z1740,(R u126 Z3209 126),(R (R Z4862 u50 50) u114 114)⟩,⟨⟨Z768,(R (R (R (R Z7253 u28 28) u44 44) u92 92) u108 108),Z768,Z768⟩,(R u71 Z2018 71),Z3548,(R (R Z5041 u78 78) u127 127)⟩,⟨⟨(R (R u84 Z1020 84) u92 92),(R (R Z7729 u44 44) u108 108),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,(R u126 Z2380 126),Z3883,(R Z5396 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5441,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1124 u118 118),(R (R Z7787 u44 44) u108 108),(R Z1124 u118 118),(R Z1124 u118 118)⟩,Z2440,(R Z4095 u78 78)⟩,⟨⟨(R u71 Z329 71),(R Z5653 u38 38),(R u71 Z329 71),(R u71 Z329 71)⟩,(R u126 Z1544 126),(R u56 (R u54 Z2879 54) 56),(R Z4672 u127 127)⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R (R Z5827 u50 50) u114 114) u127 127),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u35 Z1822 35),Z3352,(R (R Z4935 u22 22) u78 78)⟩,⟨⟨(R Z810 u78 78),(R (R Z7393 u44 44) u108 108),(R Z810 u78 78),(R Z810 u78 78)⟩,(R u57 Z2089 57),Z3632,(R (R Z5246 u22 22) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5498 u50 50) u114 114) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1165 71),(R Z2503 u108 108),Z4263⟩,⟨⟨(R u71 Z362 71),(R (R Z5693 u50 50) u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1602 u93 93) u127 127),(R u121 Z2962 121),(R (R Z4750 u78 78) u127 127)⟩,⟨⟨(R u10 Z653 10),(R (R (R (R Z6844 u28 28) u44 44) u92 92) u108 108),(R u10 Z653 10),(R u10 Z653 10)⟩,Z1902,Z3427,(R (R Z4971 u78 78) u93 93)⟩,⟨⟨(R u84 Z901 84),(R (R Z7535 u44 44) u108 108),(R u84 Z901 84),(R u84 Z901 84)⟩,(R (R (R Z2185 u74 74) u108 108) u122 122),Z3739,Z5319⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R (R Z5545 u50 50) u93 93) u114 114),(R u84 Z184 84),(R u84 Z184 84)⟩,(R u57 Z1239 57),Z2646,(R Z4368 u127 127)⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z5742 u38 38) u50 50) u114 114) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1655 u92 92),(R u121 Z3060 121),(R Z4816 u93 93)⟩,⟨⟨(R u71 Z736 71),(R (R Z6992 u28 28) u92 92),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1977,Z3498,(R (R (R Z5015 u50 50) u78 78) u114 114)⟩,⟨⟨(R u84 Z999 84),(R (R Z7650 u28 28) u92 92),(R u84 Z999 84),(R u84 Z999 84)⟩,(R (R Z2316 u46 46) u61 61),Z3859,Z5374⟩⟩,⟨⟨⟨Z285,(R Z5597 u127 127),Z285,Z285⟩,(R Z1364 u28 28),Z2761,(R Z4515 u38 38)⟩,⟨⟨Z522,(R (R Z5777 u50 50) u114 114),Z522,Z522⟩,Z1753,(R (R Z3234 u61 61) u64 64),Z4868⟩,⟨⟨Z777,(R (R Z7283 u44 44) u108 108),Z777,Z777⟩,(R u56 Z2047 56),Z3572,(R (R (R (R Z5046 u50 50) u78 78) u114 114) u127 127)⟩,⟨⟨(R Z1044 u22 22),(R (R Z7739 u28 28) u92 92),(R Z1044 u22 22),(R Z1044 u22 22)⟩,(R u126 Z2391 126),(R Z3976 u78 78),(R (R (R Z5404 u50 50) u53 53) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5458 u38 38) u50 50) u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1128 u118 118),Z7796,(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R Z2451 u127 127),(R Z4116 u78 78)⟩,⟨⟨(R u71 Z333 71),(R Z5661 u38 38),(R u71 Z333 71),(R u71 Z333 71)⟩,Z1557,(R u56 Z2885 56),(R (R (R Z4680 u50 50) u53 53) u114 114)⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R (R Z5841 u50 50) u114 114),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,Z1831,Z3373,(R Z4944 u78 78)⟩,⟨⟨(R u1 Z821 1),(R (R Z7430 u44 44) u108 108),(R u1 Z821 1),(R u1 Z821 1)⟩,(R u121 Z2115 121),Z3649,(R (R (R Z5279 u22 22) u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5512 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1172 71),Z2507,Z4279⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5711 u38 38) u50 50) u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1606,(R u57 Z3019 57),Z4786⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z6859 u44 44) u108 108),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,Z1914,Z3443,(R Z4981 u78 78)⟩,⟨⟨(R Z915 u114 114),(R (R Z7584 u44 44) u108 108),(R Z915 u114 114),(R Z915 u114 114)⟩,Z2189,Z3756,(R Z5327 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5558 u93 93) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u121 Z1270 121),(R Z2663 u99 99),(R (R (R Z4399 u50 50) u93 93) u114 114)⟩,⟨⟨(R u10 Z447 10),(R (R Z5755 u50 50) u114 114),(R u10 Z447 10),(R u10 Z447 10)⟩,(R u1 Z1666 1),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4828⟩,⟨⟨(R u71 Z745 71),(R (R Z7027 u44 44) u108 108),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u35 (R u7 Z1990 7) 35),Z3505,(R (R (R Z5023 u50 50) u78 78) u114 114)⟩,⟨⟨(R u84 Z1006 84),(R (R Z7682 u44 44) u108 108),(R u84 Z1006 84),(R u84 Z1006 84)⟩,(R Z2321 u61 61),Z3863,(R Z5381 u127 127)⟩⟩,⟨⟨⟨(R Z295 u78 78),(R (R Z5619 u50 50) u114 114),(R Z295 u78 78),(R Z295 u78 78)⟩,(R Z1389 u92 92),(R (R Z2770 u118 118) u125 125),(R Z4587 u127 127)⟩,⟨⟨Z535,(R (R Z5790 u50 50) u114 114),Z535,Z535⟩,(R Z1762 u114 114),Z3317,Z4876⟩,⟨⟨Z783,(R (R Z7303 u44 44) u108 108),Z783,Z783⟩,Z2061,Z3591,(R (R Z5197 u22 22) u38 38)⟩,⟨⟨(R Z1070 u93 93),(R (R (R (R Z7755 u28 28) u44 44) u92 92) u108 108),(R Z1070 u93 93),(R Z1070 u93 93)⟩,Z2404,Z4012,(R Z5422 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16346 ok16346)
