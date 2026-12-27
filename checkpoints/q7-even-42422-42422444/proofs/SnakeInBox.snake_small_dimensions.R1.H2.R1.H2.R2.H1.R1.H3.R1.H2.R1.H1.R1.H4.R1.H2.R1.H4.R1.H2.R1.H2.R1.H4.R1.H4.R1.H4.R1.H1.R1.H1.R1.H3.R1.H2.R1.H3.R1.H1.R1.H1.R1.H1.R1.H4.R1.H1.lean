import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s30833 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 57349) (lf 57349)) (node (lf 55528894275589) (lf 8265042148516679974936) (lf 55528894275589) (lf 55528894275589)) (node (lf 1613893) (lf 9371954901322555981888) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 87970325725196) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7379382255801213173892) (lf 94567328989228) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 95119232770189) (lf 7822284272944942678060) (lf 95119232770189) (lf 95119232770189)) (node (lf 114362699776136) (lf 1035951066443415628) (lf 114362699776136) (lf 114362699776136)) (node (lf 2023635) (lf 720658410730946582) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 1008916274136809479) (lf 14161207443) (lf 14161207443)) (node (lf 1387137825643986964) (lf 9371810779537410097204) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698602707) (lf 9150612004428334268512) (lf 14698602707) (lf 14698602707)) (node (lf 3260675) (lf 111061412429856) (lf 3260675) (lf 3260675))) (node (node (lf 828746454143238280) (lf 1144034161448697946) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 104466222497946) (lf 7896161326730020814902) (lf 104466222497946) (lf 104466222497946)) (node (lf 69825498701855) (lf 81372987424776) (lf 69825498701855) (lf 69825498701855)) (node (lf 3408183) (lf 14899675230) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597575) (lf 3359103) (lf 1597575) (lf 1597575)) (node (lf 125905692565637) (lf 8486457120597125791768) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670170696942895236) (lf 1117002666804346952) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108012517094375590) (lf 108861046964236) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 79174300680324) (lf 1026919680147488820) (lf 79174300680324) (lf 79174300680324)) (node (lf 11879702699) (lf 954857684640301100) (lf 11879702699) (lf 11879702699)) (node (lf 5436448781) (lf 8412697198885266473044) (lf 5436448781) (lf 5436448781)) (node (lf 8523800663) (lf 7305766419586253045782) (lf 8523800663) (lf 8523800663))) (node (node (lf 117108257235077) (lf 123151745384459) (lf 117108257235077) (lf 117108257235077)) (node (lf 11437260579116744491030) (lf 1035926877187440692) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9003002017000365523092) (lf 16442785800) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162383) (lf 891813892429758502) (lf 3162383) (lf 3162383))) (node (node (lf 2214846487) (lf 1144039658134208519) (lf 2214846487) (lf 2214846487)) (node (lf 11732696719620923834398) (lf 8412724203990356328502) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1008928926708973774) (lf 87970057289736) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3162439) (lf 130855037943876) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9463472261) (lf 864774700399067160) (lf 9463472261) (lf 9463472261)) (node (lf 127005875298467) (lf 1008889886529028120) (lf 127005875298467) (lf 127005875298467)) (node (lf 127007486189767) (lf 9150566955237920948296) (lf 127007486189767) (lf 127007486189767)) (node (lf 876589) (lf 7305631310497920057364) (lf 876589) (lf 876589))) (node (node (lf 1695919) (lf 1008906378532012043) (lf 1695919) (lf 1695919)) (node (lf 1369129474381414416) (lf 8486466138791496826924) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14966972619) (lf 981902373625217110) (lf 14966972619) (lf 14966972619)) (node (lf 2039929) (lf 999881587628425238) (lf 2039929) (lf 2039929))) (node (node (lf 84023517546408279781031942) (lf 1026937272333533268) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076626847213796245654) (lf 8486484157588052852788) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999917328870719638) (lf 16442900502) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3162395) (lf 12349423658) (lf 3162395) (lf 3162395))) (node (node (lf 53330676293657) (lf 7895981166252251250712) (lf 53330676293657) (lf 53330676293657)) (node (lf 175926223028256) (lf 8043681241621995257920) (lf 175926223028256) (lf 175926223028256)) (node (lf 123709958095056) (lf 101164197412872) (lf 123709958095056) (lf 123709958095056)) (node (lf 3473751) (lf 122059347443786) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1237127) (lf 810742494416699403) (lf 1237127) (lf 1237127)) (node (lf 101166882275464) (lf 7896017206044386557996) (lf 101166882275464) (lf 101166882275464)) (node (lf 57729259986953) (lf 1035944469373550668) (lf 57729259986953) (lf 57729259986953)) (node (lf 1144045712428351662) (lf 104463537258516) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10805715081) (lf 954868683179196480) (lf 10805715081) (lf 10805715081)) (node (lf 3691421747) (lf 9150620983040286703660) (lf 3691421747) (lf 3691421747)) (node (lf 15101206729) (lf 9372062999808240975958) (lf 15101206729) (lf 15101206729)) (node (lf 1720444884563640414) (lf 828753601639006240) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1261021641035644936) (lf 117654858416135) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 16711622837) (lf 8486367065097252634678) (lf 16711622837) (lf 16711622837)) (node (lf 999920078253867210) (lf 16443277380) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260711) (lf 130853695766576) (lf 3260711) (lf 3260711))) (node (node (lf 6644097059) (lf 819738702179123224) (lf 6644097059) (lf 6644097059)) (node (lf 869298094524989600) (lf 954868681233039424) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1876069) (lf 828743704692031500) (lf 1876069) (lf 1876069)) (lf 3539297)))) (node (node (node (node (lf 286727) (lf 3506547) (lf 286727) (lf 286727)) (node (lf 12148056227) (lf 9371846792941266337816) (lf 12148056227) (lf 12148056227)) (node (lf 55531042086981) (lf 9371972915721065496640) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798918) (lf 738667311682322444) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 352267) (lf 864790093561856052) (lf 352267) (lf 352267)) (node (lf 792728653582860428) (lf 8412580083304722071596) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 981897982089117834) (lf 125351439925324) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1728691) (lf 828753600967917590) (lf 1728691) (lf 1728691))) (node (node (lf 1220629) (lf 1035937874518523976) (lf 1220629) (lf 1220629)) (node (lf 103916265447573) (lf 8043681235024925491252) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698569875) (lf 1144037459111002208) (lf 14698569875) (lf 14698569875)) (node (lf 3514795) (lf 122056528871456) (lf 3514795) (lf 3514795))) (node (node (lf 10404368998033136959498) (lf 123152416636939) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1548469) (lf 9371900852629469298742) (lf 1548469) (lf 1548469)) (node (lf 69825364418639) (lf 7010438362724686807048) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162431) (lf 107764890763326) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1335443) (lf 3473791) (lf 1335443) (lf 1335443)) (node (lf 56628540137507) (lf 8043744270026546003992) (lf 56628540137507) (lf 56628540137507)) (node (lf 47833655337027) (lf 8486457146985404858440) (lf 47833655337027) (lf 47833655337027)) (node (lf 66527500755017) (lf 9396092940) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 647185) (lf 98965375500340) (lf 647185) (lf 647185)) (node (lf 12819226795) (lf 1026915279751970860) (lf 12819226795) (lf 12819226795)) (node (lf 6376005711) (lf 1008922871877861460) (lf 6376005711) (lf 6376005711)) (node (lf 7986667575) (lf 107762206408726) (lf 7986667575) (lf 7986667575))) (node (node (lf 954846693886673028) (lf 126452897726540) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11437512784544503480342) (lf 7896161325630509187124) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 52232641470487) (lf 1103475376589717516) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293455) (lf 104464745218086) (lf 3293455) (lf 3293455))) (node (node (lf 4228112411) (lf 1117019160485757030) (lf 4228112411) (lf 4228112411)) (node (lf 17114341567) (lf 1026920777712959542) (lf 17114341567) (lf 17114341567)) (node (lf 1144036915530088654) (lf 90169080578056) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3457353) (lf 8191264204709729747014) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10000375941) (lf 954846693215076376) (lf 10000375941) (lf 10000375941)) (node (lf 12416508069) (lf 1026904285038542872) (lf 12416508069) (lf 12416508069)) (node (lf 127008023109831) (lf 1008916274808094792) (lf 127008023109831) (lf 127008023109831)) (node (lf 1957999) (lf 6272631656766815633428) (lf 1957999) (lf 1957999))) (node (node (lf 2214731789) (lf 1035927978913873974) (lf 2214731789) (lf 2214731789)) (node (lf 12953460911) (lf 8486484153190006341676) (lf 12953460911) (lf 12953460911)) (node (lf 16040845519) (lf 1008923971389489238) (lf 16040845519) (lf 16040845519)) (node (lf 25233924200) (lf 87971265249306) (lf 25233924200) (lf 25233924200))) (node (node (lf 118209782145171) (lf 1117009264881107028) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639157) (lf 1008905279691817012) (lf 12416639157) (lf 12416639157)) (node (lf 9076798001593970114710) (lf 1103503965234642976) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3375389) (lf 111062083518506) (lf 3375389) (lf 3375389))) (node (node (lf 123705863905425) (lf 7379508360984463310872) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115691421881) (lf 900825485704495168) (lf 106115691421881) (lf 106115691421881)) (node (lf 123709823778976) (lf 107761266884616) (lf 123709823778976) (lf 123709823778976)) (node (lf 3440987) (lf 1071967769371410506) (lf 3440987) (lf 3440987)))) (node (node (node (lf 40133852209157) (lf 94563100622855) (lf 40133852209157) (lf 40133852209157)) (node (lf 11745468587) (lf 810742498040643628) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874249) (lf 1008923970718318668) (lf 57729796874249) (lf 57729796874249)) (node (lf 15973613744) (lf 107762072190996) (lf 15973613744) (lf 15973613744))) (node (node (lf 14027071633) (lf 1026926277217255488) (lf 14027071633) (lf 14027071633)) (node (lf 12282405043) (lf 7896026217641687826484) (lf 12282405043) (lf 12282405043)) (node (lf 1008921229322158224) (lf 9150593986731289870426) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 140204310388927) (lf 882806692772347936) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 84122774184073) (lf 1144031962157006934) (lf 84122774184073) (lf 84122774184073)) (node (lf 136902151184537) (lf 8412616117599299239990) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101305051) (lf 16443490398) (lf 15101305051) (lf 15101305051)) (node (lf 3178801) (lf 936856486981271620) (lf 3178801) (lf 3178801))) (node (node (lf 15235063971) (lf 7896071238244798824472) (lf 15235063971) (lf 15235063971)) (node (lf 5570617411) (lf 8412679173491640680512) (lf 5570617411) (lf 5570617411)) (node (lf 7047258149) (lf 7674512144379207122956) (lf 7047258149) (lf 7047258149)) (lf 3309929)))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 1106053) (lf 1106053)) (node (lf 12148121765) (lf 1035911484024651800) (lf 12148121765) (lf 12148121765)) (node (lf 125908377182403) (lf 1144019866924957760) (lf 125908377182403) (lf 125908377182403)) (node (lf 127008828350631) (lf 93467883945996) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1400971) (lf 98965106819124) (lf 1400971) (lf 1400971)) (node (lf 3288719399) (lf 9371810775139363586092) (lf 3288719399) (lf 3288719399)) (node (lf 981897982089117834) (lf 1144040757645852748) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007253) (lf 6494019608349008805910) (lf 2007253) (lf 2007253))) (node (node (lf 5704458261) (lf 1144024264971190279) (lf 5704458261) (lf 5704458261)) (node (lf 9002857885867424759956) (lf 900818888634728500) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1531270608053633044) (lf 9371981942711529554020) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3211529) (lf 765702103586127908) (lf 3211529) (lf 3211529))) (node (node (lf 2214813709) (lf 1144037459110920203) (lf 2214813709) (lf 2214813709)) (node (lf 12685058221) (lf 963870382929657910) (lf 12685058221) (lf 12685058221)) (node (lf 123710025195735) (lf 7231817306008113594376) (lf 123710025195735) (lf 123710025195735)) (node (lf 3350935) (lf 12751536190) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 116557292929035) (lf 1089541) (lf 1089541)) (node (lf 10847144912192639614982) (lf 963853890255241240) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 56630687948871) (lf 8043744296414825070664) (lf 56630687948871) (lf 56630687948871)) (node (lf 1621361843598311496) (lf 7231799298206673846292) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 1187979) (lf 1144013269854748683) (lf 1187979) (lf 1187979)) (node (lf 16040583343) (lf 1144008871808434220) (lf 16040583343) (lf 16040583343)) (node (lf 6375989319) (lf 9371972926716181774420) (lf 6375989319) (lf 6375989319)) (node (lf 16712130743) (lf 891795196571336726) (lf 16712130743) (lf 16712130743))) (node (node (lf 954862087250813060) (lf 136348502523980) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 135802505339063) (lf 954862084163272756) (lf 135802505339063) (lf 135802505339063)) (node (lf 12618104422856248672278) (lf 1103478675661520916) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3227927) (lf 108862791794726) (lf 3227927) (lf 3227927))) (node (node (lf 6375858207) (lf 136348770959466) (lf 6375858207) (lf 6375858207)) (node (lf 12819292335) (lf 9150620988537844842550) (lf 12819292335) (lf 12819292335)) (node (lf 193520556818464) (lf 6494019600652427411464) (lf 193520556818464) (lf 193520556818464)) (node (lf 3375445) (lf 122059079008326) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221666949) (lf 1026904284635267079) (lf 13221666949) (lf 13221666949)) (node (lf 12416589989) (lf 9371981900930087698456) (lf 12416589989) (lf 12416589989)) (node (lf 8486466157489772093574) (lf 9150611991234194735176) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 69826438291503) (lf 91269397528596) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5435957257) (lf 100064887128118) (lf 5435957257) (lf 5435957257)) (node (lf 106114751766673) (lf 1008900881645305900) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750395977) (lf 1026938369899003990) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905708437688) (lf 7674728324857902694426) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 963870386017198214) (lf 981902375571374166) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 106115288719513) (lf 9371972909123995729972) (lf 106115288719513) (lf 106115288719513)) (node (lf 1558297154224275482) (lf 16443015204) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3522845) (lf 999900284157935664) (lf 3522845) (lf 3522845))) (node (node (lf 123156108083344) (lf 8412526029114077249560) (lf 123156108083344) (lf 123156108083344)) (node (lf 106115691389089) (lf 963875879145537600) (lf 106115691389089) (lf 106115691389089)) (node (lf 7181492323) (lf 111059801817096) (lf 7181492323) (lf 7181492323)) (node (lf 3277151) (lf 15972810856) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9740205143286557491204) (lf 954857688062918700) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26941055131685) (lf 7822239236948668891180) (lf 26941055131685) (lf 26941055131685)) (node (lf 110514274869385) (lf 1117010363385823308) (lf 110514274869385) (lf 110514274869385)) (node (lf 974899) (lf 7674755343157132083220) (lf 974899) (lf 974899))) (node (node (lf 1812127763) (lf 1116998269764829248) (lf 1812127763) (lf 1812127763)) (node (lf 1499315) (lf 9371765743541136310324) (lf 1499315) (lf 1499315)) (node (lf 6107619411) (lf 9371972930014716657754) (lf 6107619411) (lf 6107619411)) (node (lf 140204243271870) (lf 999900283084193824) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 101715094462601) (lf 1035947770123173978) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819341467) (lf 9371846809433940754486) (lf 12819341467) (lf 12819341467)) (node (lf 1826911) (lf 6272523563778688778248) (lf 1826911) (lf 1826911)) (node (lf 3326257) (lf 13289062470) (lf 3326257) (lf 3326257))) (node (node (lf 12013887651) (lf 8486367048604578218008) (lf 12013887651) (lf 12013887651)) (node (lf 14161584323) (lf 8412697187890150195264) (lf 14161584323) (lf 14161584323)) (node (lf 125909316706469) (lf 6493929530858903093260) (lf 125909316706469) (lf 125909316706469)) (lf 3457387)))) (node (node (node (node (lf 1597573) (lf 3539321) (lf 1597573) (lf 1597573)) (node (lf 15369412773) (lf 7896161310237346398232) (lf 15369412773) (lf 15369412773)) (node (lf 125908377182341) (lf 1008916274136842312) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805189808295) (lf 891813890684928012) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5167751181) (lf 963869282075574283) (lf 5167751181) (lf 5167751181)) (node (lf 4228243499) (lf 8412616112101741101100) (lf 4228243499) (lf 4228243499)) (node (lf 42336231399437) (lf 8043744303011894837332) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147495) (lf 891813891356016662) (lf 8121147495) (lf 8121147495))) (node (node (lf 99516071190675) (lf 117656804573260) (lf 99516071190675) (lf 99516071190675)) (node (lf 1499191) (lf 963869282075770932) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 1117019159479009382) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326217) (lf 108862657576996) (lf 3326217) (lf 3326217))) (node (node (lf 156132798840852) (lf 125353386131556) (lf 156132798840852) (lf 156132798840852)) (node (lf 69823350956087) (lf 8412697182392592056374) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202833862871) (lf 828750301493461000) (lf 140202833862871) (lf 140202833862871)) (node (lf 3506497) (lf 114362363281476) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630585349) (lf 774702701744422923) (lf 4630585349) (lf 4630585349)) (node (lf 15503515811) (lf 9150566928849641881624) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768159698950) (lf 963880278534307912) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076604459) (lf 7305604288900155785236) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433739) (lf 954863185621057590) (lf 1433739) (lf 1433739)) (node (lf 11215908654132681342992) (lf 954857686116761644) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027448519) (lf 1144030862041235540) (lf 14027448519) (lf 14027448519)) (node (lf 16577781975) (lf 114359276273686) (lf 16577781975) (lf 16577781975))) (node (node (lf 47832447000599) (lf 139647037456460) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642742935) (lf 8412679166894570913844) (lf 105015642742935) (lf 105015642742935)) (node (lf 118211661586583) (lf 16442884116) (lf 118211661586583) (lf 118211661586583)) (node (lf 3408153) (lf 122056931524646) (lf 3408153) (lf 3408153))) (node (node (lf 4362346521) (lf 6715389545532692463640) (lf 4362346521) (lf 4362346521)) (node (lf 1144019871287656622) (lf 9372062982216054931510) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 123710025212113) (lf 891813890416492552) (lf 123710025212113) (lf 123710025212113)) (node (lf 3539285) (lf 8781650087062056714310) (lf 3539285) (lf 3539285)))) (node (node (node (lf 188423) (lf 83569997447179) (lf 188423) (lf 188423)) (node (lf 828759099600830600) (lf 7084360466799689891884) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729259987013) (lf 1144024264971468872) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911023) (lf 891813891221798932) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731940489) (lf 1144014369366392843) (lf 9731940489) (lf 9731940489)) (node (lf 1581233) (lf 1026915280154820652) (lf 1581233) (lf 1581233)) (node (lf 12396644407632502292496) (lf 9150621006130030886998) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1810621) (lf 936833391868379162) (lf 1810621) (lf 1810621))) (node (node (lf 13745439023113) (lf 1026938371845161046) (lf 13745439023113) (lf 13745439023113)) (node (lf 136901614297241) (lf 1144013269855191092) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610379350171) (lf 1103503966308384816) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227941) (lf 108863462883376) (lf 3227941) (lf 3227941))) (node (node (lf 2617548835) (lf 819738700165857304) (lf 2617548835) (lf 2617548835)) (node (lf 869299194305118384) (lf 105560230428736) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369789603) (lf 122054918258696) (lf 15369789603) (lf 15369789603)) (lf 3408225))) (node (node (node (lf 13490004101) (lf 1026915282100977708) (lf 13490004101) (lf 13490004101)) (node (lf 3288703013) (lf 819749697295401004) (lf 3288703013) (lf 3288703013)) (node (lf 936859236700815496) (lf 119853881704524) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2007267) (lf 9932963860) (lf 2007267) (lf 2007267))) (node (node (lf 12013707411) (lf 109960223096904) (lf 12013707411) (lf 12013707411)) (node (lf 1466515) (lf 8412580087702768582708) (lf 1466515) (lf 1466515)) (node (lf 14430150867) (lf 1144034160576118874) (lf 14430150867) (lf 14430150867)) (node (lf 3187075) (lf 882793494874718240) (lf 3187075) (lf 3187075))) (node (node (lf 101715631349897) (lf 1117012563415990362) (lf 101715631349897) (lf 101715631349897)) (node (lf 12819194011) (lf 1026920777310109750) (lf 12819194011) (lf 12819194011)) (node (lf 53332690001999) (lf 5534689829625983565832) (lf 53332690001999) (lf 53332690001999)) (node (lf 3473717) (lf 13557497930) (lf 3473717) (lf 3473717))) (node (node (lf 29140078338083) (lf 900803493458673688) (lf 29140078338083) (lf 29140078338083)) (node (lf 15235342531) (lf 8412724209487914467392) (lf 15235342531) (lf 15235342531)) (node (lf 134155788124324) (lf 7453178237092054122508) (lf 134155788124324) (lf 134155788124324)) (lf 3244399))))) (node (node (node (node (node (lf 155653) (lf 3359091) (lf 155653) (lf 155653)) (node (lf 10773348927599370608674) (lf 8412616101106624823320) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 46734412161093) (lf 8486529200181396406336) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808365607) (lf 828752500785184780) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1138699) (lf 1116987274916986924) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 7896071249239915102252) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 123152416637004) (lf 1663051) (lf 1663051)) (node (lf 2023603) (lf 6272631657866327261206) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 1008916276754251848) (lf 12013756563) (lf 12013756563)) (node (lf 169328347742228) (lf 900818886621462580) (lf 169328347742228) (lf 169328347742228)) (node (lf 14430134467) (lf 9371972933313251541088) (lf 14430134467) (lf 14430134467)) (node (lf 3318163) (lf 909815092638990368) (lf 3318163) (lf 3318163))) (node (node (lf 828750302635278472) (lf 1026943869403299936) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 103366039781530) (lf 8043735279319965663286) (lf 103366039781530) (lf 103366039781530)) (node (lf 52232909938767) (lf 8191020976244990836744) (lf 52232909938767) (lf 52232909938767)) (node (lf 3424567) (lf 1507432) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 125906229436549) (lf 954846691000483864) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026937276495052932) (lf 1144024264971223112) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1108016365720617126) (lf 891789699013197836) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 94567664820362) (lf 1026919677798285323) (lf 94567664820362) (lf 94567664820362)) (node (lf 12819243183) (lf 963864884029259820) (lf 12819243183) (lf 12819243183)) (node (lf 1695823) (lf 981901274113589332) (lf 1695823) (lf 1695823)) (node (lf 8523800631) (lf 104463671476246) (lf 8523800631) (lf 8523800631))) (node (node (lf 117110136316053) (lf 125351037075463) (lf 117110136316053) (lf 117110136316053)) (node (lf 11437512784544503578662) (lf 98963160662068) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1098999269653250196) (lf 1103466580496564236) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3211535) (lf 12349390886) (lf 3211535) (lf 3211535))) (node (node (lf 4228128799) (lf 1144039658738401380) (lf 4228128799) (lf 4228128799)) (node (lf 11732696719070564040734) (lf 8486511180285328752694) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1144037465621479638) (lf 720650714149552136) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3227975) (lf 999906876395864132) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000343173) (lf 900803497418096664) (lf 10000343173) (lf 10000343173)) (node (lf 127005875364007) (lf 9150593950447406153752) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023060679) (lf 9371927884122838220872) (lf 127008023060679) (lf 127008023060679)) (node (lf 827469) (lf 7453205263087864905748) (lf 827469) (lf 827469))) (node (node (lf 927837190414745734) (lf 1026920779659116598) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 106114751783085) (lf 963864885371519020) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040714443) (lf 9150566962934502342742) (lf 16040714443) (lf 16040714443)) (node (lf 206716307161192) (lf 1071939182069088278) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 100615582834835) (lf 1026937269984591883) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651826838) (lf 981883681927544884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553951382) (lf 1103469879971020826) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3244315) (lf 101166479114282) (lf 3244315) (lf 3244315))) (node (node (lf 53330676293649) (lf 8043555118842196099096) (lf 53330676293649) (lf 53330676293649)) (node (lf 1441187619047604256) (lf 8265042170506912530496) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123709958095008) (lf 104462731952136) (lf 123709958095008) (lf 123709958095008)) (node (lf 3490135) (lf 13556842570) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1368199) (lf 819749693805658123) (lf 1368199) (lf 1368199)) (node (lf 101166882259080) (lf 8043591158634331406380) (lf 101166882259080) (lf 101166882259080)) (node (lf 57729796874309) (lf 116555346772044) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040730801) (lf 7305793440084505690132) (lf 16040730801) (lf 16040730801))) (node (node (lf 11879456905) (lf 963875882433953856) (lf 11879456905) (lf 11879456905)) (node (lf 3557187619) (lf 1116987273641803820) (lf 3557187619) (lf 3557187619)) (node (lf 123709085524113) (lf 8412724223781565628506) (lf 123709085524113) (lf 123709085524113)) (node (lf 1720444884563640382) (lf 91270202834976) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1261025489527685128) (lf 117654858416139) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 136901614280857) (lf 864791191127326774) (lf 136901614280857) (lf 136901614280857)) (node (lf 999920078253867162) (lf 1103503967650562116) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3309863) (lf 891817192172601406) (lf 3309863) (lf 3309863))) (node (node (lf 11208532131) (lf 7379562404179991855128) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 9150539929242110165056) (lf 1597507) (lf 1597507)) (node (lf 57731139264549) (lf 7231790286609372577804) (lf 57731139264549) (lf 57731139264549)) (lf 3391845)))) (node (node (node (node (lf 286739) (lf 3252619) (lf 286739) (lf 286739)) (node (lf 15369281699) (lf 954846689524023320) (lf 15369281699) (lf 15369281699)) (node (lf 97926681115943860034904130) (lf 1035933474525855808) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 108203214755541699262988326) (lf 91268860657676) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 614411) (lf 864790088797028363) (lf 614411) (lf 614411)) (node (lf 846773498580123788) (lf 8486367059599694495788) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 113263322349706) (lf 1117018059967332428) (lf 113263322349706) (lf 113263322349706)) (node (lf 1108019663920054450) (lf 7010510428015306260502) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 3556941843) (lf 109960223342664) (lf 3556941843) (lf 3556941843)) (node (lf 101716973625493) (lf 8265042163909842763828) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 9372063005305799114848) (lf 1744981) (lf 1744981)) (node (lf 3547567) (lf 10738270240) (lf 3547567) (lf 3547567))) (node (node (lf 14698111123) (lf 1117015861950873696) (lf 14698111123) (lf 14698111123)) (node (lf 1548461) (lf 8043744286519220420662) (lf 1548461) (lf 1548461)) (node (lf 69825364418591) (lf 7305586267904576503816) (lf 69825364418591) (lf 69825364418591)) (node (lf 3244351) (lf 108864402407486) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597587) (lf 3506559) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 8265105198911463276568) (lf 56628540203047) (lf 56628540203047)) (node (lf 47834058006599) (lf 954873079279550536) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500738633) (lf 5903633724897170210836) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 647199) (lf 1116991672695062580) (lf 647199) (lf 647199)) (node (lf 16040452267) (lf 1035922479140929580) (lf 16040452267) (lf 16040452267)) (node (lf 7449747535) (lf 8486529211176512684116) (lf 7449747535) (lf 7449747535)) (node (lf 17114800375) (lf 7453376400973216923670) (lf 17114800375) (lf 17114800375))) (node (node (lf 954862087250813074) (lf 126450682920971) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 101717107957911) (lf 8043735278220454035508) (lf 101717107957911) (lf 101717107957911)) (node (lf 47834326425623) (lf 1103478675124649996) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326223) (lf 8191210143922015158310) (lf 3326223) (lf 3326223))) (node (node (lf 6375596059) (lf 1144040758250029158) (lf 6375596059) (lf 6375596059)) (node (lf 106115691372719) (lf 9150611981338590085174) (lf 106115691372719) (lf 106115691372719)) (node (lf 1843297) (lf 828753600028393480) (lf 1843297) (lf 1843297)) (node (lf 3178833) (lf 909835983359918150) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074117765) (lf 963853892201398296) (lf 11074117765) (lf 11074117765)) (node (lf 11208532105) (lf 9150611964845915668504) (lf 11208532105) (lf 11208532105)) (node (lf 7896134315035445444742) (lf 9150593976835685220424) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 69826438324327) (lf 6493992585651732906004) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3288473613) (lf 100062672109575) (lf 3288473613) (lf 3288473613)) (node (lf 12953460909) (lf 981879283881033772) (lf 12953460909) (lf 12953460909)) (node (lf 1712209) (lf 9150593984532266614870) (lf 1712209) (lf 1712209)) (node (lf 16712122612) (lf 720660609754202138) (lf 16712122612) (lf 16712122612))) (node (node (lf 819738705199775878) (lf 1117009265149542484) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101717107974297) (lf 8486529193584326639668) (lf 101717107974297) (lf 101717107974297)) (node (lf 1794139) (lf 1103475378200330276) (lf 1794139) (lf 1794139)) (node (lf 3391773) (lf 909820590197129258) (lf 3391773) (lf 3391773))) (node (node (lf 123708011454617) (lf 810731500911099928) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691421873) (lf 9150485886046581620800) (lf 106115691421873) (lf 106115691421873)) (node (lf 1859683) (lf 8191237149027105013768) (lf 1859683) (lf 1859683)) (node (lf 3490139) (lf 13959495760) (lf 3490139) (lf 3490139)))) (node (node (node (lf 40133852274697) (lf 94567060308012) (lf 40133852274697) (lf 40133852274697)) (node (lf 11611234467) (lf 9150395803058917769260) (lf 11611234467) (lf 11611234467)) (node (lf 12101532530700077023300) (lf 1026938369496236108) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15973613744) (lf 8191237155624174780436) (lf 15973613744) (lf 15973613744))) (node (node (lf 14027202705) (lf 1035933476472012864) (lf 14027202705) (lf 14027202705)) (node (lf 1482931) (lf 8043600170231632674868) (lf 1482931) (lf 1482931)) (node (lf 1728595) (lf 8486529214475047567450) (lf 1728595) (lf 1728595)) (node (lf 140204310257855) (lf 891813892027105312) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 101715094462613) (lf 1144031961552699403) (lf 101715094462613) (lf 101715094462613)) (node (lf 16711622809) (lf 8486403093894271664182) (lf 16711622809) (lf 16711622809)) (node (lf 14832853205) (lf 2007144) (lf 14832853205) (lf 14832853205)) (node (lf 3211569) (lf 13154844740) (lf 3211569) (lf 3211569))) (node (node (lf 11476983971) (lf 8043645190834743672856) (lf 11476983971) (lf 11476983971)) (node (lf 6644359235) (lf 963875880487796800) (lf 6644359235) (lf 6644359235)) (node (lf 57731139018789) (lf 81373255860236) (lf 57731139018789) (lf 57731139018789)) (lf 3342697)))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1138821) (lf 1138821)) (node (lf 11611185285) (lf 83569997873176) (lf 11611185285) (lf 11611185285)) (node (lf 125908377215173) (lf 954873077803089992) (lf 125908377215173) (lf 125908377215173)) (node (lf 135805726941383) (lf 765688909446594572) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1663115) (lf 954862086109429812) (lf 1663115) (lf 1663115)) (node (lf 4228259887) (lf 900814488574951468) (lf 4228259887) (lf 4228259887)) (node (lf 44535388921925) (lf 136347495776332) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007221) (lf 93468555034646) (lf 2007221) (lf 2007221))) (node (node (lf 46732801155093) (lf 1144024265575612488) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002839869819446395028) (lf 9150485879449511854132) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1531270608053633044) (lf 1117018059967381604) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227913) (lf 96768029491236) (lf 3227913) (lf 3227913))) (node (node (lf 1812111373) (lf 1035953265466703879) (lf 1812111373) (lf 1812111373)) (node (lf 1564735) (lf 9150548930943806783542) (lf 1564735) (lf 1564735)) (node (lf 123710025195727) (lf 7674539163777948139528) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375425) (lf 108864805060676) (lf 3375425) (lf 3375425)))) (node (node (node (lf 872488965) (lf 117656804573195) (lf 872488965) (lf 872488965)) (node (lf 10847144912193109417990) (lf 9371909843336049639448) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98530627489893313900199942) (lf 8265105225299742343240) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1621361843598295112) (lf 82473304375316) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 1187975) (lf 864791193073483830) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 8043735273822407524396) (lf 1450033) (lf 1450033)) (node (lf 7449731143) (lf 1035944469642133588) (lf 7449731143) (lf 7449731143)) (node (lf 17114783975) (lf 8781541974282720559126) (lf 17114783975) (lf 17114783975))) (node (node (lf 1237015) (lf 136347495530507) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 9150539922645040398388) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104419007622332438) (lf 1103486372243030036) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3277079) (lf 8191246172719034187814) (lf 3277079) (lf 3277079))) (node (node (lf 1318945) (lf 139646433312779) (lf 1318945) (lf 1318945)) (node (lf 17114325175) (lf 9371981917422762115126) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457250336) (lf 93467615510536) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3391829) (lf 13288407110) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221798021) (lf 1026904286984699928) (lf 13221798021) (lf 13221798021)) (node (lf 11879620745) (lf 1116976278525526040) (lf 11879620745) (lf 11879620745)) (node (lf 8486466157489704943750) (lf 9371972920119112007752) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13503516619794991923246) (lf 6494019607249497178132) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3288604689) (lf 1116992772206690358) (lf 3288604689) (lf 3288604689)) (node (lf 12953460909) (lf 9150593961442522431532) (lf 12953460909) (lf 12953460909)) (node (lf 53331750363153) (lf 9150611998930776129622) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712106168) (lf 107762474844186) (lf 16712106168) (lf 16712106168))) (node (node (lf 963870385950048390) (lf 981902375839809622) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136902151184567) (lf 1035926877456089140) (lf 136902151184567) (lf 136902151184567)) (node (lf 1558297154224209946) (lf 16443031590) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3277089) (lf 101166881767472) (lf 3277089) (lf 3277089))) (node (node (lf 123158188531864) (lf 8486313005409049673752) (lf 123158188531864) (lf 123158188531864)) (node (lf 106115557171377) (lf 981890277923455040) (lf 106115557171377) (lf 106115557171377)) (node (lf 6913024067) (lf 909801898499457032) (lf 6913024067) (lf 6913024067)) (lf 3318163))) (node (node (node (lf 9740205143287027277830) (lf 963864887317676076) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 26941055131661) (lf 8043600165833586163756) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455614601) (lf 1144031961552699468) (lf 114912455614601) (lf 114912455614601)) (node (lf 679987) (lf 111060607123476) (lf 679987) (lf 679987))) (node (node (lf 5570224147) (lf 1116998270033264704) (lf 5570224147) (lf 5570224147)) (node (lf 12282388643) (lf 7379562419573154644020) (lf 12282388643) (lf 12282388643)) (node (lf 5839151171) (lf 1035947768177016922) (lf 5839151171) (lf 5839151171)) (node (lf 140204243140798) (lf 101165808025632) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 88520954912905) (lf 1035947770391609434) (lf 88520954912905) (lf 88520954912905)) (node (lf 12685041819) (lf 954863182198439990) (lf 12685041819) (lf 12685041819)) (node (lf 53332690034775) (lf 6493884492663606050824) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375413) (lf 999907981276201030) (lf 3375413) (lf 3375413))) (node (node (lf 15235113123) (lf 864774698452910104) (lf 15235113123) (lf 15235113123)) (node (lf 15235326147) (lf 8486484164185122619456) (lf 15235326147) (lf 15235326147)) (node (lf 134155788370116) (lf 82472767504396) (lf 134155788370116) (lf 134155788370116)) (lf 3506539)))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 15369281669) (lf 8043735262827291246616) (lf 15369281669) (lf 15369281669)) (node (lf 1026937276696404162) (lf 1026930672914759752) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1108016365720846534) (lf 12349177868) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 81000834017446539126980612) (lf 981883683873701940) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 900814490588217388) (lf 4228243495) (lf 4228243495)) (node (lf 5167996941) (lf 8412679184486756958292) (lf 5167996941) (lf 5167996941)) (node (lf 8121147479) (lf 12349259798) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108257235091) (lf 117653516156939) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638307680295) (lf 981883680853688372) (lf 34638307680295) (lf 34638307680295)) (node (lf 1098999269653364932) (lf 1144040757645885542) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3178765) (lf 111061680865316) (lf 3178765) (lf 3178765))) (node (node (lf 156132798840844) (lf 125351439925259) (lf 156132798840844) (lf 156132798840844)) (node (lf 69823350956079) (lf 8486484158687564480566) (lf 69823350956079) (lf 69823350956079)) (node (lf 140202833862863) (lf 7231844327605877866504) (lf 140202833862863) (lf 140202833862863)) (node (lf 3522881) (lf 8191291225207982391364) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483134469) (lf 810731504870522904) (lf 2483134469) (lf 2483134469)) (node (lf 12282355879) (lf 9371927857734559154200) (lf 12282355879) (lf 12282355879)) (node (lf 118210990497987) (lf 9371909869724328706120) (lf 118210990497987) (lf 118210990497987)) (node (lf 13355938164155175485482) (lf 84672327663636) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1695883) (lf 963870384875814966) (lf 1695883) (lf 1695883)) (node (lf 1369121227842879504) (lf 9150539918246993887276) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14966989007) (lf 9372062998708729348180) (lf 14966989007) (lf 14966989007)) (node (lf 16577781943) (lf 122055857782806) (lf 16577781943) (lf 16577781943))) (node (node (lf 47832447049751) (lf 139646433067019) (lf 47832447049751) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 963869283418030132) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068487) (lf 1103503964429336596) (lf 135804653068487) (lf 135804653068487)) (node (lf 3424537) (lf 11140923430) (lf 3424537) (lf 3424537))) (node (node (lf 6509830169) (lf 7084324427007554584600) (lf 6509830169) (lf 6509830169)) (node (lf 1581121) (lf 900825483691229248) (lf 1581121) (lf 1581121)) (node (lf 123710025212065) (lf 936849886690279432) (lf 123710025212065) (lf 123710025212065)) (node (lf 3359063) (lf 114362765934666) (lf 3359063) (lf 3359063)))) (node (node (node (lf 319495) (lf 1116976279532273688) (lf 319495) (lf 319495)) (node (lf 101166882275492) (lf 7379508371979579588652) (lf 101166882275492) (lf 101166882275492)) (node (lf 40136939708425) (lf 9372062992111659581512) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114718415) (lf 909828289731313684) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805715085) (lf 900825487650652224) (lf 10805715085) (lf 10805715085)) (node (lf 1450129) (lf 9150611975841031946284) (lf 1450129) (lf 1450129)) (node (lf 123709085573321) (lf 9371981935014948159574) (lf 123709085573321) (lf 123709085573321)) (node (lf 16376365244) (lf 122056126218266) (lf 16376365244) (lf 16376365244))) (node (node (lf 18143619768329) (lf 1026938369496236043) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953526453) (lf 864791189114060854) (lf 12953526453) (lf 12953526453)) (node (lf 121510733439179) (lf 2007224) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162407) (lf 111062486171696) (lf 3162407) (lf 3162407))) (node (node (lf 2885984291) (lf 8043600154838469885976) (lf 2885984291) (lf 2885984291)) (node (lf 869299194305118368) (lf 1116998268757835840) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15504007363) (lf 9127657480) (lf 15504007363) (lf 15504007363)) (lf 3440993))) (node (node (node (lf 10268844169) (lf 1026915279751708683) (lf 10268844169) (lf 10268844169)) (node (lf 3288702989) (lf 9150404810258172526636) (lf 3288702989) (lf 3288702989)) (node (lf 936859236700815496) (lf 1117012562409111628) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2007251) (lf 828750302432985110) (lf 2007251) (lf 2007251))) (node (node (lf 14161191059) (lf 954873081225707592) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 8486367063997741006900) (lf 1482805) (lf 1482805)) (node (lf 14698586323) (lf 9372063002007264231514) (lf 14698586323) (lf 14698586323)) (node (lf 3195139) (lf 7674737335355692335136) (lf 3195139) (lf 3195139))) (node (node (lf 6789122479188201341064) (lf 1117012563684425818) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12013887643) (lf 100062672289846) (lf 12013887643) (lf 12013887643)) (node (lf 69825498701911) (lf 6124985639985762959368) (lf 69825498701911) (lf 69825498701911)) (node (lf 3506485) (lf 111063023288394) (lf 3506485) (lf 3506485))) (node (node (lf 55528894275619) (lf 7822320290746845429784) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161633475) (lf 8486511185782886891584) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 84671790792716) (lf 1892455) (lf 1892455)) (lf 3285391))))) (node (node (node (node (node (lf 286725) (lf 3391859) (lf 286725) (lf 286725)) (node (lf 10773348923200854310916) (lf 8486403077401597247512) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55530505183301) (lf 1026926275271098432) (lf 55530505183301) (lf 55530505183301)) (node (lf 56631493189671) (lf 7231862344203410636812) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 106507) (lf 819754097288069172) (lf 106507) (lf 106507)) (node (lf 103915460010125) (lf 8043645201829859950636) (lf 103915460010125) (lf 103915460010125)) (node (lf 58829040083011) (lf 1144037459110920268) (lf 58829040083011) (lf 58829040083011)) (node (lf 1859795) (lf 6493992586751244533782) (lf 1859795) (lf 1859795))) (node (node (lf 14161240211) (lf 1008916274136809483) (lf 14161240211) (lf 14161240211)) (node (lf 99517816152213) (lf 7822320306140008218676) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 9371981940512506298464) (lf 14430134419) (lf 14430134419)) (node (lf 3449251) (lf 114359947362336) (lf 3449251) (lf 3449251))) (node (node (lf 828750302635262088) (lf 1035951068658057312) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 104465551409306) (lf 8412670160794827784246) (lf 104465551409306) (lf 104465551409306)) (node (lf 69825364451415) (lf 666607518621007880) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473719) (lf 15973417070) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1335435) (lf 3408255) (lf 1335435) (lf 1335435)) (node (lf 8412526040113556504708) (lf 9150539907251877609496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276696404100) (lf 8265096218100487585864) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 66527500755045) (lf 111060070252556) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 94567463469188) (lf 1035926879402246196) (lf 94567463469188) (lf 94567463469188)) (node (lf 16040468655) (lf 981879282807177260) (lf 16040468655) (lf 16040468655)) (node (lf 5436465227) (lf 9150566961834990714964) (lf 5436465227) (lf 5436465227)) (node (lf 7986798679) (lf 8191210135125922136086) (lf 7986798679) (lf 7986798679))) (node (node (lf 117110136283269) (lf 125353386082380) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437512784544503578646) (lf 1116991671688069172) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1761367) (lf 1103469879031496716) (lf 1761367) (lf 1761367)) (node (lf 3244303) (lf 999900283486847014) (lf 3244303) (lf 3244303))) (node (node (lf 6375612447) (lf 1144039658134208523) (lf 6375612447) (lf 6375612447)) (node (lf 12953575607) (lf 1008906379203444790) (lf 12953575607) (lf 12953575607)) (node (lf 1144037465621479630) (lf 6272631650169745866760) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3260743) (lf 7674755370644922777670) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074084997) (lf 83571944030232) (lf 11074084997) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 9371954879332323426328) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118211393151171) (lf 8412724213885960978504) (lf 118211393151171) (lf 118211393151171)) (node (lf 827437) (lf 87970862596116) (lf 827437) (lf 827437))) (node (node (lf 1187857) (lf 1026920777309929483) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 9150548925446248644652) (lf 11879702701) (lf 11879702701)) (node (lf 14966972615) (lf 9371927891819419615318) (lf 14966972615) (lf 14966972615)) (node (lf 206716307161192) (lf 828750302701420570) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 118207768879251) (lf 1035944471588290644) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653868811560468630) (lf 9150566944242804670516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108003719927611542) (lf 1103486373048336416) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3277083) (lf 107763548586026) (lf 3277083) (lf 3277083))) (node (node (lf 87046201075363972919787536) (lf 8412490000317058220056) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1441187619047604256) (lf 8412616123096857378880) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1013431976714698912) (lf 8191210127429340741640) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3359067) (lf 130855440597066) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1630343) (lf 864785695515344940) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 8264952087519248678956) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 1117009263874179148) (lf 44535120437257) (lf 44535120437257)) (node (lf 1949904) (lf 7453367392674450538516) (lf 1949904) (lf 1949904))) (node (node (lf 14026940553) (lf 981890280943468608) (lf 14026940553) (lf 14026940553)) (node (lf 3557187603) (lf 1144008871808679980) (lf 3557187603) (lf 3557187603)) (node (lf 14027399313) (lf 8486511200076538052698) (lf 14027399313) (lf 14027399313)) (node (lf 1720444884563509310) (lf 96767761055776) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1261025489527668744) (lf 117657073172566) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12953526425) (lf 8043681236124437119030) (lf 12953526425) (lf 12953526425)) (node (lf 999920078253801626) (lf 16443293766) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195179) (lf 12752191550) (lf 3195179) (lf 3195179))) (node (node (lf 11476967587) (lf 864774696439644184) (lf 11476967587) (lf 11476967587)) (node (lf 4765294659) (lf 9371900858127027437632) (lf 4765294659) (lf 4765294659)) (node (lf 55531981545509) (lf 7305577262904345001996) (lf 55531981545509) (lf 55531981545509)) (lf 3457383)))) (node (node (node (node (lf 548899) (lf 3375481) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 963853888912982040) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111478853827) (lf 9371981922920320254016) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407143526599) (lf 8191102043237306908684) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1155211) (lf 900818890580885556) (lf 1155211) (lf 1155211)) (node (lf 846771849111306380) (lf 864785693569187884) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119860593516682) (lf 1144039658134208588) (lf 119860593516682) (lf 119860593516682)) (node (lf 2040053) (lf 7305658333195195957270) (lf 2040053) (lf 2040053))) (node (node (lf 46732801122323) (lf 1117002667811340360) (lf 46732801122323) (lf 46732801122323)) (node (lf 103915996881045) (lf 8412616116499787612212) (lf 103915996881045) (lf 103915996881045)) (node (lf 186922681647172) (lf 1035953265735155812) (lf 186922681647172) (lf 186922681647172)) (node (lf 3383707) (lf 999887085186564128) (lf 3383707) (lf 3383707))) (node (node (lf 119857170497674) (lf 1117015862219309152) (lf 119857170497674) (lf 119857170497674)) (node (lf 12953559221) (lf 8412679167994082541622) (lf 12953559221) (lf 12953559221)) (node (lf 105784551419033653416149022) (lf 82472499068936) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277119) (lf 111063425695806) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597603) (lf 3539327) (lf 1597603) (lf 1597603)) (node (lf 10846928735012479320070) (lf 8412679151501408124952) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630687899719) (lf 9150539933640156676168) (lf 56630687899719) (lf 56630687899719)) (node (lf 1621361843598311524) (lf 6124994653782087483412) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 647215) (lf 1116991672963498036) (lf 647215) (lf 647215)) (node (lf 12819226791) (lf 94565114150956) (lf 12819226791) (lf 12819226791)) (node (lf 5302214727) (lf 1026937270387376212) (lf 5302214727) (lf 5302214727)) (node (lf 16712130791) (lf 108861718052886) (lf 16712130791) (lf 16712130791))) (node (node (lf 7822230218758660702340) (lf 7114162187) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015777091751) (lf 8412670159695316156468) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232641372183) (lf 1103464382010146836) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162391) (lf 107763280150566) (lf 3162391) (lf 3162391))) (node (node (lf 4228112407) (lf 136348502524010) (lf 4228112407) (lf 4228112407)) (node (lf 140200686117047) (lf 9371972910223507357750) (lf 140200686117047) (lf 140200686117047)) (node (lf 53332689952801) (lf 7453232278088559411208) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244369) (lf 8781560015069509140550) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221601413) (lf 981868290710913048) (lf 13221601413) (lf 13221601413)) (node (lf 12416589991) (lf 9371972893730832941080) (lf 12416589991) (lf 12416589991)) (node (lf 8486430125394151096454) (lf 9371954905720602493000) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826438324271) (lf 828752501322055700) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 2214731785) (lf 100064618692662) (lf 2214731785) (lf 2214731785)) (node (lf 11879686289) (lf 9150566939844758159404) (lf 11879686289) (lf 11879686289)) (node (lf 53331750412365) (lf 9371954913417183887446) (lf 53331750412365) (lf 53331750412365)) (node (lf 136905708437688) (lf 891813891624452122) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 963853893275631750) (lf 1144030862645379156) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 136901614297269) (lf 1026919678201331764) (lf 136901614297269) (lf 136901614297269)) (node (lf 52232909840411) (lf 1103478676735262756) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440925) (lf 11409358890) (lf 3440925) (lf 3440925))) (node (node (lf 123708011454609) (lf 8043591147639215128600) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691421857) (lf 9371846814931498893376) (lf 106115691421857) (lf 106115691421857)) (node (lf 6913040483) (lf 108860778528776) (lf 6913040483) (lf 6913040483)) (node (lf 3539291) (lf 999913473465630800) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9739988966106397196292) (lf 94563100622859) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 783720904639398026) (lf 7084369473998944649260) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12101532530700077023240) (lf 1035945568885194828) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1704112) (lf 882786897804951572) (lf 1704112) (lf 1704112))) (node (node (lf 1204243) (lf 105562176831552) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 8412535051706494795828) (lf 12148170915) (lf 12148170915)) (node (lf 5839167571) (lf 1026940568922259546) (lf 5839167571) (lf 5839167571)) (node (lf 140203773386943) (lf 909828290536620064) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88520954929289) (lf 1008926172358901850) (lf 88520954929289) (lf 88520954929289)) (node (lf 9150449853405433594008) (lf 900819988146356278) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15101305045) (lf 134705073422430) (lf 15101305045) (lf 15101305045)) (node (lf 3244337) (lf 107764488405060) (lf 3244337) (lf 3244337))) (node (node (lf 12013854883) (lf 8265006119719660945432) (lf 12013854883) (lf 12013854883)) (node (lf 13356277955) (lf 9371909865326282195008) (lf 13356277955) (lf 13356277955)) (node (lf 6778560549) (lf 6051207673089068548108) (lf 6778560549) (lf 6778560549)) (lf 3391851)))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 1204357) (lf 1204357)) (node (lf 15369347237) (lf 1116976278525280280) (lf 15369347237) (lf 15369347237)) (node (lf 117111478853765) (lf 963880277192048712) (lf 117111478853765) (lf 117111478853765)) (node (lf 135805726941351) (lf 96766418878476) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1155085) (lf 954862086377865268) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 7896107278036934131756) (lf 7449485359) (lf 7449485359)) (node (lf 5436448843) (lf 139646433312844) (lf 5436448843) (lf 5436448843)) (node (lf 2023543) (lf 96767089967126) (lf 2023543) (lf 2023543))) (node (node (lf 5704687637) (lf 1144024264971190283) (lf 5704687637) (lf 5704687637)) (node (lf 9002857884217955877012) (lf 9371846808334429126708) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 186922681532436) (lf 1144039658134257764) (lf 186922681532436) (lf 186922681532436)) (node (lf 3260681) (lf 792723701350400036) (lf 3260681) (lf 3260681))) (node (node (lf 2214764557) (lf 1035953267681312868) (lf 2214764557) (lf 2214764557)) (node (lf 35738356211759) (lf 9371909859828724056118) (lf 35738356211759) (lf 35738356211759)) (node (lf 140202833862875) (lf 84671522357256) (lf 140202833862875) (lf 140202833862875)) (node (lf 3408193) (lf 7674755369545411149892) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409359877) (lf 119855827861515) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 8265123213309972791320) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217785703672605851654) (lf 8412679177889687191624) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449960523) (lf 675621314945531924) (lf 7449960523) (lf 7449960523))) (node (node (lf 1433745) (lf 900819990092513334) (lf 1433745) (lf 1433745)) (node (lf 35737416622125) (lf 8265096202707324796972) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449862223) (lf 9371981933915436531796) (lf 7449862223) (lf 7449862223)) (node (lf 17114783959) (lf 8191264178321450680342) (lf 17114783959) (lf 17114783959))) (node (node (lf 47830433718291) (lf 136348770959436) (lf 47830433718291) (lf 47830433718291)) (node (lf 105015642841239) (lf 9371900851529957670964) (lf 105015642841239) (lf 105015642841239)) (node (lf 12618104422856248573974) (lf 1103489670777962516) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3293463) (lf 909818391173873702) (lf 3293463) (lf 3293463))) (node (node (lf 2214846489) (lf 1144050653854679160) (lf 2214846489) (lf 2214846489)) (node (lf 17114325167) (lf 1116992771199942710) (lf 17114325167) (lf 17114325167)) (node (lf 1585320401457250336) (lf 96766150443016) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424597) (lf 130855172161606) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1105927) (lf 1026904284635267083) (lf 1105927) (lf 1105927)) (node (lf 12416491657) (lf 1143997876692402200) (lf 12416491657) (lf 12416491657)) (node (lf 1646665) (lf 9371981927318366765128) (lf 1646665) (lf 1646665)) (node (lf 17114718439) (lf 828759098391920660) (lf 17114718439) (lf 17114718439))) (node (node (lf 5436088337) (lf 1116992772475125814) (lf 5436088337) (lf 5436088337)) (node (lf 11879686289) (lf 9371954890327439704108) (lf 11879686289) (lf 11879686289)) (node (lf 101553310987325458780586000) (lf 9371972927815693402198) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007261) (lf 882790196339834906) (lf 2007261) (lf 2007261))) (node (node (lf 1253401) (lf 1008923973335646294) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 9371981916323250487348) (lf 12416639129) (lf 12416639129)) (node (lf 1558295504352788506) (lf 1103478677137915946) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178789) (lf 104465416306736) (lf 3178789) (lf 3178789))) (node (node (lf 123158188531856) (lf 810731502924365848) (lf 123158188531856) (lf 123158188531856)) (node (lf 106115557171361) (lf 1026926274868248640) (lf 106115557171361) (lf 106115557171361)) (node (lf 15504023779) (lf 114358336749576) (lf 15504023779) (lf 15504023779)) (lf 3342687))) (node (node (node (lf 9731907717) (lf 1008900883591462956) (lf 9731907717) (lf 9731907717)) (node (lf 24741897609229) (lf 8264961094718503436332) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455598217) (lf 1008926169741606988) (lf 114912455598217) (lf 114912455598217)) (node (lf 1666396739890462770) (lf 114359142055956) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10134659219) (lf 1144019867529101376) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 864790089602433076) (lf 12282388627) (lf 12282388627)) (node (lf 5839151123) (lf 9371981937213971415130) (lf 5839151123) (lf 5839151123)) (node (lf 140203706269886) (lf 7305793446681575456800) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 101715631349909) (lf 119853881704459) (lf 101715631349909) (lf 101715631349909)) (node (lf 12684976283) (lf 963870381587398710) (lf 12684976283) (lf 12684976283)) (node (lf 53332690034767) (lf 76974940848136) (lf 53332690034767) (lf 53332690034767)) (node (lf 3391797) (lf 108864000032838) (lf 3391797) (lf 3391797))) (node (node (lf 8338730055520019054755) (lf 9150449835259330035736) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 981890278997311552) (lf 13624729795) (lf 13624729795)) (node (lf 134155788370084) (lf 828747003226963980) (lf 134155788370084) (lf 134155788370084)) (lf 3539307)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 99517413499013) (lf 8265096191712208519192) (lf 99517413499013) (lf 99517413499013)) (node (lf 954873085387358340) (lf 1035937872303718472) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1108016365720846502) (lf 101164465848332) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 95117487743109) (lf 1008905281637974068) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449468967) (lf 9150485875051465343020) (lf 7449468967) (lf 7449468967)) (node (lf 5436448837) (lf 963886875604074580) (lf 5436448837) (lf 5436448837)) (node (lf 8121147447) (lf 999900282413105174) (lf 8121147447) (lf 8121147447))) (node (node (lf 117110136283283) (lf 119856096297036) (lf 117110136283283) (lf 117110136283283)) (node (lf 30239992635415) (lf 1008905279020564532) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269653364884) (lf 9372063008604333998182) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3195149) (lf 11006705700) (lf 3195149) (lf 3195149))) (node (node (lf 156132396138508) (lf 125353654567012) (lf 156132396138508) (lf 156132396138508)) (node (lf 69823350956063) (lf 981884781439172662) (lf 69823350956063) (lf 69823350956063)) (node (lf 140202699612375) (lf 7305631303900850290696) (lf 140202699612375) (lf 140202699612375)) (node (lf 3547567) (lf 122058944790596) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 810731505138958360) (lf 2483200005) (lf 2483200005)) (node (lf 15503581351) (lf 8412724187497681911832) (lf 15503581351) (lf 15503581351)) (node (lf 127007083520195) (lf 8265123239698251857992) (lf 127007083520195) (lf 127007083520195)) (node (lf 876645) (lf 6125039689778361270292) (lf 876645) (lf 876645))) (node (node (lf 1433735) (lf 981884783385329718) (lf 1433735) (lf 1433735)) (node (lf 11215908654132681342992) (lf 8043744281021662281772) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040730831) (lf 8412697199984778100822) (lf 16040730831) (lf 16040730831)) (node (lf 16577650871) (lf 10067181590) (lf 16577650871) (lf 16577650871))) (node (node (lf 84022336846697872777953286) (lf 963886877550231636) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651925158) (lf 9371909858729212428340) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976533143) (lf 134700107366420) (lf 122609976533143) (lf 122609976533143)) (node (lf 3490073) (lf 96768432144426) (lf 3490073) (lf 3490073))) (node (node (lf 6510092321) (lf 774702703892070424) (lf 6510092321) (lf 6510092321)) (node (lf 35738356162593) (lf 7822320312737077985344) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025113761) (lf 12349145096) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408215) (lf 8191291228506517274698) (lf 3408215) (lf 3408215)))) (node (node (node (lf 581639) (lf 1143997877296545816) (lf 581639) (lf 581639)) (node (lf 96768164659336) (lf 810742496027377708) (lf 96768164659336) (lf 96768164659336)) (node (lf 57729796874311) (lf 1008922871206674508) (lf 57729796874311) (lf 57729796874311)) (node (lf 17114718383) (lf 12349243412) (lf 17114718383) (lf 17114718383))) (node (node (lf 11879456909) (lf 105562176585792) (lf 11879456909) (lf 11879456909)) (node (lf 12953460881) (lf 9371972904725949218860) (lf 12953460881) (lf 12953460881)) (node (lf 14027448521) (lf 1117010363385987158) (lf 14027448521) (lf 14027448521)) (node (lf 2089087) (lf 10335617050) (lf 2089087) (lf 2089087))) (node (node (lf 18143619751945) (lf 1035945568885194759) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115288703129) (lf 8043645207327418089526) (lf 106115288703129) (lf 106115288703129)) (node (lf 121510733373595) (lf 16443228222) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211559) (lf 122057602613296) (lf 3211559) (lf 3211559))) (node (node (lf 2886000675) (lf 8412535036313332006936) (lf 2886000675) (lf 2886000675)) (node (lf 869299194305052832) (lf 1144019866924712000) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15504007331) (lf 130851011411976) (lf 15504007331) (lf 15504007331)) (lf 3490145))) (node (node (node (lf 13490069641) (lf 1026915282369413164) (lf 13490069641) (lf 13490069641)) (node (lf 3020201997) (lf 9371765739143089799212) (lf 3020201997) (lf 3020201997)) (node (lf 110514207752328) (lf 1144034160575987788) (lf 110514207752328) (lf 110514207752328)) (node (lf 2007219) (lf 7010483406417541988374) (lf 2007219) (lf 2007219))) (node (node (lf 10403111059) (lf 963880280480464968) (lf 10403111059) (lf 10403111059)) (node (lf 169328347856932) (lf 864790091615698996) (lf 169328347856932) (lf 169328347856932)) (node (lf 14295916739) (lf 8486529217773582450784) (lf 14295916739) (lf 14295916739)) (node (lf 3227907) (lf 108862389141536) (lf 3227907) (lf 3227907))) (node (node (lf 720660063086346376) (lf 1144034161180262490) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 104466222563498) (lf 1116992771199696950) (lf 104466222563498) (lf 104466222563498)) (node (lf 53332690001951) (lf 828743704423596040) (lf 53332690001951) (lf 53332690001951)) (node (lf 3522869) (lf 13960151120) (lf 3522869) (lf 3522869))) (node (node (lf 29140078338053) (lf 7896107267041817853976) (lf 29140078338053) (lf 29140078338053)) (node (lf 15235375299) (lf 1008911876761583680) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616135) (lf 828750301761896460) (lf 61029942616135) (lf 61029942616135)) (lf 3309935))))) (node (node (node (node (node (lf 548869) (lf 3424627) (lf 548869) (lf 548869)) (node (lf 11611185315) (lf 900803495471939608) (lf 11611185315) (lf 11611185315)) (node (lf 55531042054213) (lf 9150611986836148224064) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808136231) (lf 90169349013516) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 221195) (lf 819754091852234763) (lf 221195) (lf 221195)) (node (lf 846773498580123812) (lf 8265006130714777223212) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 58829979623499) (lf 1035953265466703948) (lf 58829979623499) (lf 58829979623499)) (node (lf 1859763) (lf 90170020102166) (lf 1859763) (lf 1859763))) (node (node (lf 7748434236364146507923) (lf 1026930675263766600) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 7896107282434980642868) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698569923) (lf 1117015860944126048) (lf 14698569923) (lf 14698569923)) (node (lf 3457285) (lf 936836690403262496) (lf 3457285) (lf 3457285))) (node (node (lf 1269787) (lf 123154362876000) (lf 1269787) (lf 1269787)) (node (lf 1581245) (lf 954863183674900534) (lf 1581245) (lf 1581245)) (node (lf 69825364451407) (lf 828744803935240200) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522871) (lf 130854232637544) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597579) (lf 3441023) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 9371900836136794882072) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 8412670170690432434248) (lf 1630279) (lf 1630279)) (node (lf 57731273498697) (lf 909804097522712588) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 139271) (lf 98965107064884) (lf 139271) (lf 139271)) (node (lf 11745452199) (lf 1008900880974053420) (lf 11745452199) (lf 11745452199)) (node (lf 5436465223) (lf 8412724220483030745172) (lf 5436465223) (lf 5436465223)) (node (lf 7986798647) (lf 855766399552307222) (lf 7986798647) (lf 7986798647))) (node (node (lf 810731505810817156) (lf 125351037075467) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11437512780695877238806) (lf 1144013269854945332) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232641470535) (lf 1103472078054785036) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260687) (lf 101166210678822) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 126450951569419) (lf 2080595991) (lf 2080595991)) (node (lf 12953575599) (lf 9371954895824997842998) (lf 12953575599) (lf 12953575599)) (node (lf 1144037465621446862) (lf 6493992579054663139336) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3293511) (lf 111063962566726) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221568645) (lf 954846692946640920) (lf 13221568645) (lf 13221568645)) (node (lf 11879637157) (lf 8486529178191163850776) (lf 11879637157) (lf 11879637157)) (node (lf 127008023044291) (lf 8486511190180933402696) (lf 127008023044291) (lf 127008023044291)) (node (lf 630829) (lf 720657311219318804) (lf 630829) (lf 630829))) (node (node (lf 1140957193) (lf 1026920779927552054) (lf 1140957193) (lf 1140957193)) (node (lf 1450159) (lf 8412697176895033917484) (lf 1450159) (lf 1450159)) (node (lf 16040714439) (lf 8412724221582542372950) (lf 16040714439) (lf 16040714439)) (node (lf 25233924214) (lf 7305631313796454940698) (lf 25233924214) (lf 25233924214))) (node (node (lf 118209782161559) (lf 116555346771979) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288719541) (lf 8412724202890844700724) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108007568553853078) (lf 16442982432) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3293467) (lf 108863060230186) (lf 3293467) (lf 3293467))) (node (node (lf 106113677861009) (lf 774702705905336344) (lf 106113677861009) (lf 106113677861009)) (node (lf 175926222913568) (lf 8486403099391829803072) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709957996704) (lf 7453367386077380771848) (lf 123709957996704) (lf 123709957996704)) (node (lf 3391835) (lf 999910174930747466) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122313) (lf 900814492534374444) (lf 1122313) (lf 1122313)) (node (lf 10994466657705893576714) (lf 8412526040109193527340) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 57729259970569) (lf 1144030862041055308) (lf 57729259970569) (lf 57729259970569)) (node (lf 1949872) (lf 7674728321559367811092) (lf 1949872) (lf 1949872))) (node (node (lf 11879587985) (lf 1008911878707740736) (lf 11879587985) (lf 11879587985)) (node (lf 3691405347) (lf 7822239241346715402292) (lf 3691405347) (lf 3691405347)) (node (lf 15101206673) (lf 1008926170412744794) (lf 15101206673) (lf 15101206673)) (node (lf 140204310388959) (lf 792721502327144480) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 88520954929301) (lf 1117010364392734806) (lf 88520954929301) (lf 88520954929301)) (node (lf 16711688377) (lf 8265042165009354391606) (lf 16711688377) (lf 16711688377)) (node (lf 990912328639266970) (lf 16443326538) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244331) (lf 104465953521726) (lf 3244331) (lf 3244331))) (node (node (lf 12013838499) (lf 7822284261949826400280) (lf 12013838499) (lf 12013838499)) (node (lf 5033746499) (lf 8043744292016778559552) (lf 5033746499) (lf 5033746499)) (node (lf 7047258181) (lf 7453151215494289850380) (lf 7047258181) (lf 7047258181)) (lf 3178857)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 1026904284635693080) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907571876035) (lf 1116998268758081600) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143526567) (lf 7453250294686092181516) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1269899) (lf 900818886352863243) (lf 1269899) (lf 1269899)) (node (lf 846773498580074636) (lf 9150449846254446313516) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 119860392116362) (lf 126450951569484) (lf 119860392116362) (lf 119860392116362)) (node (lf 2007269) (lf 91269531746326) (lf 2007269) (lf 2007269))) (node (node (lf 3556974613) (lf 1117002668079775816) (lf 3556974613) (lf 3556974613)) (node (lf 9002857885867424759972) (lf 8486403092794760036404) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 186922681647124) (lf 9150621013826612281444) (lf 186922681647124) (lf 186922681647124)) (node (lf 3178761) (lf 93469494558756) (lf 3178761) (lf 3178761))) (node (node (lf 2214813717) (lf 1144037459715145824) (lf 2214813717) (lf 2214813717)) (node (lf 12953559213) (lf 8486466144289054965814) (lf 12953559213) (lf 12953559213)) (node (lf 105785658228184424395685918) (lf 675614717875765256) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3309887) (lf 122058542137406) (lf 3309887) (lf 3309887)))) (node (node (node (lf 7158066364012550996100) (lf 83571943604235) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 8486466127796380549144) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687883331) (lf 9371900862525073948744) (lf 56630687883331) (lf 56630687883331)) (node (lf 1621353597059760200) (lf 828744804740546580) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 81605370723245044590002182) (lf 1144013270459334708) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 1116987273641558060) (lf 16040452263) (lf 16040452263)) (node (lf 6375989323) (lf 9150611997831264501844) (lf 6375989323) (lf 6375989323)) (node (lf 16712130775) (lf 8191246163922941165590) (lf 16712130775) (lf 16712130775))) (node (node (lf 954862087049461892) (lf 9329000524) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015777091735) (lf 8486457135990288580660) (lf 105015777091735) (lf 105015777091735)) (node (lf 12618104422856248672326) (lf 1103472078591655956) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3211543) (lf 7453376409769309945894) (lf 3211543) (lf 3211543))) (node (node (lf 6375596055) (lf 136347495776267) (lf 6375596055) (lf 6375596055)) (node (lf 140200686117039) (lf 1035927976967716918) (lf 140200686117039) (lf 140200686117039)) (node (lf 193520556818512) (lf 91268592222216) (lf 193520556818512) (lf 193520556818512)) (node (lf 3342673) (lf 114362497499206) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074183301) (lf 1008889888475185176) (lf 11074183301) (lf 11074183301)) (node (lf 12416508041) (lf 1035911484293300248) (lf 12416508041) (lf 12416508041)) (node (lf 8486466154191170060422) (lf 1026930673317609544) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 69826438291535) (lf 90169885884436) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3288473609) (lf 100062672109579) (lf 3288473609) (lf 3288473609)) (node (lf 1450157) (lf 8412724198492798189612) (lf 1450157) (lf 1450157)) (node (lf 53331750412361) (lf 8486529212276024311894) (lf 53331750412361) (lf 53331750412361)) (node (lf 136905708437688) (lf 101165405372442) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 7896026202252887867526) (lf 1144030862041055243) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953526455) (lf 9150611980239078457396) (lf 12953526455) (lf 12953526455)) (node (lf 1558297154224275530) (lf 1103492970386636836) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3490077) (lf 12349472816) (lf 3490077) (lf 3490077))) (node (node (lf 105563922038928) (lf 8264952076524132401176) (lf 105563922038928) (lf 105563922038928)) (node (lf 106115691389105) (lf 954868679756578880) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181475939) (lf 7674755336560062316552) (lf 7181475939) (lf 7181475939)) (node (lf 3244383) (lf 14899019870) (lf 3244383) (lf 3244383)))) (node (node (node (lf 9740205138888510980100) (lf 94567328743468) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1417261) (lf 819749695282135084) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 117654858416204) (lf 114912455614661) (lf 114912455614661)) (node (lf 974931) (lf 108861583835156) (lf 974931) (lf 974931))) (node (node (lf 1543675923) (lf 105560230330379) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 819754095341912116) (lf 12148170899) (lf 12148170899)) (node (lf 6107603027) (lf 9150612001129799385178) (lf 6107603027) (lf 6107603027)) (node (lf 140204243271902) (lf 12349341728) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 101715631349911) (lf 1026940568519524363) (lf 101715631349911) (lf 101715631349911)) (node (lf 12819341483) (lf 9150485880549023481910) (lf 12819341483) (lf 12819341483)) (node (lf 123160135155924) (lf 6051162634893771505672) (lf 123160135155924) (lf 123160135155924)) (node (lf 3309873) (lf 936857586492899398) (lf 3309873) (lf 3309873))) (node (node (lf 15235080355) (lf 8412580072309605793816) (lf 15235080355) (lf 15235080355)) (node (lf 13624713411) (lf 8265123235300205346880) (lf 13624713411) (lf 13624713411)) (node (lf 13134550210374361710628) (lf 6272568601973985820684) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3441003)))) (node (node (node (node (lf 1335429) (lf 3506553) (lf 1335429) (lf 1335429)) (node (lf 12148056197) (lf 1143997876692156440) (lf 12148056197) (lf 12148056197)) (node (lf 125907571875973) (lf 981894675969966152) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143297191) (lf 792710507210866700) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3020038157) (lf 963869285364187188) (lf 3020038157) (lf 3020038157)) (node (lf 3154468903) (lf 8043681230626878980140) (lf 3154468903) (lf 3154468903)) (node (lf 44535388921869) (lf 1144050653250650188) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523817079) (lf 882806692101259286) (lf 8523817079) (lf 8523817079))) (node (node (lf 46732801122309) (lf 116557292929100) (lf 46732801122309) (lf 46732801122309)) (node (lf 9002857885867424645268) (lf 954862082686812212) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 117112149942421) (lf 9372063007504822370404) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293449) (lf 12349374500) (lf 3293449) (lf 3293449))) (node (node (lf 1279039888104259596) (lf 125351439925255) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 35738356211743) (lf 8265123229802647207990) (lf 35738356211743) (lf 35738356211743)) (node (lf 123710025162959) (lf 693629116385280008) (lf 123710025162959) (lf 123710025162959)) (node (lf 3440961) (lf 909834883848290372) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483101701) (lf 136348502523915) (lf 2483101701) (lf 2483101701)) (node (lf 12282290339) (lf 8412697165899917639704) (lf 12282290339) (lf 12282290339)) (node (lf 98531217821735768226848774) (lf 8486466154184659615816) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076801099) (lf 828747003763834900) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1695889) (lf 100064618446902) (lf 1695889) (lf 1695889)) (node (lf 35737416605713) (lf 8412670155297269645356) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027448523) (lf 1117009263874359380) (lf 14027448523) (lf 14027448523)) (node (lf 17114783927) (lf 909809595080851478) (lf 17114783927) (lf 17114783927))) (node (node (lf 47830836387863) (lf 139646433067015) (lf 47830836387863) (lf 47830836387863)) (node (lf 100617327796375) (lf 8043744285419708792884) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976631495) (lf 1103490770289606676) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326231) (lf 8781559997477323096102) (lf 3326231) (lf 3326231))) (node (node (lf 6509830175) (lf 6641602569237720039448) (lf 6509830175) (lf 6509830175)) (node (lf 140200551833775) (lf 1144014369366818870) (lf 140200551833775) (lf 140200551833775)) (node (lf 193520556703776) (lf 882806691161735176) (lf 193520556703776) (lf 193520556703776)) (node (lf 3490133) (lf 999907975907491910) (lf 3490133) (lf 3490133)))) (node (node (node (lf 73735) (lf 1035911486239457304) (lf 73735) (lf 73735)) (node (lf 12416589961) (lf 6715425585324827770924) (lf 12416589961) (lf 12416589961)) (node (lf 44535120453701) (lf 1117002666804592712) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911055) (lf 96766955749396) (lf 16040911055) (lf 16040911055))) (node (node (lf 5436219409) (lf 1144014369970962486) (lf 5436219409) (lf 5436219409)) (node (lf 12953460881) (lf 8486529189186280128556) (lf 12953460881) (lf 12953460881)) (node (lf 12396576851988690042896) (lf 1035945569153761366) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007229) (lf 108861986488346) (lf 2007229) (lf 2007229))) (node (node (lf 18143619768341) (lf 1026938369496236039) (lf 18143619768341) (lf 18143619768341)) (node (lf 16711622839) (lf 1116991671688314932) (lf 16711622839) (lf 16711622839)) (node (lf 12765570287405265141786) (lf 16443113520) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195173) (lf 107763951239216) (lf 3195173) (lf 3195173))) (node (node (lf 1008911880453030032) (lf 9150395792063801491480) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 106115288670369) (lf 1035933474257207360) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789635) (lf 8191291192222633558024) (lf 15369789635) (lf 15369789635)) (lf 3375457))) (node (node (node (lf 10268778629) (lf 1026915279751708679) (lf 10268778629) (lf 10268778629)) (node (lf 26941055082509) (lf 8412535047308448284716) (lf 26941055082509) (lf 26941055082509)) (node (lf 114362699792580) (lf 1026940568519524428) (lf 114362699792580) (lf 114362699792580)) (node (lf 2023669) (lf 122055723565076) (lf 2023669) (lf 2023669))) (node (node (lf 10403094675) (lf 1144019866924613643) (lf 10403094675) (lf 10403094675)) (node (lf 1466531) (lf 8043645206227906461748) (lf 1466531) (lf 1466531)) (node (lf 6107586627) (lf 1117012562409242714) (lf 6107586627) (lf 6107586627)) (node (lf 3162371) (lf 107762877497376) (lf 3162371) (lf 3162371))) (node (node (lf 101715094446217) (lf 119856096428122) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819259563) (lf 1008906378532192310) (lf 12819259563) (lf 12819259563)) (node (lf 69825498701915) (lf 8190984947447971807240) (lf 69825498701915) (lf 69825498701915)) (node (lf 3424565) (lf 1071965575314260038) (lf 3424565) (lf 3424565))) (node (node (lf 1351717) (lf 9371810764144247308312) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 9150566950839874437184) (lf 14161600707) (lf 14161600707)) (node (lf 1099004218327990436) (lf 7305604284502109274124) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3162479)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 8412670144302153367576) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026930679425286276) (lf 109958276939848) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1071983720075411622) (lf 104463000387596) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 774698310208405636) (lf 1026919677798285319) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449600047) (lf 9371846803936382615596) (lf 7449600047) (lf 7449600047)) (node (lf 44535388872717) (lf 9371909876321398472788) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523800679) (lf 101165136936982) (lf 8523800679) (lf 8523800679))) (node (node (lf 99516071190661) (lf 123154362794060) (lf 99516071190661) (lf 99516071190661)) (node (lf 34638307581975) (lf 1026919677798481972) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098995421161226388) (lf 1144050653250650218) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3244301) (lf 855785095410728998) (lf 3244301) (lf 3244301))) (node (node (lf 156132798791692) (lf 1117018060974129252) (lf 156132798791692) (lf 156132798791692)) (node (lf 11732417495893667069982) (lf 9371927874227233570870) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 140202699579599) (lf 7674566185375712411656) (lf 140202699579599) (lf 140202699579599)) (node (lf 3227973) (lf 13154189380) (lf 3227973) (lf 3227973)))) (node (node (node (lf 78582687194285503361908741) (lf 819738704125280280) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 15503646887) (lf 8486511163792654336024) (lf 15503646887) (lf 15503646887)) (node (lf 118211393167559) (lf 8486484168583169130568) (lf 118211393167559) (lf 118211393167559)) (node (lf 876621) (lf 828750302298767380) (lf 876621) (lf 876621))) (node (node (lf 1695879) (lf 1008906381149601846) (lf 1695879) (lf 1695879)) (node (lf 1369129474381430800) (lf 8412679162496524402732) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 13893198023) (lf 8486484176279750525014) (lf 13893198023) (lf 13893198023)) (node (lf 9372063017957162926262) (lf 130851950936086) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 84023517438318590189256710) (lf 1008922873824018516) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651925142) (lf 8412697181293080428596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553951430) (lf 1103512760522489876) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3522841) (lf 792726999885283370) (lf 3522841) (lf 3522841))) (node (node (lf 35736342700049) (lf 7822194189957278826520) (lf 35736342700049) (lf 35736342700049)) (node (lf 175926223028272) (lf 7896107289032050409536) (lf 175926223028272) (lf 175926223028272)) (node (lf 123709890896033) (lf 999900281473581064) (lf 123709890896033) (lf 123709890896033)) (node (lf 3424599) (lf 936859780147445834) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1122439) (lf 1143997876691730443) (lf 1122439) (lf 1122439)) (node (lf 101166211170440) (lf 7822230229749414133804) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535120453641) (lf 1026937269984591948) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203773452495) (lf 101165002719252) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14026940557) (lf 105558217064459) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 1035922479409578028) (lf 1466419) (lf 1466419)) (node (lf 15101206735) (lf 1144031961552863318) (lf 15101206735) (lf 15101206735)) (node (lf 69826438225983) (lf 828752502127362080) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1261025489527685140) (lf 1035945571099918422) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12416622745) (lf 8412580088802280210486) (lf 12416622745) (lf 12416622745)) (node (lf 122610245066907) (lf 1103503967247908926) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227943) (lf 11812012080) (lf 3227943) (lf 3227943))) (node (node (lf 3422871587) (lf 8486322012608304431128) (lf 3422871587) (lf 3422871587)) (node (lf 869299194036617376) (lf 8412670166292385923136) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1035953273856082082) (lf 999873891047030792) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3514795))) (node (node (node (lf 13490135177) (lf 1035922481355735084) (lf 13490135177) (lf 13490135177)) (node (lf 97318390292645) (lf 864785691555921964) (lf 97318390292645) (lf 97318390292645)) (node (lf 114362699792520) (lf 1026943867054456908) (lf 114362699792520) (lf 114362699792520)) (node (lf 2023651) (lf 87970996813846) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 981894679258415176) (lf 12013723795) (lf 12013723795)) (node (lf 169328347856916) (lf 9150449850652492824628) (lf 169328347856916) (lf 169328347856916)) (node (lf 14295916691) (lf 1026943867457142880) (lf 14295916691) (lf 14295916691)) (node (lf 3252619) (lf 891800694129475616) (lf 3252619) (lf 3252619))) (node (node (lf 828750302635278484) (lf 1144034160575987723) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 104466222563482) (lf 1144014369366573110) (lf 104466222563482) (lf 104466222563482)) (node (lf 69825498701903) (lf 7453151213295266594824) (lf 69825498701903) (lf 69825498701903)) (node (lf 3359031) (lf 114361558171728) (lf 3359031) (lf 3359031))) (node (node (lf 55528894341157) (lf 8043681219631762702360) (lf 55528894341157) (lf 55528894341157)) (node (lf 8338874188302428700867) (lf 9150593972437638709312) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029942616103) (lf 7305631306099873546252) (lf 61029942616103) (lf 61029942616103)) (lf 3342703))))))
set_option maxRecDepth 524288 in
private def p30833 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x194229478b8e621e2a899c5a50b4e14042b3478f8fa61e3a898c6d907b11d0640d8740a25f00ac211512d80c60ccc0a5512b8286041a894c4430a8912260238488a24f0aac330512581ae42d2117c05b045d1c9e25d866a815f1c9c057512381d6448625d80c2a23f138433650798f421c3a390c0af20f21c8288ec2c70185446e0e785c28e270d5419e42c18e26202c3b682c0998333e4673857b198142be85780aea1330a5c84c448d81261232858c0e701851e8e02b80af0e42206c387806f000a426a16ac2d501851c9605790b1027d001e05787210e4a206c405870f0f46001c21944918126124288cc4bb0cc9445e265866c800f001c0375115897616a23b1c31f0ec50ce619c8260a2270b5433650bf819e12c430090be8e571cac0575111815e1c8440d870f00dd443e02b815b027d42fe2308057217d443639080aea137426c117510b82ea04a2882d105015d44263248666900b207c4028674a20f015c883407380ae01ca883c03700d942960ad80cd05221d8a3b5c3bd057d1d8e02b876b0fa61d8c116800b000a42923b5c0570e2e1cd43b550afa15e08ca882c7270f1b1fec3c64723801e02bc39186faa2070a94330479f90161e7a868c0f521a144061528664a1ff43dc1e350fd81e204f287dc4f10ae6154287cc5731a05099e0448266a1ef20443cb50f5a1e627540888b30a1e7043c08a8a22a1e313bc84b47098e121eda877d0270b6143b634b86c48f8f207c3e3481190262042394c729015d43ae3e187df10551ece40f87b2a1d3055c17f50e781be19b2872c2ab0ccd438e1a783d8a1c3420417e50df8d4215ec37250dd85b20f7286dc2d907b1208641188212109436625e80c2a1af0acc13050d589921692381c0d90e05434603090d0a1a70acc33350d1865e052a3afc80b0ebd433e4058712a193016c86447f980b202bc85881408dff1d7c37f87f90ca5433617e90cba1021b120b9c04302e5432601a806ca18f420c36250c581a642d2861c29521691d9640e8764a15f42bc3af50b780b642da856c08d01be027a3adc0cb04ee0aea381c08d0082027a37cc75b0ec61be4381870f0f4e42b2860c725015d42fe05787210e4a1be437f870f0f4642b6856806ea17b02bc21a872510161e8a85dc7630fa61e9a85cc76f057542de0ee822e88730f9c2968438a16b02bc39086f90ed20aea3b5c06d000604f238ec71d103a1daa859c093096e030a398c80b0e6142c639890af90161c923b7c7030edd42b600384348e5b206c39647458ff61d12850d0a10eb542ae0d3813ca1530ab41a050a790361d6a3d0c81b0f411c8e40e87228ec303d40a547338e661fec3b050a5827a01b4851c72d2143206c387509f85b20f8284ec7030ec51fb640f87eca1371d8c05787030e5142660ee822c85730ae4057876910361c827f4cfe50d851e1e34b8fe88e17195437846cf8e161e1a0f7c6910d9d07b60f681ef0d15425e28790958f6e1b1c384c709102d424e34b90850e1b1c34410509185b219b2847c07b030542360dd85b0a117051c1a050898d3218a43615087821205f2842c6970dc9420e17f9081901e1dd640f8774a0ff203c36350718d2641c283ec4e501851c1640887050f2e0efa386c70d101a1b1a83dc2b3077d41e637c87ab09ad41de07481d4a0eb13b428750738d4a10b4297507185d20c42837c6b1207d1b3634686cca0db1af481f506b8ce60bfa834c6970d8d419e0f4802ea0cb16c427687db0f6a143a831c7dd0e121e641e050618d461b9282fc1c1078141763c9877f90461dfa1b1c68d05d60d8c188505b8f66207c3ec5059837a0f02829c38920a51dde3bb83c10e0a1e5a82bc82110461dca82ac4cb0cc9414e1af904ca0a30b8417f504f80fe11fa826c69105d6048c188504b82720c92824c6af208f1a341b386ce900f201c33a50458e9a1ed640987b48f8b1f144118748a0871aac378473d8e121cf2820c8230f8940fe34686caa07b04e4756503b8e0a1e0c19247bb90461eea81cc37f07020bdc1365037a0621a2a81ac74d2067204c3bb42c985ba0b240615031805200ac2ef502f83e60aac136502d8d5204e429842a7854e09b2815c67f0cf21b2a814c5af204f204440987da8be71a3c2f950258d460e64191502389da1432810c015005610720f3c1e703ca0e0a80fc37f070602440f282a904d940761d4837ea0370c1407c8126a033024c25f83f50921405e349835b071a0c3a80ac167202703d409350119baa11746e6500f85761d6c40d8768a01b0e2c1c1478990361e22805c38f0db5402605b81d082e7017c07081730101401e3d290058ff61cca801c38905d60c3a800c0bb017e00ba0f4c1e703d21a2a7ffc065097e112a7fec6650cda0a947fdc4c901853fe633f86850a851b4635686d09fef15dc2d94ff581660752369c68d0da5151e34686ab0d9d15062a386810a813fce2df86da9fe316e436d4fef8d2608642fc4fed8a86150435c8fea8447024c1f782229fd712e4032846f07da11323f1c05f097211cc226448980be039423a8080844712dc244420f8446083c01744e3903e1f8a26dc4db09c6030a7f4c6c51fcf1b8c7f2c80d1fc7208c4104fe18d361b1a7efc10503193f7634e86c69fb713f427f802e9fb31b1c33882fc9faf07ac15382449fab15cc278854e9fa71344235c42d08d5) (ReplayFast.packedGroup 6 0x208440652298a0614ec1fc868a9d6301847585227a442030c04783829bc7125c2498de29d67466c7ee4eb180ca1502746c4c70ddd0ca67588eb30bfe3a32190c3210ce20ca2912c4651d51488e05a81cea443024415480c28e231bec388472580b21c92133c053005d076e0ed827504cd487e2ed921d8d761a2a90dc4b30bfa10d290cc0fd02a5485e2628450a3e712fc8f9521581ba027a909d0330f2d48461d282f106f9483e3d88fe30dc1481e2769206a41b15ec86f920b8b6248263ee882aa40f437c28787b5104d481616583e0a4070d9c369520184220c3a8ffc56d0db547f62b6851aa3f71ac436651f98d2e43c2098c5010ac504ae0988015025547de34285f2a3eb0aa41dc51f387ea1132212c68d2345106e20d8019084947c634686daa3df0fbc20e51eda07e47ae33f85f4a3d31df417e51e78d0e17da8f2d02b0be5478e2b584fb0a39478617583828aaf16142ab51df89da1ecc28651dd843e0c528edc14723b31af42a451d78d7a0cfa8eac2d90ccd474e16c83dea3a3104c8e7c4f90a3d47362bd85b0a397104c29151c989c217228e3c2e107320c921f8c6850bea17cc02983f1083947162b691c389f214728e0c38d0db546fe35e8147067d46f61c9837ea377175c2f951b98d7a051c2a151b7a04e1b1a8dac4130be546ce2bb8552a36301fc24051af8fb21f6c3d988110a1e19bc36351ada3520bfa8d5c5d90bae00ba8d4c6710d8d469e27d8560a34b1a3c36d42d5858a0b528d1c38b0db5468632e80c2a33f1a6c8cec6c7233743dc1e05199822a06724d3c393078124ae4d3863f1255465e16983dca32b0b4c3355193855646460f2826ca31f0b2c1ec518da30a1d328c5c087010a46260de819aa30f43ec3e4918590221b1a8c1c4bb09ce030a8c0c4ef0aa945fe04680db018545f602680a0a25b03a4896517b87ce11848bcc43520f341e4037512181d244828bbc039019e119c03751759eb23d5e22d8f56a2e701040505171803a06328b7c5010ac1157e2af8fdea2db05ac0a5516b86aa054a7dec1ad063e04f27d4c5010ad216442b04fa58c0a2012253c4a7095212c47d244a79f7a129c7d446138c1a184c34551698bbe1a2a8b3c0e7039d45961fc83f70d154286230860100e242841174807900e08ba8b1c8230839458625c844ca2bf13e428d515d8b3642ee32d86ee846342ec118515b85d20c3a8acc4c508a5455e2de81d687a70f4c36d51558d6a166437950b7809e03d4185816b024d1bfe37f90b6a2a7018406151238546448a8a8c0530839432603090c8806300c40384ffb85623fea85dd0bb086d453e25c844aa29b0bf43ba8795077d08d63998234a29704fc007d005001d452625c84e8a28f037c050514587da10728a1c02d083d403e14885ff201e08ba8a0c029044944fe3768666a27b0fb4229513b83d2089289cd0cf00dd44de26383ed089944d6380877289b31f7c26c512d8b7a0752142c2851fe6075a887c4b908a50a1602580db050a027a886c6ed05620ee285fc02901fe0c4411250b98562030a857d0b90e2d429607481d0a1371e6c1e0482387e60fc4345481f8d6a1664377481d8efe1dca40dc7dd0b5d204e07484e8901713bc201850c8ecf1d9c3af909886870d3c0eb433b86761a0c1a148098466201e85d84348b0f06c42c3480380b6426a400c05b215d1ffe14890be8df3017437c476b85261daa21cc4af08711ff60d0910e8ff70684852406f80ae01ba036c05700d901c602b8070845b016c116409b810a026a0c4c087031110d602e843488670174219443780ba10da118c05b046108d602d82348467016c119414180b2050209fc059027d04f602c813c8d971a3436547f782de44b23f8c813100d1efe40987be8f07204c3c1473b90261cea3a5c81f0e951bf640586fc8eb3202c3ac47df9036443237bc81b0ded1e7640d87f68f371e743cd477d8f3a1df23a8c79d0ea11cfe3ce873e8fbb1f7c3ee47cb8fbe1f2a3e1c7df0f851ede3ef87b68e9f1f7c3a7403f900200fa3f5c8010fe11f9640087e48f5320043d4470190461c023c8c7910ffd1fa63c887ea8fab1e443ea47af8f221eba3e9c7d30ff91f463e987e88eaf1fec3e847538ff61d4a37dc81d0df51c1e40e87568ceb202433a4701900619d201fc707007d003e380800e8dfb1bf400746fb8df6003a37bc6f7001d426602d9098a15703c402c90aaa20b0c2c0278175024d07be35781eea09b0e24826502f812240ba153c091054d1b4634686d0a037013c80d40a5811a02922fac68f0be90c4e3498312862b1a4c18a448b8126122a247c093091d0916031824484db0244136451d8d221472226c06508990546030815082a701840a9408180be0202050c08d0141027e046809e81470234051414f80c2053a0a6c061029917e634785f88bef1a3c2fb45238d22148a28fc6910a3d146e348851a8a431a4429043118d260c4218bc693062d0c3e349830e9fbf023c7ef418d811e0632227c065089d114603284508897019422550d182d6434287ec6ad207d400e34990029fff0fd47ff4fd780c63f5a864c2b121b11d8603081670ec11fe607a814b80c2052a3d5c0cf21911b2e35786ca857b0a4c06982bc835306a402d831f21f90af61de82bc89b31eac26c4587a20a1fe40a085870e6a1e3c1d151058b0a160c88283a288a7)) (q (ReplayFast.packedGroup 6 0x18c798806d0e1e429c3318fb50bfe1eb26eec0651f6136ce032932e9b5306b43b140c9a612188c032805f01923734215805f08aa34846ea84571b9221fe439887e90432084876487f8b921b6c184c175003a004418481268857017c6de40c980be36f4984862301924b920fcc06326390326032805f1b9a4cec02f8455267235d40108011083e376c2dc933d06120e2c031805f1b5e01946e686010b7a3684064808500c236340d0842b262a198c30f8ddd04a221fc452829d096636a40fc88028857018c02f8daf00ca373430080c9010a01846c681a1017a007c148842b04e609b46d9442b80aa21fc85a930108554cf602f8d210db54ce6059801101414c8e02f8d20a62b017c6da530d80420044348868f084121ce01080110a321072215c42b10e54b1635b92c4a6134c549869309264638fc4c5805f267226143148ddaa67302fc98b92e52596169a984d31500be4c2499c933b9b9211646ed533988aa0084008841ca6134c8c71f898b262a116c230893f26121b2299bc46108b63e7a99acf9308ce3eca98ad3231c7e262c0328fb3262a18a44c25333901e4cc63ba9050a65f3ebc2348fb2a613203c3d985148c47188c984932aa65b117c73a532b80be36020f0c1e103be1c02994c70110194c9e38486c2a64b260c31e8986a64716ac97d5313803a00448e08126a5f74c4c97d8455017e02cc02f84e91ba94c862ea85f4a63f1a1433f8544a63b017c12e531b837a23c298cc29b0ec54c5e35c92e6a62b02fc0328fb12596169c35c92e0a6274bec9868455017e02cc03284e91f5d4c461af812ea61f05d496f530d88aa118405f80b325f613a47e5530b8c464c262308e78a60f1dd4181462380ca39ba30fc6230cfe187a763c0651bfd3a5e74b815b1dd137fe7b884611f0537de6fb8ec7032637fa6fbc195031e37da982c6730ce214ba981c15b1c654c0635c92bca5ff1a5c37052fba5fe11a497d80651f654bfe97d92fd80be01946e652fb88be117402f8ddaa5971acc96552f9a1de1b2297ac0bd25e94bde35a92e6a5eb0f241dc52f382ae16c28bcd05b0a290016006800522f14bc60898514a5df0194030845f1d5a056c77e5107a20e1c3c11587dea5db0dac369514d85c2453291ec06500be37743038dcc9c7f48f471f903ea5c302fc03280610b4e4b842d252eb87260d12974c06300c2017c6d78e8f02b63b8a973c06500c213e42a24e3f817e1abc71f523da47a0d9c0318f3900c23aec972923d017a02cc97381d71e12056c1ab883f063e3e3c97183b8a5cf0dac91e52e580be3762971c6ab207d48f691e8f80a5c314042a2523d817e1b3491e8e3f8d56169a6c3c1571b0d38be71f815b02ba38ba71fce3f02b239ea96fc0b303a14b760328f72a5b71b9496cc81b10554b5e1cc906125ab0efc969c79b10594b463ba82fea59f07dc159825ca59b240c42181c111b54b2e03280630caa188a964c3a9252f0e1c1ee47c58f8a4a5a963c7dd0b694b16031806107664b0e1788344a583018c03082e906814afe1b58546a57b019403192bb8baa188295cc06300c20eb419d52b7822641d295ac6bd22c91be637c822e83eb1a1434481f4a56709b4958c2f122730e2c1bf47ad83b20a7411744d589aa44e43d640418082036404052af80320084013802d1fb6147a956c4c708994aae1f78490a5531adc37852a7834e03c40a0472980b206bc394409f81b6027a952c3fd0d154a8e028847f083d1bfe30386390dfd4a868cd86c8a53f490c34552738782143c3da8796a487130c1fe848a866b166440f9155238a490c93985c10ec20cd427c86910a7e146c7f5860d0d154a761c3837ea4230e1c908529ba536043c08a8a1ea53727440888b2ca533018402f81cb02f94a5e423811510751f16088810f1125066e3e2819aa50702649415295870e1b6a949c65525231acc377528f8d321b0a946c4f925171af4345510f88fa443c24052598d7a150a337c66f0ce24962944c6b7075a1bca943c5d50be547be2fa85f300a647ba942c6bd0a7d105e177811d0629103e2078417005d4a0e0cf90450a2544be00a912ea5030e641e0527f811a024410f828ca4fb084418b527b882611f293cc07f04c549de3dd8530a4eb044483a470b8d661c2a939c4f90b321ad42a1527183960f8233ac6750f6e1432928c64724a138de10c85f49bc338fc71b81911bc1496e2b4925aa4df499c437526d822649ae17f877d10321b1a934d1af0b61499e31f8880a4cb0854144526385c2043c17f51298d7244a2930c2e1021e0bfc3be88191fb9497e34891fea4bb15a436d525b8126023c2ca8564a4a31904497489589de143a424c093011e15ac928483d912a20f408a8848912b04440878894a0971aa482552598a1e495e17f92558efa1ee2929c08d01220a2a928c4fb0acd493e0468091051949361b5923ca4930e3c924524b86d248f28bdc033095a45ea924c08d01220b2c145503ba076209a923c69d064a491636386cf1031470634991c0a48716642e152418aee154291fc7f1104d48161c79204a47b1abc366523b8326380291cc1bd1ddd48de35a86f284fb013404f41f38eea09f418141f183e207cc34552358fb216c237bc05b03b21bda919c08b095e1f7a918c29b03624302917c4c708a148b61e08fd98f2a1e5c3ba88111fb148ae02280809043) (ReplayFast.packedGroup 6 0x13c42ab476b81a61daa21cc05d087137fe8e28dfe866b1ad419a530d8732418280ec38720394a661759298a4ff0e4493f52678c8e499a985c049228d4c2626482ab01854c06341837c8e131c247f052fd85e20cf297dd2850ec1411e3569046a5eb1a0481f52ef875a4aa294cc38906f948f635a86f0a4770dfc1c2838b205d48ce00a802b083d481e1eb81d4a2eb033c00251738d120d028b8c2eb07120dfa37cc0df0145001600286f8a2db132437685a49f0f1ad4280859d0a7d04c62ce81309e87013c0974ec99ef63e1c31c8f428b1f163c91d8ec8a21b15b428e510b8d4a1a6c3508d1ca02303ac07385c69fe31af435d844e9fd31aec2ea861a83bb07748084fa1870609fc80f4f9d83ba376a7c4cb0d022a309a0eec1dd265d3d5e08a92069cab076414d822c9c9b03648b94dfb89f6158a6d4c68b104636562ee802e90ff1a5c7f486e0854f0fb48a741eb83d60a9a419c0f5065645b23eac1e304891eae72a8d7d04a639320d5d3290d89032603081ab01921eac2308ebc8f57018402f8d8c8e3f1c7c3ac82048e6f13bc286470d8f661f642db45879eae205a2c1c70d0dc10f2644b842d114903260d583c903564bec0648d9502b2017c08480610b0605f42c38f8908aa116c43f846126723fc4785805f021201840be858f22e2478c1c487c48b1f06540c78dfa8b0f15c42968eb11095160e97d81ab1b2a03240ac85bd1d62160c425852d1f11160e064810925f64a642de8eb1036616ac0d58d9502b2118407787ab00aa3e240d784b10a5a160c6d4883311c61cdc3ea86c90b1a163c40c879b07820f1c1cc839b019e161a7c4c1ab08c23f3a6d4c52d1b5137fe03080650a8202fc6ff4f578fba16da6ffd1e325ee16926d4c36b12cd365602f80c91b2a368499c81951ae936560d583c91b5206ac0648455017e02cc27480ef0166017c00e80110b5616f46ec81af096214b42c187370faa16342a5818d1b2a064c0508d749b53017c3d581ab019202cc0aa81571b4237fc6e484571baa073c08492df0b7e148c6d44dff80be03240ab8da102aa02cc0e8845501921eac02f81571b4234846ff8f5707aa1b6a7abc05f019205540ab8da11e8b02cc0e74ed380c23a6a763c31f11751eae02f8ec71b79160e0d7852d027d06ae0328f711da64bf406480651eae3d640d58ed301924bf476b810908aa01949978f8902b2033c032806300aa3cc42c18fa705221eac1e8870f225a3d147d84f898042004411191e308393d160d792329daf01940308eac83573b4c97e80c900ca06ac7a24da983960d6c3e241ab80ca35947ab81ab07a20f5403280b31fe607440aa91750b07033c032806300c23ab47988f8b052236a20d5cf5700ca018c030805522ea033c6b28ead1e62056407787ab05221c3c39687411f7a3e2c7fa8ff30b7a0dc47d88ed70356021c3ef813f0b0606227abc0650212115405f80b300420044997933509d2107420f85bf0a3a1a1412885f49e8b3e4c2328fae9da73b4c0328efc9e5b06b498c4ed381924ce40ca80651c413aa675889669bff0084008856d0839377618f87fa90e712bc401476384ee026a37fc58d0faa1cda311c7b30a2116b63dc83098efa0c0a064c0c906121154032805f1cba36f47b8887308b63daa064c30908aa008400e8011019215b420e85ad025e0d7c09440c99d5203222d6c06500be3604737845b1cd110ae0de85b681930c24064857100ca0074008842b0ec6188c98783c925fa3ebc77e846525de16b47c9884f0a324c42311c01d0022171c2b6910a8613188c0308dff1bba118475e845501921bfc6ff8ed31d52377422d84611e5a21fc2b88eb11cf23d7c1848ef71fe6056c7854f2d80c63cea6eec0c91da63aa42b880651cde35946ee4ef7896201540d7852d1066000e06782910fbe1c94387800300d93b4e7638dff80be36f46ff8ea988aa02fc05984e89bff032402f8d210ae24cac6eec3090db536ce34285f686130c242e14daf8db60f542e146ff80be1bfc6c086ff26151d8e032932b265a39ba37fc0c90dfe188c03287631bfe15c422a80bf01660c242e184e88ec7019402f86631b9a018c032861f0ae23ac4030805f1b1a36bc91e852d12bd10ae032842b1ee2117c7be43c983ba0f2237fc45500ca1b6c9869323266e3592311c3c903ba36ca1e4c06500be40446ed41dd88be11847e540c988aa188c98480c90792117c22d84610dfe07747e5845508be116c37f887f08c2019436d910d1bfe018c03082511e3a3c2c79d8ebd006e03340ad806d0e1e429c3318fd10c0e1eb237fc8731f3a16e47cc41dd81920f2422f8623261237740ee8f7d061217220eec623261203241e48ddd08b6018c030910d0b861bfc77b8f6b1d523cb47ab80cd02b606843fd82910ec60c647c492f50dda0dc41b78fa11da63d142598607010e077440146ff8c464c2406483c91bba44342e1846100ca018c0308dff1e163cec75e8f5f019a056c0d087fb05221d8c18c8f9125ea1654376836f04463f447a68fc309661bfa886c5bd06123e026eec45508b61b6c43fd30d1ac10f26311930901920f2403284551ee23ebc6b2846510fe3e4a1e4d30901923774032806300c216e42de8f711d5a3cc477e8d65019a056c0d08fb30db64c047ac82910ff61d8c18c8f8b07924434333530180ca094478c803700ca))) (q (q (ReplayFast.packedGroup 6 0x120c9d8d4031a25120e241939da7f23012241c48327f520a6414936d8c7e18f4645482984ca20a28a3c287051619b41099146905320a494f532d8c862bd2414c38b1052120e24182b3231a34da414c1bd07164cb40c38828a65b0e041c1839305e23acc31e8aeca53f18fc31e8bd4a31b07dc1434829a31a1a5c414518d8c7e2c9a414c82927e90ae61fe85de84cb0ae41324f579f0e3d5a699cb4915fa4d6c57742b9859e09ac15c848b004200ac1fe8d3323dd438e2458d3f896e4ec269dc63f18c9120e08a866f090534de08a866f27c134ce049840f0be617e41fe8221005d334e13189999c9a0a3a414c1bd0d8e203c40b874b0fba462425085b68feb0ae424547eba766122a2adc5692345120e0de90fe857312dc9b642658572502413242b98716334c9b882d30572411c94f42b984ca0e2c66982d326e24ff431e8643192a324c08a869705721fd45bd42b9874a438a132c38b19a64dc49fe82d326ba09944cc8cad1a2a266c4cb811505722ea435184831a2647c42ad90510ef61edc83a939319a1120e08a87f484cb505c1c58cd326e24ff4169826b04d2120c3f591f10aba4e74823863f191a2de464381150d4609923f5c38b19a64dc49fe82d304d609a431f87ea85730eec1358269071609bc04983a525660f642ae8351234604ac94d8d3b1a6e34cc6988d3f096206c414982b90986031499647eb9916323434b81150fd62de43fac2e124d51fae1d292b307ba061c0d9918d03310996132864b26d21fbc3fa87eb20661d4441486e307260f740d9819920a2061c9ce8b78a6e30ea49b886f30aba503e341901ca80b12dc245529f8cda199c25b912699a70e2c669929f27fa503c31e94052469503e9fe940f282232b2a07d40f282f18fc62f540f8c7e503a94fc68d0d564cec8f886ef06ee156c94f54158766504e35b86f2a8172c7c31f8b4c99a7502c669850127fa4d74a0a9412a0d741ac2895415a7265012a09ccd30a024ff49ae93932823503c31f940d1a25503e645940d822a4ea2669ccd32817345ca04c63d246b190c6314d1798be18fc6564cd3a7fa0e2c66991f10ad2345c31e923527f3190c5ec52358c7a190c6378c83246a325268bcd17180a334468a8cff246b13b40de857b27f248d268bcd17022a18fc63f8c6b191a501e0de90658af64192669d3fd19a6501631e81152752500e3218c92a75319bc9d44cd3a7fa09ac134809319a615a42e185c101d212dc27093292659334e6698d1326be3342669ccd31a2f18fc5ea4cd3822a500c0c3940519a6345c1c9839925662eaaa02c66f0d8e18fc4078c6b09da4fe2a01d4030c7e322aa01c1150cde4e8c31f8c7ea8031ae430d53ff85e2487a9d5d3ab16b14ff69fb93fb969a4efe3218b22a6bb0fd425f848a9f3b12dc7ce4cd399a632bc31e8f5699a7334c68f935d1a0d334e31e93bf19a634029fcc7b3022a143a9fbc63f27eb18f458f509ba13620b29f9c215050d4c0698086f2a7e3032448153ef85c243829f6c2b10cd54fae04a9188a7d30b4c33653e787fa17ca7cec4c31f3941168229074a5f74bec2a053e58d6a1a2a9f1c1bd037228f29b0c38f26c14f869c686c6a103420436453df8d22468a9eec5850a9d4e8660781bd27414f6e0de8f08a7b3046c01753d78af632f29eac1b927914f4e1f7851aa7a31a5c8c253cf869e0cea9e6c0f7024d4f2e064890c91b7032446d53c987323aca485c0c912150c061708300a78f0e4c37253c58a0600ba87fd0ff0d8d4f0e08990f0a78318f465853bf8c7a345a9dec63d19e14eee31e8ceea7730b3c14753b78d460e6437153b58d7214fa0d5c5d10d3206aa9d9c3fd07de17ca9d8c4c30cc944d6170913520a14ebe342867f0a7d4eb607e818ca7570e6457753a98d8e4cae40787750f664caa9d3c4010bed4e962658586a74746349a253a187260ecc5da939f8eee41429cec3a525654e6e1c99058a733061c9a25397837a067a9a4c2cb26913ee62c28fb8a72b18f45a853938d5e14fa9c8c26104fe097a9c7c257051d3ee62168fb8a71b4c1c407538b8a1a14bc22b85aea713161496b5387805e0be49c2c5050d154e0e35590ba9f3b0b3c33441dd83ba3e729c0c5ad0a254dfe3dc879b077d4dbe9b790baa6fb414490983c6a6f70ddc3795379878e43dc362535f89da4d7a9bbc63d17f14dd608890f0a6e700ac0c653718de64dbe33b86daa6db130c335509789da425a813d0270d914dae2168608a6d31744325863aa6cf07942fb5365822a41d29b1c40720454d86165828e8e1b04540de870d20e94d7e08a90978d36425a7abcca917c232dc64e90590d3646143cb4cd39eae334a999d3331fb94d767ab8cdca6b706f47594d3f9a7634cc36f8d3ea6b3014c1475357880e39a29aac60110fd4d4e10a85f6a6a30d4419d534f819222329a6c2150bf14d2e10a85f4a69308541475347837627ba47dc0c911f54d160de8198a68718f45f053418c7a30e299fc07f02f94cf608a81bd1c894cee35586f2a67303dc0975337859e19b299acca70c7a32a2997cb470c7a2d22996c26901854cae835850ea6530324485863d120d4c8e34b869d15e14c765a793198c7a2d5a26ac0d109a942fe07a90bea62b14048dc523180b648c291dc6872475481e07392068ec700ec3b15311a66e4cd2946c69125194c3e15190b08aaf) (ReplayFast.packedGroup 6 0x168437a54198fb22094a0c44c189821232a82c5030d1549063208ca88f9315dc34b91850f92209c9209085030e0e4c8b854198d4215eca0c436986d21b4aa81c40f0be547d61c191f506fd50860899420aa0310042fc54ff856e0ad405754c187525302a7ec4c1091553ee2019022a9f31404a5654f7899615c42d754f58cb6137433254eb8d7253aaa79c2390c4153c61aa908aa803110ca0054ef8ae21bcaa76c6bb29d7110c31054e983820f1aa73c6b529755396a7286470c7e29e2a72cb7b29c719045375029a0521b1a8c6d18d0c8e18fc55c518d98c619045504483a31a120aa70c017005a1072a57c04704b9487634785d5243949062779240a7af52bc9eb54df843617e2566cacd19ed3fb6170869d06451d863b08feca9bb1a645aa5467a8ce32daa6dc0c91085536602f80610305535ea64837ca9ab1a5c34e86991765534e1ed825107b953461bf838101225322a67c08f01220e02a66c4f927c9532e05b85a0a9930bdc17c802ea9830e041bf80910d065302a63d01902961522a07d40f2975531651884871419530e150826ca9830ea481c8381297f0aac37854bd86fa40bc34554bb87521bcaa5cc3ef09154e0e34782f70bb21a2a572cae50c7e19045584ae595ca191c64a455da7061572a5bc57b25b24bfaa5ac6bb047e175430e54b39596191c63c54b18b0a4bfaa57c6410c7e2a9aa56c6210c3a131c22552d5a76e0e6496a54ab88264a1a9eec4f127b952a617883b306fd529e17883b306f952963ca83c6a9471a6434e8baea94309e495253938af64232840c3ef091d3e7627c939295b34204181426595b209947ce549f975252763218b7aa93706f42d8549999a21914561549794f2498c4e34d3f8376066256ccd3f27422b62a4acbd90c8e2a329ebcc830c8e2b429e9c6451519438e2bb93d684cb09942b584fb27a6438aa49c39921bd524608781b927f1332e2c2857719950aa61c1837f055209b2a47c4d10b5d523603f847aa9170bc4946546d831a0e1269fd46d1a7d4de60de9378a91316146635487a1de1b1aa42c56b09f6146c8f1948387de014420f548182124142a3fc5d9041617d2a3ec4fb0ad6146a9c6c6c703ee4e32a36d3a128d951ee2ec820d0be9511e2e89446a8f31ae4345547785ca1bf2a3ac355191151b6a36855aa8e70f049699060a8e304248f1546f8c7e2de2a36c26527bf15ac9ef4da98d7636a2a35c56b09f6014c0278520a8d315dc3e48827236646f6842818723794d9e9b3826c8e0b1c1436254678c822aeaa32d02921d9518e1788384a29b0e648a654618226143a9b3c5d926cd506637094190b5d517e25b848ca8bb18fc592545b859e447a7cecf9d091948b60d9922ca8b3192c34f86e0a8af0b84402907e991308fc6444acd8c822b32a2ac113275109961328d3f9a7e1232a29c02904d92b763208adca8231b04a085451a766123aa27c4e10cd15136407810f260d495e92b85148f4f1f443d3544b8af61b82a23c42d0c52511aa24c2510cd9511e36388150fca1822a22c13106e21bcaa12c63d2849510e17086a70e01510616d866ca87f4c3c335536b8ba2192c9b5543d97c24f063208a80a28f4f048a3864519594f0655b863d15714e2e9e08cb8a203440433651038cca440c33647c38fba1f0c3db86a1271550ee9528279077d4e2e276857b271550e611d833aa86f2d5c3208a6aa86b0bc4a19c6bb068150c63658b3aa85f19b412981dca85b1404942542b83fe4fbe9f78fdca8530b8487086c6a84f0b6c06154258c822a22a11c095033d508692b92b6a83f19045674a6794ce29a43228b4ca83b04e439fc7b90e7e057a88ec2db2239273e0de81b9139d299e31e864114cd506e35586eea833132c3248664a82f132c324866aa813012c05253fd856619a29adc1ff254b0b8417e4265a74209949ad8ad887f70fec952535ba6b64e869d990e2a70718fc3208aaea6e34c8430f936f848e19a29adc2650ab54636320863f14b945fe2708664a28f18f43208ab6a1cf0acc88b4f578ab62b6269dc38705e20e941bf4c898d764bf256ccad90c8a190c5564ad995b2191c6444d3397b618fc607455d95c6191c649455b8c7e18f43208aa8890729a43238b228787012c05042658716024c13293fd078647c42ae838107060bc424193830916008416a80c321ce0a2a241d3fd228e0ee21e1c483071609949fe935d07864c04a0a9371072645fc7ab8d3b179e18fc62e935b16e50f0e241838b04ca451c6998b31197232dc6318be10d2e1b1c3218819195a0f0c347855b195134ce24182651a652f3e31f8bce9a670e2c9f98d0687871df43cd838b037a0f0c1e382df0566463417e4d078c7e18f462f4483871609949fe8483260250549b8839322fe5024699811527524e846834d339a662d5a8bfc0930ad24dbc245802101860b54273828b22fe1712a04c26507164fcca0b53fb8c4a4a3a241d409090650642ad868f27f604549d493b0a833341ca068b488907120c2ad868f282f4fdca08c11527524db2241c38b04ca451c2415409871609948a385ab09074fcc24153fd816a0304162848b05160064050514785a6451a9f9c2cf27e54fe61cc939e87871d443cd81bd071640341be8187072646241e1809505660a2a241c48327eb20a467f8643190520a631f863d18fd120e132838b1052)) (q (ReplayFast.packedGroup 6 0x23444668629175e57dea94870aabeb17cca3f840eaba70e4436d54e580a21072a1fc665287e4b8c5da543fa87e45545c8919b0b92171c2b4856d0ae22e745c38b7b09e252fc3d987c70e6e143c2a8854f031e124c78254bf8d3641faa1fd19b0dda171a86cc0e921b149ce37882ab297e0e04081818ca337466c46888cd29ca2e1c93985950b322e745c8943f0de21c2c8d08baf03921a944f093752bed50fe93985bd0b36234446686ed287d49ce8cd927311a22334ae9519da9464672ae9c6ef0de642ec15880c301d21702a72d2730d22468ca72519ba3361aac5da95f516c61ad45c886950366574c5c384ed21fe1b1c159880f0f6657e437a85bd0cd557e646888cd0a1e04444f081c92341574eafa8b630d2a1aac5da81b30d8e205440c87a90f360f1c15986810d562ed435a8b910d662ebc939851b080257e42e084cb09c2574c5b655f9abea44b4373866aa3371aac5da95f516c61acc5d781b307261ba48cd908922fe2db2afac67724e64a529f6c10f24d5468632d91a0a4e716ec2df93ed24e642ec3748664a7db16fc2dd85690ada2e1c9f68b9d11a2233437986f526761a545da937513c2072432d80c2a4e716fc2dd95f516c64fb446888cd018607244f0856d170e04441c98569173a13bc0d99272abef40fc5da53edabee0a8c9f655f78cba1bd2afac5bb0db2234446681cd2be2030c37a82ab260157ce15290b0abe30ebc06155ef8b2a171271bc5d51c6d57b672e8dbd02b23a6aad3c08f0126159a988d3111b92569c6ed55eb82921514ad68542abd33f3c7d884611bb1579e19f8249068957967c0852d1ee10bbe7a882eeabc70cc434555e182860d02aefc24b0681577616386590cd1576e3a18731254d576635d823f2959575e2eb84110be557562fc85f50bae10728bdc0c722f5574e314846aaba31064a6f55c59e7a5712485c6411215573e343867f067d573630a868aab9713bc28955c98d7a051c2a255c7a642175411f959504364512acac6bb0c4133a6028812c9997332caca8ce8aa0b17642fa510b8a060ffa845c145020d38be178908a9b0f1af4a824cdba216336a6bece2f1b32361c6be55c5951a570e31f8a7eab832d543148b149e9f10b46704f41882213f42904f3d8c8e19045ec4f13811e02441c14f0f9e823d3c1398e1a9c2356643344e079c0e3cf470a82751e25381e703827104ee3842703ce0704e63c3aadfc4bb0b4d53e634094f8a51714049455133a2661592aded5991fcd1e1e1c98786ab77014c2f955b985d60c42ab2c0fd0295330e661956519b946de34b91b6a60756d472293031b0156de077813eab6b56d46c6815d1cfd56d60ab81591b41129e25784a6ab6705341a047778eee0bf2ad8c061005d56be1588660ab5b131422655ab9e16376c7af8ebd0ff63ceaad4c6a3238d3e3e174928a9ebb3c247c783bd1eb9569e22c8dccab4b45849568668ab4705140be55a1a9fa159a40ed2a5103a471aacfc683257a53227f3c66d1fce199aacecc570c7e30829c2c6bb1ea21a2a080c34102021a2a78bcf4f1e2e09c47a04db988ba11a46dc42ef8d7a4e12176c2ed05de00ba7a8c2f31ea1566e02690acab3302d405b86609fcf12f42744f5185ea00ba778c4bb09d13a7634b8fe68b071a5c2c1400380b6000a6dfcf251b7e3d4474e87fb1de1565e26885b6ab2b15ec6615593882e0c54176802eab23263c4be857312d1563e35e850505ea1a2aac6c4f10b0a41caac5c14723721504281844ca1171af484555899e9e0ef47775519aa3228d42c28a2a947728ecac3c573146556163c18826ab0703e407d868aa0cb044c832558185ea0cf266dc69919b5537636290ed29b955fe1d380c2941718fc505557d8022008402f8065084611f2abdc4c508fd55e635c861caaef052c2a2557596c627cc09c8beaaae703244335571816a0ee2ab7c1f704b155b61f6844eaad7137c2739226aad30984915825aa5d71a84975556789c211faab2c48718e1558e1ad909eaac304e474d555f85460ee2aaec6bb0c39556ea9a830eaab30e641df51e9a3d21ee2aa7c4092a9d555e2cc9292aaab209c9db55538d4254ec370509b8732426c9db5551816e16a2aa7c407184155361da865d0de1552e3228a6aa97f0ed4a5f837caa9306cc87755478c862c6aa63c4c1298d55163218ab0aa870b241f055418c562bcaa9fc6b90d1636562ed8d94a9e71774a7952eb8f763f8c27885850a621b9409992eaa37b16148de553d8d4204e4986953ba1d614c28dec80f101a1f1c7f191bd0aa1437640688171fc61f7484285b1072606cc86e55398f665062a9bc34f21b54f4686f93d1104d49de93b880caa6b082410b802eaa671aec11f85db087a1882a98c2e10d461fc2a97c365213d53c635e94f0aa5b19046024ab7956e1904656552b83d60972a94c6552526199c8918664a187035c86154578d3a515aa93c6450c7a2b2aa92c2db09ca19a2a91c65b0b4154863dd880ca4ab4954289551f903a0bfaa0fd41f19fd1d5e05787570b195476170811305fd2b7656e8d14aa3715c4905d20b0dc9415e9869057254954662bb857b14510d661ac86ccaa2f417c909d21305fd54563ba8738aa270d842a355118ae616c2a87c66d04a611eaa86c5430a8a13142d2550b84a617d27f3cfe70d8d461e34d9186aa1310b47d95507a47a) (q (ReplayFast.packedGroup 6 0xb8443c892521064fea43cc56b0cee190c323900b10f1228645b86431185227605f8eb10b4a51f49a7841310eb2244427c6431141151e35786950036018402f801d00223ac42b88547115621d4427883a90eb1a54030805f003a0044a4381b3025e05f22a3c01b0a8e21d4030805f003a004444e88e7030604b442381151cb9239e75885710d6a1a541b2885d0d8e0e1c86e489d913a3ac245fc1b3290d22760d985710d2a521a43ac01b0a8e3ac42b8869500c2017c00e801102aa213e09686c72a924c0a2a3c0bf0d6a3ac42d286af0166018402f8547109e216c0e89302909f3ac433b868300c2017c0be818107a20f541bf85590db5151e00e8011025d06ae08a851482031ad403280610a02362200dc875117e06ac4aa86bd0a8e262c4c189850d32019403180610022006c00f931f0a8a4b9c33d86890a0224fc080896d06aa0d2442793c3113921d60d5895500ca018c02f80c912062b6423e898704ba3a8c4738875113a08641858dff2af921d60fb891f0356255475885710042004482b898f25ee108c10a864710e93a8e1ad889d03ee151c9f7898a9b1316742a44ad980c6017c1308987859e21d4323891e930706ac4aa86b9257a4c920d5c06300be36240d58985130622744c388bf0272466c42749878d760d249604983a64a06ac4c28d890a4a151c4c580bf00ca018c2ea861f257a565432486b3117e263c2d382e113060c7c74e49839b121c1475188e7276e5614812470580ca018c790852d1e4906ae2a3898b0e0a22fc85092df113a0b840648903219a260c56c81ab130d43362a3898b0d36428438288bf25be2274170806300be43340fb81ff04ba0b3c43a52df9b121c1445f8139109e018c02f919b86be097c10c82111306191443a50a19b121c1445f8139109e151c4c5806300be18944c190a1113a08641af825ea1431c1445f8547131618a4481862513062b64292869b05c21b1c407880d0f6650fc2e5870095b313b4278893f233625b2382cd890a8e262c34d852500c6018402f90a106aa0d3c1a480c9109e239c44e89031fc2203c40c87b30f361c143128983287e1a1c33f834507260efc1e082b302ae4e3412e4705a142151c4c58355109e3f8440c879b101e1ecc3ba834f11ce0d2444e80c9120602cc0eb8d890d361494031806100be1c1495f839315b20bfc0fb82df04ba0d14167867f10ea50fc0ff8982a57f05640ab8da28e0b018c02f870507820acc0ab825d03ee2b62850d0471d86018c030833b0726017c13082b30a4a0b3c43a90a10c8a260a850c8e727e24dfca1f504780c60184343867f06813b0e031805f05b20982760c3a5279d3a8e6c48365069e213c09c88be9d3f15ac2b0431b9d861ba43738ea71d820c6c29388048f0f019403180611d320cec30387869b1301940308ead1da63a7c1af889d06aa22fc170836511ce151c0aa8d8913161a6c030805f1b1a50a492381d9006e0e548508ebc9d3f3b4c030884f25be39fc74f835b0372239a74fc84f00be018496f93031cfb004400e81269b1301840318e8e8e2315ac36d46d18e2201ba2a3c06300c2151c7478e3f0ae23ac44aa854700ca018c2968f308a8f151c83788be8a8f151c71f857100ca3ac44aa852d0272213c1b58f708a8f02f40308547109e41bc95f88bf131e0da447383b907323a8a2a3c547113a0d8403280611d3e3a6430086d11309151e83788bf0a8e0d9c97188e702aa02cc0eb88bf05c202f4030805f131e0ee43518399238e362473e878102ba4b422a3c06500c6018402f825f1d3e151c74c81f7131e18043518985103a411c47354a385a6199aa1fc9550be610042099023127d477e8ef880ea693019403180610d764a3eaca86870689480603280630c3d466e209947ca20f0e3c9a447c182ae1f02253c571094d1d8e1c695628197032c3b15043871256e219ac56d06690d6635883589017016c88341018d7a04041a08d872b611f060d095b68aa3011483342d184f607cca5242c385a20b0c061454fa08615b45c3880b0a9e2ed48cd87c10aa22e749ba869b2946555c5c85043a3361f042e44f058ada1722466c0411af915462b495ee8a9f410c3e0880b2336234446685c90b8e1b642b4856d0ae216642cd8b9d170e2dec5c880c309e2044428787b10f7241043a885510a9e061c8ce8b6303723c1424b819ea33b0ea41ee82d12981410e35587c1233646742ca90430dda172436c9272a0870ed4821519d8d561bbc158933a8f83234426f87c122aa0e4c35a85991016233427392932be22d8c81f8bb5037246723e0c4df172213845b687c10caa2ebc228842d25c62db45da95f91f65448e02180808f832db48cd880b09be207c5c892e3176a57e434d84cb02aa054489186f50e1615c42ca8baf08a22e7421684f11dfa3ab4297815b0f821ea4236512389ce202c26f88d1119a0e4caf88b631fc220643cd81b9078141ce1c89200901757ec4f095fd287e448c405857122aa2e442ca8b9d09e245545c884e10e162db45d795f920e65484947480ba24645545c8869b287e466c2e18b7b0d8e203c3d984e110162db2891d5ff176a50fc8cd88d1119a13845b68b7b2bf21b2440787b31016170c3769122901715a42b68b9d10162e1aaffd5fb06d62782afec36b176957ee2a38bb5287e13845b695f91f05448e8918666abf3) (ReplayFast.packedGroup 6 0x19fc4488eb111c615ec47a86b711664fbc0fb86c7101e1ecc17093ef24d6042445291e311c1229681184010bda17dc47448918ae2006c032806111ca15cc2a088e2909f408c4aa85b6906315c475847fb80361a5436388190f36205c3ee81bd0f0f0f1c2a3d0e70b6d0f2603280610a8222ea198c1f704b90ca61e480d50d2a02fc363880d1fc60ca429285470d761adc2d3878706321a5436388190f36018c030805f10620f041df81b3056636fc1988f2b1b8a1fec752483180c601841c983550675070e40c879b102e1f740e185b501ae0f1a405c0ef09ea14c22a3c01b0d2a1b1c40b87dd29360f2406a869500c2017c44488b305c23fd4843926a86531a5400d86c7101a3f8c06a85470d721ad4194878791d623d4a2c88ec8653006c34a83288a8f1a5436388170fba526c47143c987921a5400d88310d8d0f2600d80d50d2a2104194c6c7102e0c6e3ee949a81ab006c2a388e70792035418d8787065225a44be885d09e23f848c3880d030e1eec8168d3b11ad0ca63c3831b017e151c06a85a70792006c4738329101621367f08831902e1f74846480b8d06213484991870726061c94e4787817e151c06a85a707920d947c0432980ca018c79c8fb1131e257c35d88bb0a4e424a18dc3290635149e03180611e720c7c75d44cd8726424a18dc0bf0a8e03542d383c90636239c26685270d761e1c1f5c3a507d51e1e032806300c2017c00e8011025a3ce475d8dd91f6239dc0ac898f10ad149e36086bf00ca018c4ca44cda81a25321f5c06300c24d4206ac3c911ce006c06a86e70d2a1b1c40b81b78fba41542d740d5803a503c0c686b707920c6c00d88e70a8e1a5433b854b106215ac363880f102e1dd43d987dd109e03549b28835117503562d881b70b5e16c406a801101660284031805f0f0e22e448b908d20a2065426693ef1c1a202c6bb43c98636239c2a383c907d62614293484f8d6e1acc46488310ad6251441ac11520a120c633b92948f0f20d445b88308a4f1adc34a86810d8e203c3ba87b30f0e201c2938011003a049c09c80c9108641443e2856b0a42211642284130c86214a403c8bb10961e3617093ec8f0f1a0c00e818d20391c1620989190c8625621f5c01b0a8e1c14492831b11ce1a543c383eb10cd1e1e03180611d811c16473801b1fc2203c3d985470af6249418d86770e0a41d445b894c8e0b042408a91e312990f2618d801b11ce151c34083c9124a1c142bd80c912063b4c3c38365123d1e1e7f088170e7a203c3d992b7129a15ac3c381090a42104c49c864313451e1e0dd815e8e0b151c473831b07921c1445d86bb12be25a400d878706a2230c48f478780ca018c0308e991d1218043c34705924a1a541f5c6c7101e1dd482883e9822a04248f1893c87930c6c473854707921adc45d82e10d66257c36e83bb0d2a1b1c923880d0efe0c9c11583e9109e3b5a1f4c1b101923b5c25883e908661e943c683a087931adc359831b0036239c34a85730af20f24464897105c23f84923880d0efe0c9c1f584ed065225121f5c29b0f76032429981e10e020fac40343c9803615cc473831b0d2a0f24363880d0efe1eec299870505c20c9c427c60528ad1c1634a86b70d8e203c3d988bd0a4f1adc33b83870db615ac9b288b88793019403085271d590ca633b88b68637006c2a38677112e0ca42b9889b063613b445b88928637151c44b8329133e239c34a806300c21b1c407880d07923a3c3dd86950a661adc44286b3114a018430386050c020c6a1e4c6950d66229435b88850d8e20342b880650a5a04e441d83c9063a0d946c486e90e02180c7bb43c9827220ec1b287048653267c473854700ca018c1948f310a8e239c4cf83290d6e221444b86950d8e20343bf83c90ce614ac19343c98d2a239c00d8547112e267c35986b7110a0f2444686c7102e1f7440687bb101e1ecc030805f205a20ec427889320ea16c408481b312d9213e2a388e7133e0ca405f80631e721684375c89128fa104c42743298d6e221435988a5112e1a5403083290c0e181430086c3101e203418d852b063a1c02194c6b7110a1acc452806500c6018456c86e70dd60ca46c4c06502720c7c41d83651ec52b6603280611d5e4b7409c83651075267e473801b0a8e225c05f806500c2169c457857b133e3abc56c883b02724b741a7888495b3018c0328f3300c23abc8498f73063e0d44442499f8036151c44b88af0af602fc2d388e700c63ce40328063131e22944cac61f0c92160a4c7c60726a9262e849831f24ee3f82473c5470036239c45588971c7e1aac2bd88ae930f259c4a48061003a004442d812d0272044c719498586ca3b0a4c1c9a900c6018474786011d7925b61b2817a92ab100449fc4cb08f124a634a86e50dc20c7c30388d30d7626a2492c01b2b2215ec2bb8950923f21742bd884a91cf480c473490391fa15ec48948e78a8e259c761834f06ca234c42d813910b6230e00d80b300c20074008812703a206ec0878e2a916f15ac94a489d936a15ec4b34867917615ec46b45478a8e219c35786b5017e4f2c75889310b4a51f420988798c86267a433c5470d6a1ae405f80c910ce242475889290b4a51f420986431329219e2a386b5113a032443c80bf016613a447c864727d2219a43cc6b50d7a02fc7588dff0b4a0424a3e84131142))))) (q (q (q (ReplayFast.packedGroup 6 0x1202442c1230a3d21e610c947f1fde17d418983f300a2046401748678d32192c370484f8d0a158c2b383fd29f9213691f86e48f0f1ee43d9879b0fb21e1a421c6890d06150a41bc6d90a391bae1c686ea903b19248ea480783ee1fea3ffc64923291fee16c93210cda199c2fc84bd0cc25664157825b04ba0d94023847501011e9628285448f170e1c86c83dc8ee313748934347868e41c2375c34722b518de1c791968afb477c834452b80c2534407e802e886f1a8c40e4433852245d21f5c6a3207641821f4d36d27610f9e02b9110879b035c15d84d70f5e1dc21cfc4ad07ce10ca1a9c16f03a10d0e1e686da866315ac6fd4329856655ba11ad4ef0b6104fe11a813f1096018402f8e7d2bd908d609f884b046a259c44b800f01aa018c030832906620d0c1a2934905be257c34c93ec868704fc11a8967112e22ec34e88068663259c44b806300be0f3c1d688bb0d3a0cc4a144329846a003c962836c846b4b8c007413f801e4b8c09f823505c21aa4064832927964fb44214329803604fc00780d500ca017c194813910b63f8440b87dd068611fca7b94ba8687006c09f8139063202cc0eb836d24722102194c00f027e0c640308e9b06da018c747805f1b1a0194756823505c2035400d8ebd06521bcc75d8393079e15f474a9247106e1ffa194c06500be11fc265813f0632018474d836d046a006c05f801d002215c42d08329025a261c7198343022a211a1a1d3031fc206cc96388168653478c2b59312846b04fc18c800f01aa02fc030934f107604e474d92e311560db47f0880d0f7652ec2b885a1205a13b4375889283530e4ca77413f801e006c05981a90ae238fc11a81d7027e4b141b688b303823bba11ac1a90ae238fc007801b046a20fc42688d2846b0d3c95c41a9801e06a406a94bb0166018402f801d0022075c093930283c301940308e7f0a5a3bf20d4c00f027f4b1441f40ef87264d2202ac6a12076437a007c0bf0b4e006c194800f00c2017c0c095ed123e3e02007c329017e169c00d806500c601841a1800f0d2e41a44068fe300aa15ec86f92e51f623ce475d8e770a4e0a6c295898f01de06b40ac813d03c208d202ac00f06860ca405f85a7112e015449291e3127a0fa49d4405581920194031806100be3ec479c8ebb1bb239dc2c19093131e12cc21b80ef035a05643d29005027d003e1a18329017e169c030805f001e225c4b38e3f124a478c49e836b1096044c71993030166018c42581d702260f441a98e611d8e3942007c01b00ca018c030805f00aa15ec3508e3f25ca3ec479c8ebb1cee20dc01a852b02b203bc42d817d03660e7c4a491e312f216c43ec87d70f8e3f8c0f08fd521f6437c1f3800f03510e7e29586a10af616c43ec87d70f663f8c0f0902321be0f940078fbc86870ca4030805f115e0d0c0be81b3073e0dac4da439f8192244c4b4801b00ca017c7f0880f102e1ecc3ee85b1124a478c427894c868725a400d80b300c2017c42e93030366075c1b389b51fc2203c40b87b30fba4adc4a691e3124a16c2194c0d5003a004419488af0686049c4b481090036018c030836b136a1a6c9358fe105be0b8440c88d70f360d441a2939b11e90d0e1948969017e169c4528f8086530074008812f017e169c06a8329124a38fc1a1889712ce0e7c45d83eb02124214998882487d70e7c29388ba873f018c030909307264b0a1a1c329124a38fc05f85a7073e0fac4bc80bf0b4e4b9471f80b300c23e0431b885b1d7604e40ad88d306863c2231bc0bf0b4e3e04278801b0d4238fc084878b11a60b8482887731fc6410438086e11faa18dc4d6478b9c7e02fc2d3801b02ea0d4498d8f0887d70e7c350810900ca018c030801d00223ec479c8ebb0a56262c093818d02aa3b6c8558735213a424c72a93e0873f1a8471f80631156226c2788f391316221400d801d031a34ec3c54329803602fc2d3806500c6018400e80110ff638fc19486a1073e22ac7d88f391d7614ac4c58885024e0fac3c5cff527b622221cfd47d00360e7c71f93cb082621e4498439f8d4213ec2b58563030e0424032806300c200740088fb11e723aec295898b2746049c0aa926b21260b9414d81ad1f7a1e2c1cf44cd899a0d12194ce3f003603544b3869709f6225c2b58563030e0424031806110ce238c0de934527f20ca43a488bb05be3f8c9e3834490cf1a4494a47fb803615eca3e80c90e0a240a194c2ff0ef61d3c9a240d581aa0ca44338e3f115622443fd88bd1c7e1a5435989a90d6e234c1708e3f0036018c030931b1fea39fc2d88ee30a563e943ec48bd8652219c71f80d511791fee44880d50652219c05f85250b4e38fc4da801b0ff6019403180611f623ce475d8929113b0c6c415489181aa0ca43fd88671c7e22ac031805f12ce1af435a88d3136a4b5c967905690cf035419487fb003602f403280630ae2224475486ab0d621ab435783b910ce257c4b483991f163ca43008f9091232244194801b0a4a227435988c30a5a260a461c0d5065222f600d806526363fd477e48a580ca01847b8852d1d35224600d857b01aa0ca43fd806500c61aac35689ab11220dac7c18f710c023c8a448c6b1003615ec35588d70a4a02cc03081d7123e070409c8e7e8ff7006c4788e3f0d561abc47a857b11c50ca606a87fb11120ca42b8801b0d2a) (ReplayFast.packedGroup 6 0xa6e7b186011e3d08ce14d82329013180414d8808933f1ae4a79889b005d031e063806e932b12e4228498f869e08fc12d498b8f061efc19289878ce614ca4c2d2d32501260e2e080e90b8525b64b68f351f56181c7e4496d92da3cbc2fe8f3692db18042ff8fac92b325646a181951a4525660c9818f1a4925364a68de492ab37ac71d81911c89253672081911c7124f66fe818f1be91c7e0c98ec4807700ec13b871f019524e66de815b1d3524c601481269253560c0934925869e474a48fc56d0b8523b62a5818c800b180400242a788de0a9a25bc4b72971239e3b7876a91cb038c33640fd81fa053245fc043202512fe25f83f508a522460de81bb13d122264448c01037627da444c1bd03722912436c3ef29f916be25a84ab0b5d21a602c805b064d219e1c782cb050d1b3639886fd09e656da2f1c38f06ca436a27ac0f5029d135e08992d0826315ac09841fb828e060a07cc8e5155e03e4551869b0d9a29740fd8a930c5618a45548aab250e175499081f7285229bcaec95d72b8d07ee4728aaf01f22a8c43389bd03f629fc7f088190f36135c15981b9078d135e26b911f154d135e26b886703f613d44728aaf01f22a8c4de8a7f1fc220643cd88170fba1cf440787b30d9a297422a81c1256e417c1e38aa10526178ca888aa50ad614840848165006e1bee06790af00dd178e43384d709ea1a142f985e9155113d64728aaf01f22a8c4de86cd14ba1a6c117c10f27c107ee26b886b10de0b640fd8aa90d1e17cc8ea866d0d0a1a1c33f84dd09ca0e1cabf94bc83f70b644728aaf10ce26f4435886f0c4a2aac0fd8a6f069e08fc35d953304c2096c0228f51074a0cf20fdc8e5155e18943668a5d111208040fd85e301f22a8c09c86cd14ba0b844728aaf0d3621b44348fe1248e20343bf8327053608bc3ae945709e613d437d48898d9a297447293ef155d219e26b88e5155e1b3452e886b10de01fc4448a7f05b20d94130826303ee219c554862511ce2aaa433c2d900fe0d941318261250e475443382af0fa922264728aaf09ae1b3452e889114de4fbc0fb88890bf22aa2444c0f91546239455784d700fe22245538fe1112229bc4068fe329262ac4435886f0c4a57dc55548918d9a297407c8aa311ca2abc26b807f1fc220643cd869b10d621bc1aa88911552189455586bb047e098415983bf07264bf2448c35500fe17cca6f947f0bf21a1c33f85d7005e07dc0a193e1067e04241c9922d02f5219e03f835505b247543368261055e137483e44d791ca2abc26b8aab0c4a2aa42098aa1080203e455187af8e12408a26bc6cd14ba135c4728aaf0f5e29bc2098aa90bd24fba3d7c4d7081a1054435886f0d7608fc7a88867154a224455886550e16549430f83b70f5d224607c8aa311ca2abc975880d1fc1219e206841510de21ac7a886bb0d2213ec2b58da90d16213c07b91e289af100426b8aa08f5f110406144d781f22a8c4728aaf10d621bcafb857d156103e64728aaf01f21ae45558625155219fc2fa81f70d7a29bc34a86cd2852297207cc0f90d9a29744728aaf152618ac554886f10d618a455595f715621a5c99081f7250e1754a1493e114de0424087823f2b8e478c8e289bd2b2a13e48dc84490b4903e64728aaf10d621bc4768aab0c4a1a64554947f112210fc21d84d700fe1ebc55380f9117e103c2828866917f01fc2f994df0d0a00bc433c1450a8605f42b888be81f3135c448843b11ca2abc4768aab0c4a2aa4a3f886b10de03e455095d127b11ebe270911f2202509a07cc8e5155e23b4555862515521b3452e80f90bf207dc69b40f989ae239455788ed155618945548109112251fc3668a5d10d621bc200840f1fd614140a280f90a8615c455685150f621ee47f1877d10ce41445588a6f0b3a16641aa866522da46fa26bc891087e239455788ed15561a643128aa90d9a29744de891f1542044c492812b08e23fac72e8d811cea135ca248e4e89af034422a803700de1fac38c8e730f5e129426b49258d9a29744de891f1542044c4728aaf271a17e248fc6cd14ba239455784f9082617e428f81f702124f82448c8e5155e23b45558625155251fc366886b10de22444de891f154213e420995d10a8a404c28f489180fe11f420785051121247e3668a5d022623949d48aae91db110c4768f569233139403e847e9207014c11248ed91ca2abc3668a5d0baa4c8431081f711cf08fc9f78a6e91cb23943658aa291cb1b4c3668a5d11ca2a84276836b06ae26f4537811302720b8435488e705fe2ac43b986ab0efe1eec19281a90a61239636986cd14ba2394553903f25c61a0434a86b115624434537810911cf0b841b58367137a29fc09c951f238d239636986cd14ba4b8c558906f14de0b841b58367137a29fc09c839900a9235e32b861c8d9b1b3455783610da5230e34385f48d9b1b3453788a5155618943148aa9152608647f785f50802104c34388c3154121e61af887891873f7440787b30a2a042408888c306252326176802f02320c42461c35f137922f61c48314915f15b427085c0912305142a246cd91222abc35886cc91230ba41a488a511222aaa452ce371ead1b361a686cc9137176c2238620912321ac43786990c4a18a45548a9304320c3c18985f50bf251fc36c8109081e104c07b8aa1109e43c4552488989c2)) (q (ReplayFast.packedGroup 6 0x28840878b2ea3a7036c051507982da0cea1cfc45b20f20e7a8e5c0b103a9471e07d93c4a11f071c84751bda24e56bc1be4d158c8618fc68a519b871e1c428cbd1ab043e17da8cac0db231f01240505187821e057ca8a9050974f41bc5d35143843e1b648a191e70629083e2848507041d45d644481d31ddd45ae3238643158d342e6658d0a952f305c3238a96a22717f42974ab195621b6a1fec3fd091d3a3e321863d18f1339610993b8957b13e427e95d892fb0b1c7474971abea51fc8d5840f29bd254e174834b023e0c4a4a8c2e9069646fa338c6710d3233944b8869d172e52d467186710c8631d2338c69b12fa25c440f8671166e1a745c58699197e27a4a5a8cbd0c8a2af2338c97d12e2207c34d8699197e1a745c594b5197a1a5437883ad17ce1bbc4a989510b360edc06183930ce228a488995251861444e3158e7183724a82338c97d12e2207c34d869d17161a5437886ef12a625442cd83b70186072403d83550ce204240c246718d3a1a6c4be8971103e2e2c1aa86950dde254c4a8859b0de20edc061807b075a2f9c34c8cbf047e0e4c33882ff0eea1e5486b83be92fb25c44be4cf5888633ce11f861e92fb1a5c4be8cf10c7a33e2662c6c902be2e7e39e88169303176c223861a92fb1a5c34e8b9f0d3252d467a49718d361a6434e86970d2a25c44be8cc5173e33d44c08cf919e61a3c2ea9321250e014c11f820b11360bba679c69727792b261c891dc93d30e4410889e892e319544b849738392171a4b8c69919ca33cc34c869b197e25c44b98ebb09ce19048898ac89c2f00ac00c81269c2704440878b2a9c1339c470b8e0904e2384a8add0090b4d45266f684651b9917268ae85c9018524e649c8eeea287104420c85192b2544ce34995d2a223104c87dd1f70a3d43c633f91b4a1bb13c48de50cd9e760c7c75e50cb90323a743cd864927fa0efa860c3931d3942ae3218b769e7f0b8426b94be843b087409283149e2b1a1c33f833c9e2308549904f09895206c43ef4e8581ee0632082c0d3020939c67388f3f04ea3c52738c27704e63c4245ed0ad003250121a3c38d068d186617588bc81a300e423280d08ab315640c64105852a4302081c103020a184630886190d15202630795cc83d744e40f5838484630064040400d863e1804230852d1012003411847a7898e114a3d1c05f01c6030a0d1c1a305261f7a133c82304cd002e005822c81a303440374435886a1e9c31744a5811612943d14e678dda56ba393c0c323421c9c85d4df185b619b407282629bdb37b46e4845f1f3137b622b845b1ba937a61879071009e04a2593c643164d379e32295449bc3190c4de453b8a76127a38fc2cf1e1114ee322929a8a6f1c7c6f041ed8a6e14ec0f64de38faa098a52fca5f04ea09c46f84a5f9bda09cc74249bf9ea2475a24fc49f021e044452f449f937e04544db44999bc6399a249c4931ce212646f44493893e124c6f3505587ca486a211c053084540ee028812e851b41541464fb18b4a3ec4061502d8c8a190c5494ff789da54e42864fd588c63eba7c0cf811eef175432a86b31eee186a7c0c5d50caa1acc7ea861a9ae313e4a3c487d90fa40ec7c0902c933b48247fb492f89de4a0a43ec87d0c8618f4497487d90fa0b3c6b8487d90fa19044ce50a1830a45ac0be5087847e09824aac4ef0222143a2c7c58f12a925de0118013024d247648e863f12ed420e209915ea0fb15b48e5505580260094809503b859e40b6928926701f14076239866c87a30f446d84985930a4c32809c2cf04493f5605892870cca3f2623791489f6302ec049808f2265392e13a82731c953eb61c38f129f570b3c3334f778176009c32a881f0cca13842254df7926a18fc4d8463385b2447a063c0330c66031c3f487189b4f0bc47894d73aace07524a6cdf7129935c604680911eed35be6b88da71ade09c46b94da784e609d46d34fa584ba4c841224f81811a02449324f7787160a2a7b1c5690acd3ce6048808f1e6f0ecca314f35817202ec3304f33871e463a798c23f0c421a1c19e4f2f8122023c1c583809b630244047838707013696048808f071247826b8cd711b4a09dc6d84f2b817602e497190fd0cc13c9608d814503013c861c58f2104d6535a790c02f0316534278fc28d01ba0282784c39104220a1a76dc2e502160bfa76bc0e124553b1e04780c283bf07640ef82fc9d8b1a7486592a49d870ac486c44d58d1e1a343498115169d125e24b84d49d83072ca974ebba342207a754c59f2175172627385c89d4b03a43364ea3898e199274cc64319013a3e32e86669d131394a204e7d87320faa72ac67d0dae3c4a727c2c704760982720cd8b0cc938ee272866c9c73196486c45c983921722715c6d50cf602ec706d5a70b4128eea8c8a3b148937fe35d83449bfb0d6c86d4dfb86f6157ca5e4df5871e0eb48c74de583e209b26ecc26b2019371600b91429b7f01240524da981c20742177c2ef005d362e26495f29b13096c12e807f06d9350e02b8d429aef0b8c17f4d4380b201746c54d3789f25722388c6910e2134962bb92fe9a471a84a9d86e495b313b435090df0af654ea558c56903192a9e36c828a954313e48dc49a3a38a15b449ec0510a351c7e4d1871f127929fe3b682ba94df012485649e98692456a4d6c091055643624d1c1951279) (ReplayFast.packedGroup 6 0x336e06f917c98870ed4939455180be1542255c4ab218530f628394f898634b2ca944b59802a42fa5abc6931f1d2d4e34b8cda969b0e1ca604b4987da0fdc2904b439862310c2bd8c3c8dff1bfcadb4b3b9bc60982598c4f91d3e0632591c0db01411d7e027906680a3049c095805128f9002e398875f00163ef22acc0f70ab12bf622c905495df1a048b949d589ba195c2209370938f37b48a48f92915306ec0de89f2914f29243c3c645138d151e09191c2836f409c84640e7a12e3aec5ab80e716922d3457e81b716761a6c7f088170fba0da62a390fe836f3aec5ab80e7169206dc84b88a711521e1c2b885b10fb62044363869906d11e1e0738b49036e1ad45a68afd1d762d5c84b92930de62d4c1c986990d8e205c40c87dd0f3616dc87383c4836f425c75d8b5701ce2d245a68afd16b206dc877857b0aee2cec5a1850127922bbc8ad8b31164646e44ea81110f0e46bc28a849d0b6d46761328560a2b7039c5a48ebb16ae06dc5ac90ef0aee2d0c88dc56b04ca469a877cb59212e039c5a485b11d7646dc5ab5097969a2bf407381bd169107be2ce856b1f0e4d748d3416b82d607ba844c57b25b542163c183229d771b2c59d903f169a2bf40738b490d561ac45ac8aef1c8315ec8244cc582723312711c38723392d3671193bf169a4754241838f27d212f47204e239c46475216ec2dd1c75388e45488a723424efc5a682dd0cda037c88384829bdf528c6f793e8913b43bc7f04369abee2d4a0dbc57116b21a5c0db4359890244f423f41b7913a039c29281b7169227541ac8b57207e1ac45778151027206ec8ad8e7e86b3039c5a48ebb16b106de44e8b5901ce2d240db8b5706d20d6457e904915dd06de0738b49036e3f8244ecb3b1c462754926889d16ad41260de8984a017048420a851e913b402c57e8e2313aa2cec44e93ab06aa412244ec0e716922d6444e9084a0930e4c8f0500b9c46275459d80e716922d64925900a9c472cec7118b5901ce2d24824900b96ae3aee83481b78b06205c32481b69c47039c5a48b5915fa0704711900b16ad388e0e08e231d75402e5ac906f15de4eaca394ebb838241a42c188170c921f7433484cb0b69054e0a6835902a52c46206851a9307110c35c84f90a7d1cdea3e84b7234d0f5e1c9941281cf0f5c07392e316ad039e93383d725262d4c0738b11114e22a439b86291306170475d8b3b132a5422711c2b321fd0f5e1eb8e228ec31d848fe43d787ae4bb44ea43d796b2499c0aa83d720162cc42b6903d9306446a805ce2301ce2c44591840316b20f5c57e868d0372044428a86cb0f621ee42418b3b20821d448d1819f0ad2126c9ee8b4287af0f5c5ab868d070e055493386db23fe15a4598812b1686044473b85852861388e5ab929d090529a6ae392868e6f039c58892670ada15a45988b231686100c39b87b7102e42245a9929320d22d621ebca6907ae15b42b48b311646190c5a6945109060b4c94143d787ae2c8a534ca6924ce039c5918b1125262d4c31486990ada15a45988b4308064c9c39b4a699152229c93380e716224a4c5a9862925122bbc53481cd0396275475d85c1167626540a8842d207929a6591926725262d4c0738b11114e22a42e284df09ce57c48aa86371676265453480a3085a026471143d78906190c805868f169905b6088909681cf138493388a71152171c0b68b59223e199407391a082db0f5c27092670b8215a45a1856d1662171c88f86652202039c5ab86970b8e229c454937513aa030c263847708fe10040b6854125790f5e27092670d9640fc36992e3223e2cec35885c10b8e2d641598aef0ad20f5c5a1938915f94a761c5929d24be2cc294ed26704ca0b3c941cb59253a43b440787b316464a0c811873716763ea45a15283a506137c336529d914e22a488f866d0cce2c4427384df0c52030c32c8b52a5071004201840916222d3427092872205499e9418b23253a2cc42708b110806499c5ab92b9168616542c88b59257b15f459d52b991524a0c26f88a709060b5459184e116224a74598840324ce2d5c2b887370f623f8c95c8b5922124bfa95cd2831152137c453848305aa139c8d08666a53b1a449418b230b72191c8d18a68a507199426488a7115219b416a8482a4cf1b2c933527788024a1a304c5cd0c4e1822933d26725c62d62933d0fd16761b7493b8b11242e4efc5a691ed0da6499c26f928304a2199a941d03f0d6243f45a9842d2b5e480c57e93ab1f1549de27092678cca13248815149a2923eba186c30d025549961f98fd706f948fe08a8198a4731ae42a250718c7a4f4a464c34b1192047c838522d822a2f9290dc38b051d390610a9321224e4fca6f7c4bd071e436c84f80e92171297e720866c812b025452f8deea4130d541a4812a8ec317043b085c2a3ef1754a3c51e78a8a03d4abb432782720c9a419c139230d0fce1568244831f063c44a416b89f2470c28d8051083e00ac1f983ed0a8a05ac0a588332519417682e8322a3c30bc48df43db87520f6ca5d51df80b2015c0b14e919e2a1872741c2d707c1398634382f505e6540a72bce170bbe40c400b812687b70f6c1ec8d8b0de139467308e571c6636047228ddd1ca1025604a8a5f1d0609dc74851dda2ca112a8ebcb0d160b2c0c2048b0491cb23940404b2f965e044408a89d2965f))) (q (q (ReplayFast.packedGroup 6 0x194031806100be3fd473d8eeb1dc2366477b90fe82f701940308541269215c408492688007236c0bd85ab06960d34059806500c6018402f882f03ae20fc73d8eeb1dc2366434e8fdd063e521c40c84b1035e1e6c00183c491b706f41a5417b90ca0d34030805f1fc213b440787b30a1e042446d81b302f6410c41d48db9fc2203c3d990230802205c3ee829b00ca017c49f85b690cb018402f88650212060446d48dda6a2521a46dc2fb0a161f12459c0cd019e43fa432c2fb0a1600740088821025a3972410c06120751086031805f08410d36030805f127205547a2429b916602cc14d81ce86531a24188429b80c2018c14d833b072606cc1a586d3279603241a688dc85370a6c47d81b30da64f2c064834b116a3fd40648fdd06523acc9e4880f269e0e4c48987b322aa410c47e810920e90a6e0d980c9053622d4410934885370a6c200806300c22bbc8fe8ff485370d2c36993cb01920194031806105360cec1c988b30366236c4328d3711bb467c47e486591b61b4c14d806110ca4f2a46dcf451165219647d8865207522ce030805f11652196823806100c62bbc06492c116ae1adc47e857d12250a6e064806100be0a6c48388651167060c49c94da90cb02cc0e780c9116a06cc030805f0302208436993cb0d3a0d2c00e8011025e43fc031805f0566086412c482182120d2c031805f02464d3c210d0d726f90ca634e86c7101e1dd4031805f05c20bf419490fe853703242f0842111f60a6c47e88b50696018402f882107263b4c09c94db209a06040c1934f021206cc9cf482180c23a6c7b28063063e3c8a14dc0c9116a1b4c9e5834b017a019403192f70772244c1cc93171d6224242b8829b1041108601080110a1610847b548418ad217121a6c0631c5d0d2e1a5806300be0984167834d10c9149e2b685c0869b191c46e434b8a4e0d3446d834b11ea02cc032806100be4b8c1af834908fa23c442081d711661004ada8fdd11ba203c32187b311d2145420988e08a4f0d3400d88db069623d496588eb00ca017c06a903f11e21a64854847d0996100446e864311d2104c47086c72052203c2b887b31d62408c471434b8696238c36588f10d2e0d3400d935509963ac42b8902886970d2c1a6d37511b50d2e36e834b1166149405f801b0b4e15ec71f88f10a4e4f421a5c34d102e1f7440787b30dba236c05993770696073c420927511c24dfc9c9801aa6ff15b48e453778a4a236c007937589c24d5602f90a8869b149436e88db00be0d3400784e121510d361a6906911e13f7e27d8fde87b70e1c1d494cf07b54d4634d869d11754d2602f806103014cc66278641153106fe0df90ff019e059228bc6912b06145c3af51d7a34257c491e50bda3ae2cb42018b1ea04f38740ca8ef29fab1b5c1f04eb588b23f5222bcf9f1f66115c7e54df9810a022c6fc4eaf8d36409a707c089010a022c7074d878ada148a259cfdb0a410f961f284b285df361c17744b380ba12cc85e4eab9d6a3aac2578eae9d6b12c42568eb4a64f3e3c28f45098d16141e2848507005d040e21e8103005d4c9607d8f4288ef138423b494d8de6170c76185c0857b10b44a6400b863e0af4149800b0ed949f61c8927ca61302449844c1d983a31842038c86a15f033c8579176894b11a4252531ba912340a989c5770ae630ea973c3a925070e1c1be4fe59fba3f949db4ff9a5063fe2725ce4b1bd54b967a895e29b17094c336440f8de2362c379406d806a03340ae806c84430884a3d840ea5bf1a0c343861ca557130c955512b85ea44aa96ec69f0aee1b9282ed05d07811d6e27c875a97931ad41f68e8d08991d6e28d8d3725ba2a822d9c5710b651c765dd863f1791032e14980cb0e3a1d6a96ec3ed2b59445e27c91c31a6e3e3c1f6851a8b67445c2d952db8ae2526a3aac755040908d636492a1102e0e4c3ee8234a5a7284431f8a4ea5a327e431f8a06a58f132c99b52c5842a0b3c2fc866d2587336c90d4289811a0a2287bc3c121ee43b2110c2210be54af60118126a57300ac00c812ea077004400e805f20754a7631e8bc897832f043158bf0a50756b498f4221a35608842fc50a980ca11fc46d49bf81723d444df503b825e0602709c207042600ba50dd021207526fe35e90a9137d27367098a1b022a27328d6c4f923f92cce22a806e944b0f043ca87970eea20448d649d793ae04440878b3293af289408a89d6a1e7391c95f8e809153074c0959283115218f494e89d1267a27ba454c12b01ce22a48798e44a53b04ac94d81bb1c894a0e0e98bfd24ce0444939c1b91c89499e51e924b8c7a29028ffc63d1855478650f863d144546e631e8c9498cf503463351b7968e06f457c4bfda6ee2ff28d3c77b22e71cf43ee816508d216da8adcb5f0c7a2d8a8a4cc090c7a3042877c3bf21cf192486950c38c7a039a85fc0d525cd425e8be8288a11f22a45fe81b91481419e06492cc8c1b18343334e8d8b3e3a3282ac69b09e215cc36195210a5d40e69dd8cf6a04f1a7434b8b94989318f46244fbd999633ea7c7c11b024200ba75dd4cf20711cde2b587369d530d948474e9f8d42512a6b8c6911ae130f6067807298631a1461e498198621c2a45fc6b9130108761c8821c82d305a445f4df5869e37d244dc6b911352d4e3608b529bdb15ac8d34de38d6a3aa24d1c4f91345) (ReplayFast.packedGroup 6 0x2196001954290bb000ca9a485b8006532242bc00329a1214e00190b09097000c91048478006489a422c003261d0b5600182d4907f000c8c1483b80064482418c0031ff50b2600182c8905f000c7fe40c38006030a26dc00309b500be001802e9043000c7ed481baa461bc23e2ce631cd614b471847058766455234ac00305d60e2435a8de30b324554aa6956b12e6489a2d6c5ad256d17be08a811113910cfe07e833e8a270bac1af907289c71a6c8c2447994b64d9454a4477865e0542219d02d26611086073940d18ad0f161ad838d059608441e2401d8382132c00e43c98792306c31e8c1e8793190c31f8c4e878b49f4131817307c10d367d18f970a9a3b521a5cb7128562a7a0fcc35f200507861f8856082f7042430c413f985a553c62841018006165492d894d01df165437740c98006556a059cb03022a304a031d4bb0cee0e1ca07818b156101861b283de80bf16542e1401da0c616da008ca01188e51d45b3400f84825572001c0032406000c16c800f0006018c02f836504c1003e06480ef03c202cc0e8813f217e1f14008801d025a3ac4007810100be018c001806123aa45b472840c980c6017c13080c9279503be001806300be0d6c13040c9800603241b2834f06b6536c45a92611119035618a8689221902fe81f8681221902f617591f480cb0f0425480d7052606c4010d0b50c8e1c8200fc2e10d460e649db8825104e426c3ba878321d20c9200dc1c1113900360e085b4800702f400f80c9069602cc032806100be000c96592e31212215c4d4847f03c2132c00d81d7038256d42db87db235e20444a28fe125ee257a001c0bd003e000c064806500be035400689131356217423e847f03c2480433184b703f1003605e80c9001a07849e5890900c6019430f864901920d2c7f28e9d01de22d2006c0bd003e0324059806500c6018402f81d700424f2ca6d90671212187c9748f0b1cfe368477e86490b063a74258800c8043006c05e801f017e0194031806100be008423f84cb02f6187c24586490cc607e442d83c9247252dc42541f9803e02cc0eb801b017a03241a581c100ca017c9748da11dfa3c0477284ad086505ee1a5801f10ae26a40e0858720d1035606490fd1212078406a40bd803e000c064817b25c640fc35780bd122607841b0813e817b02f40bd92e3207e1ac41dc86af003e000c064834b00ca018c03080d503c2536c45a88fd073204e47458ea10c023a9a0bdc17b019224340f081f885370b84a1041f9803e02cc0eb801b06960194031885b03820d3206ad03f06c203520bdc69920fe05ec00f80c90eea1ecc14d81f929b6241c2f985f9078a3fbc34281f7269e47f4181811311f50a6e0bd84010d32007c032805f0536536c429847f03c2104c265801b108e408c814883110950a6e00f834b0166019421081e10036075c0e0829b25d11086064890711f24b143239572878b007c06480b300ca018c96681d7069b3b8c14dcefd0c023c2a0bdc17b03f2032432188f883f3019402f847c82f718942e693fb101e138c20085ef0c8619140fb83c510d5007e001835502f602f402f801f265207e410a82cf1f4907e60bd890b2ae505ee008800306be07e400f817b05361084112825106d607dc032805f223e003c96584770d2211f41a68519234511de4a08949112625143128ec48843085421088710c8e245a210c06500be49ea1e4c6850d020194031862083f3000c1af834b00ca017c0fc847f0566132c27086630036035400786f10dde0e4c2b883bf10361e621e2c2cf03f1003e06a806500c2003c9708540869b02cc032806100be0d3214dc50b01660194030805f003a004414d812f069b35cc0be429b86be000a0bdc17b03c3019402f956682f705ec7fa801b00060d2c0de836b11a6078444e417b9fea0d2c00d806100be22ec1e4857102fa38fc08488d302f622e48d7949a82f7048c85f4003853601941e28477069a05ec14d8003108a211a1e2c34d000605ec423834b00ca018400d83c509f242fc97b8eb1263e2d5c42e8571209220fa1e2c6d3069a05ec42d801b10963f8440b87dd0d360d2c0de83c5293505ee410829b00ca018c030851302f610845778d370e0a47f2210c51302f61a5402f80610536060c9a481b302120d2c23c88bb08424fe44b4447980ca018402f84790a811a5614d9349024615b444b908310e9144e02f80610536060c03285132bca3b4a289c06500be11e6896847e88430d2c0d9806300c2108419d86b707260d041e082df24251086210829b0a26019402f847908262282289c4e1053510861a581b30841000e1a6829b0da60d2c032806100be219400188ab10b61a544179349030604240d9851309de13b44bc89670b221502289c3c100ca017c3ca87b30a2610042708478905f1b4c001834d10b620867fa94d88d2b1a4c031806107260cec4698399136a410c1c491710212061c742810112ce1a5400d904526891a5600e8ab082f7208402f806103061a4c14d838900ca017c7f9847e8007017c14d800300360194ab3400390ca0d34001817b03665364030806306760e4c8238aef10762d5c960884b0d6e4f4442e417b8b5602cc0bd81d71ddd05ee030806300060cec1c985ab10ca0d2c0bd882f25821a541e29486905f467c44b40038b56236c001817b26a223741e2c34d0696)) (q (ReplayFast.packedGroup 6 0xd5403f9087059e0bce8388e7a846f13ec750423399123a0c1c98355047e01fc843825f05660b6c0fb83bf0f2a1dd418181090fd100c611f86bb10fa142c32f8031069e0b64486898f210e0114064822505d20e341a08b591bd1032601482f32b6500c643e8981006208dc1f280c90692550411943e5846e00c432f851120d2203c3d983e50c56278c95b8bbe87cb0f944f745118a22302211bc031046e03241a480e70c7a08ce5a88b47161a2ce483487c3102d0326018823f01923b543158232846f00c432f823f0d7608dc83488190f361c241c990ef1d3912e625c91dc8e1308dc454870926be331a384c50b1d1641a440b94550f86280a11bcad928aa2932018c87d0062195438583b72a4a08da288c9f70a222fb2018c0310cbe214c1a490c3047e1aec43e88a907260ec456c8e9d0c9254943848cf295b351547708a3291533b0c71c48538192197c28588a88cbf08fc35d887d06aa3a94741865f07560b64843807b00ee030c47c88d68cbf21f44c0885312a63a0c1aa823f0cbe18ac76a8e6317862efc56c8bcc9dab2c2c58a8ad9160d3a0e1aa823f0d7621f43898f3125be131c32c80c31cd7242c03d90868cbf214c4a98355047e197c644823292a70d5411f86bb1d4a21f44a94c8986aa3224731c3551ab608fc35d8ea510fa0e4c6d5807711f25764aca82f122c938e6a2a8ee10c8a27026d5c23f210e097c15981f71d050cee11f86bb2b02053419d48538a1654cc11f86bb10fa0d5403f8ea5210e097c16d885d1e861fa60ea81848e131104061403180621c2438cc34901911c260e9850b02564a6c7228ea7236d00c6a99823f0d7621f40aa835500fe3a9471c803087cb1c245f440318bf6115443e8031147a28b442a89ef1fc21a6c276880f101a1ecc3dd902313022934735857b1c620e6c1ce852f03860f92018c5fb08aa18bc3f487190fce429c11f887d06aa01fc727908704be0acc16d81f7046e197c018823396a22d1c56c8b38806301fc1aa953308aa08fc35d85fb06323a0c1c982330e2636ac018886a8cbf2fe45f48ad9181108de32f80c283f713e443e835500fe34dc792900b03f610fc21d802f137e214c11b826092a71a4c174895311f2398a19ec4f10d760cf42c286871da93b9610081ff05261bea311c6c727c249ac40785eb0ce6188a288c4ed02261a6c7f0880f0f6614449f04ee19fc2203c3d98ee08afb179c2be4ee3821e17a49f04ad989da15ec35d8ad89dc3179c8114ad99daa1a1c78a8341072604cc56c4ed58d2e1aecaca861d084e192429790eb25fd38be2bd801a8a2317ac28844db86aa01fc0fd81c909b608ec71744db90fa136c061843f209d23a60e488e89da704740174ec785e20ecc1a280fd029a0e1401492b2820315a40804ec385e20d1407e9138867b1614278833d06820e4c0998d229d6710344a04eb18d7613ac34286892b2a0d1421381330a653a9e28582fb25364ea2028c5690d22478c02880f7109e560a752c2f52bc13a4635d93d11c6219241c98e909d431a44a35913a9d373f8440b873d0d3654cc11f887d038243fc159825d00ce01e40b1886b1d1b04cc6ff4e8b945a515464d4e839fb20efa73dd52d151139ae52693d11d3a28b43248cf4916706f487f86c71b7a205c40c88b300e61f743cd870f0b6e526c82c82931e110326801821713d20e2434982f110fa1aec11f834116b2032447c91652b291bae08791a705fd197e220865f19e50d1e17483470dd603d41a04e63ab2a4594aec4e61847e53b271fc2370412097a4a9c21712a538e642e825e9c6315ec2c146eb90ba1baa709c1bd0af622726fec35b20860bac80b8209042e306c34988fb11ea047408c8dee9bf723eca3c41cd839a3a0a6f7c2eb070e405c1ad8d95842e407c82180f7025135ce43a88aa989f0d949384c1b85d60d6c839476189f215b43b091c498270e346fe4061839601825b6cb430aee16146194b678c7a31625abc63d16d9015609c8054960704e42c283ea95e706e48c34aef87520e1c35b928925de37ec9084abd86ca2432558c56d221a1a04aa685c8953f15c444e419b83361552419c1bb1065297e746853e94b713e447a494d929a1bba4dfc0b503a926d605b81ce935b167c06149ab8d562534a0d49a9a90a37b24cfc685157925e675281d091e3378c478481b8752206ca5d4973961a3e249d447098e124ada031c59500c5028e06e80a292e306e44194517a81a2bca001c0030a2d12ce00184b292d3000c984496780063b1a284c0030a11040e00181028a0f000c28343db80060f6a4a6c00312990bbe00182ee92bf000c99349498006445a3afc0030ebd103e001840e928b000c709494180063e3a110c003044124fe00192e49273000c4df491780063b0a464c0031191244e0018a5e921b000c6f7490b80064472484c0032285241e0018e60841f000c10748fd8006465a47dc003238d23e60018d9491eb000ca9f45c980061722478c00323ad23ae00190b284cf000c13348e9800642e2393c0030e4d238e0018f2091c3000c9c248dd800646aa46dc0031f61234e00193869177000c4cf48b9800638e245ac003135922ae00194d68587000c16148a1800657c244bc00321b121e600188789127000c8d0488d800625c23c5c0030f1521d6001957e85db000c1764871800655aa435c0031ea1) (q (ReplayFast.packedGroup 6 0x21f42a18149121623e412f91cf0ebe05a412e433d8cd2122412e40c5806208fc43e86490cae196419e8e9d0b0641a41c9839d0736203c3ba85ad1bfe030c4858539018a15c432b889b0bf60f942ed84910c4514e634285392b29188e6a98d6703be022c43945db8a0250b430986d50cda50142b045ad806219242c18571047e226c43e868910d601d41959258867b195c1178031019208fc43e807928aa0cec34884f9067a176c30990d50c4637fc0a485ad1175188e396807903820e4c0878a248bb7195c11f889b10fa21ac86a85ad90fa51aca3e890b295d0cf6018822f019201e4a2a833b067a13e434883e58d76184c29f43858ebe148219ec0310192210c195917484bf014ca5740758cb2195c43e80c3121601d4843422f806208fc43e844319ea176c32c89190185032611f814706aa50d2028d54115f100c612f80c9045e014419e8719143a3f8440687bb10ba00c411f85ad0d2e287435d86490cb23a741c98eb105e23b0c6ff80fd1d760e1436b8de4867b097c064803100a216b412f822f00a2254c42e865f1d0508be0648051045e22a412f850b006208fc35d833d20d2203431188530c924b7c1f292eb09be26d44208bc090a741a440687bb1fc622a434b86bb1d3a52c41c98bc11d6215a42b085631ffe03f49474623847e15c42c186490c3e13141f2433d8192014411788a904be142c17d8031047e0d5419e8bc10ad230c4311861f07ca3ffc26285608c47195c7418355047e21f42b48c31233a39ac418422f80a2097c0648031047e08bc31188530c9216b62d683e490a741a440b873d0d2e3a741c988530fd227f43158a2c90a7160c2b88e9d072641a440b873d101a3f8c34b82fb2962214c3f489e70c56446c4ff49e7a23628da429d35f1d3a0e4c83488170e7a1a5c3f487639416288a311c07910a6043c0dc8a2507261a6c7f08b9f0fd116b626f866487cb08fc35d92df0c3a187c33c91dc845f3224028c05104be0324018945b0e32299a028c62304be0324018945b047e176c1f287190d7601442d68697281a2f7c54089e703fe08ba2d6cbe513ee2fb46048a91245a07fc2d6462384be0324018823f0bb60f9427087190d76188c1c98763219641a2311ca330d2e08fc2ed825f019200c41f287190d7641a440b873d00a22d6458387e90c4628b25acc6bb04be0324018871907ca08fc2ed8a3300a241a440b873d0d2e4d7c583c7e923c128ce11f85db04be032401883e50e321aec3b1c45500a228cc3b1405189c2149c02885a894673f8440b873d0d36235c3118a270372043c87f8a2502ca3b949f04623822a188a46bca4d02da32c23b1ca3328aa327a2edc6570882187a1f2c4e12bba21f41aa8e8300fe413c843844105b621148a98182819308fc35d887d069e0b64486898f210e01141f285db01923b5c3b182248bb70d3c16c9087131e011411f86bb10fa3a94741807b11f20eac46b80c287cb01141a7823f0d7654cc03f83470192089212fc23f0d7621f432a92930e160edc30e861f0bb613142259525018500c611f803104be2c1c4cf8719143a0f9456c499f933e2172583c25f006208fc1aa895310ba28747488ad9961618ac5a34a1d960e18ac59c485d962a18ac5a8425f8062097c38c932e84bf00c412f871901ce18f459c465f8c92430212fc65f0062097c42e90c3133f0d248ba485d8e322d4212fd5330d7608fc43e83551d4a01fc12f885d272a039a454cbe90c562efa119cbf90c562f0a018c03104662fa431e8bea846708cc0188bfd0cbf08fc1f24233a29200c611980310cbe22a44cf8cc70c5630ca4cfc697133e18ac77189fc933f41a440b87dd186a28b40e0959718d522a683488170e7a1a5c11f83e5115218ac62448a9847e28f408793ed037228940af82df07263a321f2d069101a1eec7f1869727a23a7c2bd839307c9197e018872d0cbe214e66a862b18751cb6681862b1899197e11980311fc2205c34d807903823b8c6298473821e45ca19dcc2f0c5632c203cca4d0c562822018c33b046600c435d823f00f21a5c83488190f36197c1c9832f1d3a0f041df864903660acca928cf30c3a19a43428fc908e609740fb93e1021256d428f91e08cbf41a440b873d0d2e115411f81d30cbe1cb451587e9821e4fb40dc815f05be3a32396d06910321e6c40b873d101e1dd434b85fb063222441e0839d0e5a3b8c3e1c63d14611cb63178a2d0fce043c76d872d0282057a32fd069101a1eec7f1869700621aec11f8eb10cbe1f0c34892670fd20bc46ff868b01fa48ea3f4c6970f7608fc67992df084e37fc09985330ce64fb23e1d209143a043c939465f847e3a7c2bd83e58c9233cc96f84271bfe04cc29a4079846601e41c98889144a0f043cb88111fc2043c5194079aa6608cc11f887d07ca019c03c886b1bfe04cc444865f0a223f8440b873d02c61c2631e8a5487cb0f9411988890cbe1444348823f0d761a6c7f090ff101e203415987750f76097475881f705fa19cc16f8dff0d1604cc07e8533084e48ec679465f9a06293466a8e9b0d36043c9c645118c7a337a1f2c03127150cee11983e520d220643cd833b072636ac74e83bf0c920acc67984730cd10f968ba823384660f94288862b253914461aa823f0d763a94018887d17be1a444cf8e7b059e096c9ff89448a172f343158c0887cb) (ReplayFast.packedGroup 6 0xd4418c940d0a0e15ec15a91b7293648343ec87db0fae0e743d987bf1fc604f2283c0d7167227a4076447386aa0d445ef8be9056a503457c42b589da15ec34c90430212138c83a88270f623a7c3dd911281db2afc3238c6a81a30a7c31480d7002221f417880d11a063114653880b147a03b45a386930692400c821838913d2085c10481091bd20bbc8fc847319c503b6a2a8ca681a30ad4178829f0d3218a406b887d01a2314c5268cb128aa1b1c5a8880f0d260d24801838913d21ecc10b82091bd22554177847319e1034628382b5053e1a6431480d70cd216bc178852506321c840e086c7290e203c40b85810f661cf43ee85b70ebe0d248218389021237a40af81650a2a03b40a090a301a11d7e45180208e430bc443e8a0313a21a4c1a49003071227a43e48217041237a451b847305dd19a675385af9286008450f4507856a0bc414f862901ae0d4443e8bc518122f7ca068af90d260d24801838913d2085c10487c905de2fc46f4847385e21af443e802b0316052449c838306821124817936e856b0a7c31480d70022202c15a8b0d13d24cc215acc2705f625ca14fc0d70022344467e8351053e333c2bd884118050a7e14f869101ae00441788d1119fa0d44601892b10fa1af40fd8a4703820ad48348b4b102e0d2480190430e7a0824084811d03a6057c0b28267004204cc2338e96856b0d440088c03038224ac834881708e600820fdc69103f62a8469b92292b590a7e06b801105e2344434b8cfd06a2300c43e8cab281a2d2c1a4900320860e244f48217041204243e48ad719d6141c15a829f280e333a15acc030d2e264c4958a47038241a48d790ff290e191c40b85b7056e0ad42c0857f22e61c8214fc6bd0d2623244a89165072606f4a8d91da81af004431281c30c4a004474c80d70c56189400885af1256008414f45af81ae18941a8801113e219a434b8ee2853f190c50840d78c4a004406b81c38c86324206bc0110c4a3a6406b875f0d2e0044405807f06aa0554315862510a615ec0aa892b1fc238c46de9093102e070c14f805700e60e743ee870f0b5e1f7a429c92b12ba22ca420c1bd1139202e178835500fe393c43e91bf0892413c21f83470fd35664a92475f86a20044312863d181519a63228afb13d22a2a06bc0110c4a18ac1a88bc7188e315406b86691409035e83488170fba0044312862b188e0d445e380d7186e1c662bd949a81af0bc41aa80110c4a18ac62391bf0726424c2b88577262a30fa010c1c120d2205c39e91df10321e6c3ee8697293616dc87f83c10b0215fc06b839b004119a683488190f36205c3ee81c10d2e526c32285b721fe0f042bf864307360f32311c2d50cd90eae1c383a52a6d0d461a8806180c20eac16c887d0cda475425e823280c30d4443e834f05b2199c33683df00c212f407484e101860abcab44351a3aa0d4416c866d10fa0d3c16c8917070e0f821a8c339069e0b644bc83de8673475416c86230cda0eac1a8887d097a030c75480e50671188e16c835107be188c72782af20f1188e43e866d112e0f7a307c4f90a9114e698d8ce28a1702dc2d244cd81be3f9a252c69110422382224c4dd09ca030a09ec13d1d3d0f962009022827b41d42769023101614bc298813d200e2bf21d8cd1519190d1e1d880c2867f2fe46928bf083d70bc40f54125824a3b4a19bc2f125fa07ae19f81ea8467139c061422f89f205a620f851e8193185c3079239066e4a2c86a4075927a1472018d0110aa1004635d887d047e00c444d80c900220d3c16c8347121a096c843804510d608941a085dd0a72398476b8fd52275004601880c9047e17ec43e822f00221c64028807502d22b640e082330c92195432b885d20d23a742c1881707260e741cd85710e7a1f7417882651bfe04cc29c83e502c6242c2db8d531aae359c06784a4846708fc30f92df006208bc38c80110d7621f411984cd13022172119c031019208bc0b48719002208fc30f844900ea014456c81c110fa4a4c4cf890b20d24e94334416990fa188c3f44075939218ac4e8401190fa260401880c9045e0bec11f889b0d7600442858697046601d43af92df0c3e1124266848b1f522f049e1816910011d7e00880750062032411782330a161a5c11f889b10fa1d7c5e093c310021a4427c89a3235a21ac91988f490032ef43158bde8ebf195c2458fa880eb08bc285823f006201d43af45db8d2e15dc814423393de18ac4f14075845e08cc0189069101a3f8c32485831a4a15c45e085010cae08fc44d86bb10fa150c48585db10d60cac03a401180221fa611f80310ebf187c224887d1216199a008c0110cbf21f4311c6570cb2242c43e85ad81861546273866c818b268c20f91ac802300c411786bb047e031496f861f0b5a0044266c5710a7a1332008c031047e187c22495790cf21a1444d86bb10fa150c0a4890b00220e4c1978dab0aa2096a008c87d006208fc30f84490192242c33484cb20d2205c39e86970bf60c643f4906910321e6c40b87dd101e1dd40088f291eaa424c74e83c1053a077c06984b5034a403c400864510a9004631185b7002218ac51e462383660ef47ae86df1ec116b6018823f018a187c22492df019208bc17d86bb0e5a01e4a2a81c1067605a429e834507262894a3885a482d308fc30f84492af219e4342889b0d76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x106417487208543004400d81432bae574443e947f10420cf4017910d09be0a84273887d01ee0d1e1a39462854309b489382a10ccd0d064208c8f0c8e2b7a19ec68f10fa175447042e9abae1a3c43e85f30d0a19fc1c2414380224b14008801b14d2050c3328713101619b41288253048e440410d82e900c219841a0833d0be50d06008887d0d0e19fc46e83411d4a03d436889b50c491c4e00881432202199453483f10cc2131c26492848287004400d8a6900c20ba440584e70436214c333814309be56bc330823b067a086c05285f30d0e19fc78a95e70e26482407e81cf0b1d050e26f84e70d1e21f435e8143028e052404080c311ba393c2f9832b8656458a429c4df10fa242a405c01105d2202a420c63f0c8203e2405c5f9067b100419e46eba58617e219ec33d090604548c641438d7a210200dc71d0036004443e888d002a51fc41084130dd6050c7f7880b0a3d1bae38e801b002221f4483888d005652ac209801528fe20848da867f0dd61f6e8af856b2a191d7e03f835504c50cf619e880f20d22b9238ec011258a00442f783490432400a375c5f9221e09542f985f9221e19fcaef45ef8906145ea06918c884341fc19ec7b30a2a463219cc7a70cc90c4e209875e8487037470840c9a12a143203bc6bb0cb2090c30e401b8022006c03b833905d20cf444480c92b820c4c504891118aa313448a869900c90c4e314842114a234143ed881123521baa174d47f10fa0d2417482191fde17d418985d7024a539219ec01100ee006c19c81d328fe21f419e871d0a2e17bcaeb95d1104200bc4548853140224144808b0b01ae30ca429d069102e1f74407874b293600842bd89fc8bdf17bc5008c2528aa2c2a2f7c12b20d2203c3a58021037a27ec2f78e4490830fc425285450be60fb44294517a0d2203c3a58c470042281219ec01100ee006c19c81d328fe21f431485172bae5744410802f108222a4227849b1dde3bf419e84611b4122a635e95ea908318a457d8bfb13e2043c83481bb22e6205a28bc1d302562cbc4208e45093706e40de8a3e86730b640c0d5bd23a901de008947f10fa0d5419c80772bae57444a0802f02860602210c6291a0a32440eac1bd2b2d01de00888bb003601dcae08c67116618fc3148c5880ef004445d801b067201dc1aa8517115222fc0ea80190bae17cc9a591ef07da02947bc8f711c3617f424d8583182a15ec60c41d58d8222fc834880f0f66113c7b884210bfa0b3c7c28e9d03aa562245fcc29281a2c3a28bc0111176145c5de4077802222ec314884106aa22a403b80190bae4ae42f9934b23de0fb40528f791ee2386c22e849b1efa32046308b2120ee4cf203bc44f1ee211642308f6b1b7a01dc20e48a987e20d540a395c9094a22a41f685f2917721f417488789167503465a48a98d2e1b1c40c879b07e2214cae78393212615c48ec907b2b4921ce31f80e690a717cc8a885f490832f5c31f8c0a901703d4093804f0e411f262d387eb1bd911e6a7e82648843463423c864108410756acc81d48f630f0c14543cf87260f3c8848e9c8ebf575c43e85f30d0a17644af472190fa17e42fa841911b90cf612a8081049e095c2fc959906791b4636886291442274c9af8a2e8da327244fe935f13f5127e24f864121e919a6347887d11ba099c2f946259b7a39740ae8eee830306040bf807b03a916be902887d0b03528c9f489171e6512962eb8ff8819330343148bcc8037004443e86bb250e4c842ea8053003603245348010848302dc0ea401b80224a1c99080530baa522c00d40c9abae52b412084a480371aec347841d07e2226c45f8447019214fa008c01b0022516c7ab4507a062560a008c3c90c560042271c90b0aa110be4ca86f91c310e76293891326fd0d46270904f23623a8c89e401b86a2006c14f42b58c924aa209ec63f141d006e00d8351027a1adc15a842f073a3342217c6b7073a18fc63542b580360d4400883c90d6e21f46f1890b05690046008862907350e767f0881710321f743cd81a88737321c31f8d0c86d3503468b413d827a0d4631280110c8618f464742b590fa19b44be84e50e4d06fe818958e8353526c0d4905881af06e47f088190f360f041ce839b102e1cf440687bb101e1dd434c810f27da3b6c0b281bf27c235dc33980370da20f9c21785890a5d006e06b801b053f31fc31f8cfe83f7478c759947c80370a7c34c862901ae0d4400d8c09134a26840fd8a4d00cb1b1c40c879b102e1f740e0908d0b6e019487f41fb81ae006c4d089a506a2302414f862918a61a640aa835509c500868c580208037006c15a829f0d32035c36388170fba07ec0e0836883f7283c31f8a48803700441a8801b05e207ec1aa82b5053e035c34c86291c2605544ad8957186a138e03f88b2856b035c09ec35117aa034631f8c048037035c00d80d1198e329c9af8b4713d2507a00dc0d101ae04f400d88d719a9006e09e80d701a2138c00d8a1f1c5e326a00dc0d7053e034409e84e30c5219a4283857b056a006c4e842b586920ad2283c95b004228b2271c35113de2f7c5f484738af649d482d908c827b035c068813d1962035c14f862918a601fc66a835118120bc41aa935f16a2410c1c489e91c7e138c084874d268a061c154413d81ae034414f8473027a384c64d413d86aa055414f869901ae) (ReplayFast.packedGroup 6 0x20343ba8fe3099a07dc2e78fab0c9214ac97f833f0ae2446a295d2a517590cfe74e92ff067e0e6429545cf80222bb457c885d15b2524c50e44cd899a0a9a295d0e317411406153835d0036133410382131f5614041538213040e006c27c86b9059e22cc00886c106da14ac01584472aed16be6dc8dbb08c23dba295c4f90d720e2c348887d10b6202430995692ae2238c29590d50c1d140643e8501088e226c124824b1ee211846de44cd87160b3c14784cd0cd914064a0822e878b25048e1435d854e16bc9f494a30cae0b4c1c7801b233622cc315869110fa0d747f3881301be03942d28637040e084c14583771042184c9da83cf2bd21cb4678857319a90d76a51865727d24d8406f84e8854f006c7ab835d250e4c841e2865f054d138e43e84e2878b4a1caeb932110fa175435c800323890d767ab9321043221f47ab89810baa006caeb92870832567c6b8932103ee0f140ab887d1eae26042ea801b2bae4a1c20c959f1ae24c84008834b0b9e21f400d95d7250e1064acf85d51ae20044280890b0cda1924265835d296e176c5c545cf8cae0a9a2bec2490c3d140694382a726410f1627d856b0f92195c1e28561097613149b843c5a6ba50149b8435d94ea191c5bb434b96fe191c53e40c98d3a1e34524869d0f1a04f200dc01b1e22463400d8e37003651fc99081f7250e100443e898100220f140648eaf0d8e203c3d9902306962e52064c0111d5e0324339835c878b21f44c0932103ee4a1c02985d50d1e1ae4469882305be2b941aed06921c2120a1a5c0c927de13b459e433b8c82039a153c667048e1994153861e847329c43208b8682af4fbc241401b9166006a03cc7b1050d01461c38ec0803700440288eaf003608e403c8c5316d20d2c5e288650d8d01e611c801b00a2004403c8157170a0cec280880082af014400d823902ae335446b940d0a2621720abc051003608e403c835d04de004475782cf0d8e203c40687b31fc6055ca7d861717a9055e5f4895712b6055c668435d80222e347f0880f0f6653ec5bc407986961db41e28078847318ac00d801104722d5c1ae833b177a1406167861686bb18ac5b380510afa18ac9a042398c56006c028823923fe18ac1a58c3b18b2306c27685cf28ae2c5211cc62b00220d2c5b8401b8e66006c1ae8add1cf63f947ee864910321e6c3d6401b847237bc00d82398e6601440088eaf0e3a299c363880f0eea20d455b40798022335419d885d00f23cfc5d6401b90fa304c16c801b0cae199a028c8b300a1055e7f2930d0c9a1402028c79d00a21a4c0ab838b0d72004443e8211059e0a3c020825d04720bac30c804911f618448f3489f81d2259a432c8190f363f9440ec6490f5b434caac479d82ae144c02845019fba20643cd8fe5096a4f24aac81a52189014602885010676217403c87ad00221e745d647ad802218ac5b8879d8d3a0b84936450180a2055c3ce85010f5a1a5c50f878d16591eb628082cf0696207457c8617a2123f92280c011059e1a5c1c586b90d8221f457689dd170a044c9e193e1173207dc2808287051e09a4020826304ba0db41e794a327d218dc32b861701be454c41d854880a3014419d940d10b91db643e8abc80a31e740ab87ad20d220643cd880d0efe3f8c407877502aa09bc2928051261a3f9425a93c92ab20694069829505761db439888651146227c85a4865a0a256dcad4405182ae1e741a587ad17be014440ed069101e1dd441a47ad80222bb4a068b8486970e2c1a5479d82ae0e2c13785fb002218ac1a59069101a20647f1879b16ae1eb47f2930d096a4f24aac80d3052a0aec3b4879d0ca718f432947ada0d2203c3ba8801106a01421a5c87d29464fa42d782d30cb20f3c44b83dc82af055c3998adc82af0d2c0ab887d0e6637f4008871d0f5a2a249ea89c48f5b004438e8641180a4f54524423d816a08f4ab4434b82ae21f41a5435d80221c721a5c35f0d260bac80190430412085c08c88f91bf5055e0ab885d15ba0044315834a82af0d742fd87ad0e66055a3d6c393103a3a72399c62b20590d76399835d205a1eb2399c35d10c9055e53380110d2e1c74170926b1cf61ccc9e4839902ae491a432c62b0f5b299c008871d05c21a5c94d926a86bb05542fd80110f5a0d748168b0d0e662da23d6c1550bf60044315835d0e3a299c399d069101a1dfc7f1880f0eea149417093ef05fe39ec9db930d2b5240940d795b70e661eb238eca770c822ea21aec36510fa0b64336866711720f7a00dc38d06ba21d40e388648023004496280110e3a006c43e95d12bae51fc0178821076e51fc13689010a3a1b64a53490181ee3cda47ac3b328d917261db86b70ada172203ec59b039e01f41ac48e1936a171a464c4490cd922fe4cc825c917738ec44944e389c6030a3d3c7a722b21bba459c87d1301214e2ea92bb07da52b207ccf3d01f218fc546480b84c60cb412e47219bc60edc389ce8901851b4628288a8876f0edc32e92a8870b16748b742e9882601fc8dd910e828751fc10d802e80c32084150401b8022006c0a1911f05b613848bf887d22020ba41c280612206132426dc1cf0b8d0e1626d835085d30b6c4ea80c28287004496281428543250488641438286004400d82a10cca0ba42b6833d89921702174d1030ada0ba443e947f1042575c19e42e9802a)) (q (ReplayFast.packedGroup 6 0x354209934d0d82006c48080c900fa035c0e981f5037219044dc40d78c8229b206ac07d014a1154480831300361b0c40780d509fa233c46888cb175e27845c88e7107261e1c5d2854f176e035c07392990c520bac839821d04d621744cf47878e961f2227ec07d082f18f4a3740d5a2b601f60528901003601f4209934d0192035420b89990c823fbc54389bb1066296220bc6c10192074c2098fef0bf20db40fb8ef327de273a0facef31fde0db206ac01b014a01f436089010192074c8478ef306da086401040c9882613f42fc82551f0501f6064855b014a1154480831300fa07d46028a491336265c06a806519fd07d606482f312020c4c05280c900fa115400d86c310321e6c40b873d03ea423c1e383c1072a1e1c00d8139198a058c01a86450df507d64808313014a032403e878701ab13fc00d81391d7901f622a8a3112c2258c5f581b92792019466f807d1991032620b86c10036240405281f501aa0db418986c3101e1dd44ab80c903a6241c77940c9901203244e849579672498c51644178c7a07d206ac3910422105c0a780d5132618f44f7813912a6074c4838e7e81ab08441c889570c7a04f420b814f027203540e989071d01035606a8109037233124abc45506261b0c407874b12a618f451689570f92331a0fac1f50d820db4052945b131507d61c88211082e053c0fa957512a6074c8478e7e83eb2404052821103ea0c4c00d86c310321e6c407874b12a6423c30c810907820e4c00d8cc514824e648b841f58626006c361880f0e9628c44b28beb1ce20e4c8b8929905d618640c38fd704d608740848125268a07d420691fd1991267e1088da5133d07d60fa8820933f47f427e8821049e07d613581f49333190454149938c7a2fa247ec0e7292e191c47e40a580360294360836d1f05262e0e9908f1ddd261e31f94e292e72dec1afc64714f102964b9835f0036261c0e995d1014a575ca3f8f0b1c5206540c88e791dba023c092498792e615b41c491a492f3074c4bc4951837225424b9c973130e074c00d863d120e3c2a4c3c1d3003625e68478f0a92e70e2492f435fa58a1b041af836d12ba074c4868eee92bb1a444adc56d23450d7e480835e92a70e4492f48fda4c2284a2fbc391082e23f42fb868704390fde22783f70a3525460bd8cc48acb008c2b245dd979255b20fdc84903f5003e2ee800e92873e044c0493d9eee260249cc0e922ad24660438df8800f017400346cd81e61b3248ac36b02fd1e2e6d8878a82d71abc0b549118d52262a002c46100090e7e01c839e8347034c0d14909a4fe242247ed27f11f9238e79788e29157533c455490da11e18f4483d3e3268e2ff2482c63f15e9240645288fb8d820db400d8f8291f304240b248d7803632a45c38a230382331245fcb7b03724a02452c8a5059e2294108861907220a3c985866c91731ae422184f92aed22ce09c89872095226e6ca900290cb327409c8a2290bb1054206812510424432420c4430d7213e48f391ce901313fcab0464d8ada1932400c12323890a0e141921489ff053c27a84ff22191f268c580648f631b1c87f880f05661d2ca11828e8f5b0e3c1658c4e8e2706ec2db44fda21e13f48fe4185830a03d40c14549949a27741cc89ee8043104c2fc401b80420b3c33680210716008400d87ad059e1c4c27284dd00f215248934523882a013c29147ad80420b3c3d6866c896720843ce8127005e1034259479d8f3a14723d6c021003621f47d5865908911e7658889408a73438c29c478d9b123f5c143476d813a3392396c2cf07221cb438f47339c9a0972396cfd7042222fa389cfab0041185e94d8e5c8acb0e2c0158015115609a4061426584ca15922a4c87d05aa224c333407d89c20cd4293937f06a201f2295c36d16750086010801b29ea21f428bc97d0e25136e2f986850a910e76449923c86271a6429541c389c20e72010c01b0a2e0084270866d22fe440c26381c32b32132416c84da8387138482740f983863442010cae50036145c396801129aa3d5c2098fef0bf207dc30b831300221b1c407874b0036115407c93d702ae210401089e08c2f3d5c00d872d2bae57448da85170fd221f48ea82d9205e19b426e86168e3b0be438e472d803621f47ab918d111a51fc17c940d09061c761c48219055203dc30c465f85b2098c13087d50caf0abc333464d8d72110c27c91e72385140e01585032aed145e45285168c571ecc811918c8c5318a453b863d14f118a632086451751187e1dc82eb0712400c8c8837c8a2f120c00d8f572956145a30bc3871ae50f8633391310cda245c1f0460f8ae22612220c4410b41173e1b292788b2329c43228b8486bf0e4438f8211059e3f5c147825d04b60d7c020452b8d361a745c743418c8e18fc56f42a78b221d8200dc2a7258a006c1e442a78a02006e00d92c5054d006e00d8629068112960a284a48737045492b42a78c5218ac1cd801b854e3c4400d44cd899a3f9a00dc01b079114062808a930c7e2a6a280c6410c8e307a269d2451fd9133e7ee88190f36205c3ee869d20b206f41ca839721fe16dc26984cf2169006e153801b10fa0b3c333866d0467195c32c823280370a9c788801a899b037c145401b854e006c10884cc86bb1a4452d433f8082097200dc35d0c560a9c459801b0022140475786c7101e) (ReplayFast.packedGroup 6 0x1ce34e801b0d8a203c3ba80731a0e18fc31e8835163d048e048808d051a0a2a08cc0650a2601cc00d82e880e72574038c03d003601cc7ee881710321f743cd807127ae06f4a4d9281254215c40fc8ae480e301cc7ee880f0f6601940918219043e01c431f8119037a05ea08cc11918b905ee1c5821f0d3a05ea10cc03d00e63f7440c879b102e1f7400d863d0c7e20a40de949b25024a842b881f91919048e962812283f30e4c91b412380e6006c176826f0c7e3f7440c879b102e1f74407869d024618f463b8c7f124e248c82c9379037a526c1cb83950b6e15d489241238eea478c084905127ed01ce10e92c5253d01c60918070807b086401e838503f201ca10cc4211ead07e61168064823f08640fc41199b4a1864084811f0232145446e93a6807b01cc1c48065007a01cc1c285130d3a006c36288170fba20347f1880f0f66190431f93d7231a2a8c0de949320ea526c9508ae5021215c41c986192602464c37a442180e60f962898064870b019482980728707104c6d9851e85e749dc811407380e60e0c17980730d3a006c362880f1d8a07dc320863f0bf24b14200862b15450bce03982f307074b1424142f380e61a7400d86c5101e1dd4762905103ee04241798315a21a1a142fa42f3807a006c76281f700e6008434e86c5101a1dfc17088690c8218fc1798c691236133c60a42f38d3a00f431f801b1d8a07dc039932100421b1440682f3062a320463a85d1063f13c4a2143158c7e190434e86c5101a1dfc1708869102e1f74407874b2936462c2b984cf182d0bce34e803d003601cc362868f102e1f7488d831f0ae2526c9eb42ed85da4fda039d3f700e60bb6a088d0685770e2c7898383128104ee1cb813b064901ce7ab895d007a01cc15d863d0c8210cc43d8acf10ee133a15dc073007a09bc15d42c1a316133a15dc63f0c7a0f244148923124e133a039c03d003601940aa845500fe3d5c13782cf0d3a376c7af80cf00e61c5c3b782bb072a0a4426993f6845b229410c810b06a217e400980270839077e1c58382821721e410c88c2807b08b401e4071921249fc10f85f715923d0420c82ec807b00f40328513284900f6038929f120a178400d869d0d8620543f2880f0eea203495281f72642414401e86410c7e2eec46f8bd117ae174421694430216182c27986f703be1d52038c065003601c416082e98d3a1b0c40789050eea20d45e742c1a9560ba2038c06500360bcc18a826f08aa055403f82cf1cf2376c7af803500e2033c160438385ee09ac7428382863f15ac8d1431582121a7400d86c5101e1dd418a431d89f6568419843158c7a414457c413d8c7a04f2101c63d13a104a62b4913281af48d4656406580ca035c1f292c512e5035e06b8065130d035e03292c5082d02f681893e480cb04a410180651eae08642fa85d728fe3fbc27e94e50c31019606b82030036019405e8978854f074c78540bd866a47141538e85071202f2189cad12b2e2ab2101c12900361a7406b86c3101e1dd447e412981ae01941c5831311f6229410892c5062a0c74094801b0d3a1b0c40c879b063e190c6568a490372080a18fca13117e3252094c21107161c7c34986b51bc6207c8aa865d06ee211c30c876d0a0e04a218ec2110716006c34e86c310321e6c84793c907820e4c18e8cb914aa04443d8431d8d6a44cc379859d0add0c5634e80d7062623ec4a9908f04220e2c0bd431381ae4b149ce40d78d3a23ec06b82190bf2100496283130c8218fc8c68421022226f2189c2190bea175ca3f86410c7e21bc0928618845b4b1410ec6412b85080e7ee88190f361a743d89281022229320eccf8723e60e120bdc61902121ec206bc8fb0ab6229439640c9a5364142052c45b1b81019603280d7014a2e1c4f0816d1721029647d88a50626035c032801b0d86203c3d980a50192327451881110a2a10047f740c991f6029410c80d700ca0324a8087ae8193086400d8a2312a22f82052c0d70192526406b80c9114e006c47d88a506261b0c032880f019202948a340c991f60844452831301ae019400d86c3101e1ecc0ec8203019230e4668840702f61452064c06501ae23ec45281d90406006c18986c3101e1ecc0648a0726c62922064c06501ae23ec45281d90406006c18980c88407006c18986c3101a1eec3bf88150fca32b45118c9d185632cc432842d0c1222cc29a86490dbe0e4c2b886f51971076603280d711f6229400d83130d860764101801b06261b0c40b873d101e08441c882cf0e3e516c7eb825d1e76019c0a88ebd063a0c7c7c8821d06ee28c46648315038223e210ec4ed0272201452785cd1491080e1088c9d0c320424a2d88d683b3203c3d98be113e649d45f540d781ae076431f8b7483b3006c06b88fb114a1d8c0ec83130d86203c3d9821d0c51076617d826f04220b3c38f8fd71e3a3cec7af81d9052208b43ae87070c7a080a3b1c0d700ca1c7631f8b728a9f18fc50640d781ae0f9496286410c7e2a8a27ecda50e3a22321f2c8fb114a1cb47ab40d780ca23ec06b8fdd101e1ecc3b1821d1fba203c3d9863d20ea042432086190422271210ec3e51fdd07d632089b681af006c09c80d582a23af2064c6c3101e02963d9927480fb18fc5e8406580fa029422a89010626006c06a80c901ae233c46589e116c601945d240d7814a))) (q (q (ReplayFast.packedGroup 6 0x31cc6668bed03aa30ea03ec07d17d51d0696285ef808617ba396c01b07bf0d547c143ad84b60eb439683df04b61d0416e81d112491d0616c875e8e5b0b6439643ad875a1fea396d11f07bd042e27c841111521064208810a8ac73d8c436856287bf0b6412d87410ff61cb494483ad07be16f4336475d8b4e56fc264866a8eab47144d184f91c2e22a40934741869e096a396cdf11fcd1c7e02184828e0f1dd4a4046ff897a449a37bc1150cdf19bc99586c28dc71674a7345878376161a12dc03d04b617e42fa95050ff60b644be866d0bae3e94023847508391b7e36c85c284b700f42fc93210ff60b644be802128fe0914108836504b51a760738b7b24c6284a19ec4bd06791a6e552864118f11436286918c8d2b15dc0db463998ca026455d4613835e1bfa23dc613138e11ec1e4462b9046110218dc6c9102e0c6c9eb443d8caa10f230fca39090e285230dc4bd09761bd230cce4d164605f22adcbdb181e121c5fb444183d245a2141c04b050510f635992912802110430d43f398ca121c65b439d873a2e4c3528bb0873b1a9c3548cd886c334040de8c0686b303ac2744043914a010a1a4cf4f18b5084621e825c84131ef42994125aaf60d62021c3490422010c8378124827f082409f42ad855a0e72108d513024b0d24092855d04220e442ad40bd8a0a02f21a4c36106921cb2039c24507e601ca304c63f14a50d861b081250ab917de6e288230bbd16067008e151aea382c6f98ddd1c3d0a5e14c82971e5112667258e48824b04942c084988b63379c56e45af8e8206222c0c35b069200f22bcc1b9033115d69b694028adf4db46894559a2d631da289c03d0ab9141e62b8c21090e31021afc55923e9056616a825c812b02540ac8d6e85db0d7c1768d8489e748bc4ca866488af48ac129855080870e24021443d808e122447244219b32141c77443ff88422b821f2c63d1a310c46340867f07fd0c1631e8cf6823f1a8c3719085104d010e021811f0a263d5a175c2470ccd0a3622b8eb51f3211747c942179e3e0a1a104c209042e32ba11ed25124dd085e201840719150826202840718c9010e02182eb20e6226a092c35b007904760dd81b917fd010e11e82170412010c1ad86d307ca094c1468311023a3694092840d28fa13ca146c305051a11d433643e585d60c446d28693024a2084206843d07ca11f211ec23d0ab70b3c6694535948606f44fa430f839e4dfa11ec043061e1a1c8da8f56808708f402180e304c30394336423da0060824175907306b6187c1638261047a4992283c45b1dd513f68b0931089e706348fa44d3893627c2267ca530c7e285224cc0111f05124e87c8cf0887b103421d847c8867190c64244218c8234621f7caaf0c82324a1f2c43d07f21afc34543cd9996342c7de857319c10c5e31e8a4a808748ac0408043062d0e5e067839e871b44dc0ee435b86b60e348e082d91b4a0f821cac7f90a850e16a63802b091d08667e182191e990e0e2a68dd286bf43cc0ae815b1c690ca60ee9145043d0c760c98e28862b124c24c8e6486273ae49128d8c843f087c189846308ca376a189cdd508ce3f2a176d2bf1b1d0ba67c890cd2b55087610e92048583204c336428d8652147a116cf0b1bb6056c75e421f9f3e3e642348dc8843b49242c042198c723f420fcc0b503a1063e5b68b4326263132019c035006637aa08cc119031e11a42318db6831f37042328f6c82f716bc6e08f7f08be3dd2094d27502225072090c1911d9904667bf8dbb08ce3da2080c6b70201042e46e886b2519035e27d831d07de159a032c69b288d00f6032803d16f60d7c9628065007a527a039c2af0de101c608d812111b9019601e8987258a105c01ec06501ae01cc01e9251021500f606b8065007a01c40398881021501ce01e80e705c2046434e8065003604a476286c5218e203c40c81090eea1e6c0bd827924a2191caac8073156232520bdc03d01ce0b8400d869d00e2431c0848ec503ee046406b8115062a2ae208cc11901ae047c032412980e200f4a4a4119807a01c406b80e70d3a006c36282e1218e04244078775254a07dca4a88170fba046413c801b26f24f5a08ccad1281a06f455c83830626140206bcf5700e30f94038405f8ad2017a038c03d00e24b1434e801b0d8a203c3ba80e7106a035a038c95d258a01c2039c83518c501c601e807100e6046401e80710716006c0738ec503ee1a74362880d0efe0b8443488190f36203c3a5826f0d82320c0de905926f24a041c982b305823254385878d183d046634e801b0d8a20643cd88170fba190c67f81bd2502345435a81a880e700f4073869d00e2006c362880f0eea09bc08c864300e620d465641198d3a006c362880d0efe0b8443488190f36205c3ee880f0e96320c63781bd20b24de42d885b7072a0b042bc83cc80e700f4038869d00361b1440b87dd0c8633fc66881bd2a224f7c6764071a58a4e7401ec071007a019409480730d2a046434e801b0d8a20643cd880d1fc62b9440e93b6825301cc01e807102521a7400d86c5101e1dd48c68835090504a634e801b0d8a203c3ba91c5021241442414119843a01ce96280730d3a046400d86c510321e6c4068fe3101e1f1c3d9803d00ca01c4094817b0d2a18fc31e8c77191a4a049db8635031e46020bdc06500e600f403888011a0d) (ReplayFast.packedGroup 6 0x43923d7d2ad22c2199227ec4fd043d11663d7845908ce36723e4c36524091f1e2bd84ed1d3e554c412882b0f661f7497990748523110c35c91e6800b033c1488004892714e424947b1912228aa25cc21f09724c423d7cef508c2366a3ced4cb1de1114690b8451132a2382154c18d05511e360dd81b9178508c6228844f016e08c2290c521089d1e1e17a90368edb18048bd47638ada17123aac029002a0892389cec913611a9670b92ae8d3b3f7c742910c80e346d403891108cdf192c073409f8d7619bc943404b8096027a34bc2a90db2159a337c23f10a50bbe2f985f500a60bba30bd035033d17b608a8cb68b9f045455d453b9bd6392c13b8e528a43385c5a443fb87f6123a250c407162d0f5e17a80f507ad10ae02590ac883313b4352867483e307c410b4349869234721ebc23f28650cde35b83b3066d0a260488288876320843ce4369a7d222d4a51433f8596173a14fc0430036430c321810b03ee18f47628b7a837f14840dbc04f2282049a09ecdc51205042e021813d04b6042c0688bd5053e31fc0de8b1f036e004419f8c8d037e31ac44e92a10ae20f5a0dfc0d104b6042c58f833f191a06dca068c5f0d223d5c1c581be867f06dc008813d04b6042c0688bd5053e31fc0de869721da4de440782f109422aa419f827904f6283c1aa8e0323a63b7a14fc04304b6042c0688b1f036e034412d810b0022106437b8c5e81a3010c0db86470c7e0344085813d04b60da41d88c0519a2345414f83b3037a2a7ca0943b184b604f40858c05076210ac14f43b18216096c5678e13157d0da631f80d10216096ca058cd11eae4d7c1c5925f1959034602180d1027a00f41b486910216096c31f8f570716106467f842b076206fe38881bf295110ae00d82f109411066348856d08310da6085825b06d2502a068c13d04b60344085c1b705e210ac1ec86910c86004409e825b0c7a3d5c6418bd90716128464a91a3295215ac0df86b7021631ba0dfc3b30e1606fc0c644a1837a0e2c34b90ed21ee4de4407839305661d2c89c828f030e4faa085c10b1fc110ae1ec856d0d22096c20cd1a31ead0f660218643218618f4a068c62869f045418185ed20d50b5e3c087750bd24a920dbc03d027b096c09e82d7036e3d5a16bc2d7027a37d420c42d784b610ac7ab42338132121c71341b7a492260209ec01b036e04f412d83b0827b0b5c0db823304b604f463f841904b6466c63b857728ca21fc26587fe867f1d2c0dd810f03e6067a09ec23304b606dc021833f043a0d9409e8872867f0b64119825b036e0b5c8768647102e2b3c3ee834f067e19b44e284cb0e250d3e54c948f0ae215dc4d48ac6867f0b642e741b780360cfc1ec853b0c86128411982cb071e285c9308b7f26c20a1c1a781b68a770f6412d85b087b343b440787750c7a190c20c83d909430d9410e43d9a6c2219c0218233036e0d3c34e433f85ae010c1198b27008643b44068643067e3f8c16c8b1d23360f6216bc4a104660d9416c927905ae3f9a250c61709420d3c00882330086096c3b1853a8c2f12841a7825b0cde010c09586168cdf010c11984a100221d54a6e880f0e96190c58e89cb162e0cfc08881bb28464d82250c01b0942010c12d876d25364ccc3378b848edb18f43218c6721da203c3ba869c8943006c02184a08ec74d840db886689434c8c119825b0d8a203c40b874b0fba430c5a389d1163e4a6c0dd84a10b6d1d7e0ff80991c0908ce1d582328eab0b644c743a5869e0e9229dc53b0cde451a19fc6450c86297216bc07b05ae098a119c33f083249249f4823329450cfe16c841910ce4d84a2d87ad1fae0cfa3a0c51d00ea146c91981268aeb17842ba40d78ad6035a368c02b0da11cce34894cc8d9b43c481f46c389f21f6a34ac7051d8d040e04781028ab3016436644ab808644ea252c5d5094912765778d3a88d71a84844442b90ce3f5c16c873326c1106612d8f56836f4814799900901b6212a09ec29f06d2466c20c813d0c7e06dc2bb8c768833292434a8cec874b0e9479943d996363494a0b85da875b03947f342c9870e0b2443a83d88637549c2ac425ba64201920f5c67f1d4a23720d4d4cb12d1019612d806503d6006c36488190f36205c3ee86b7075a4b140d495c483d701943a0831b04b610641db86b71e720ecc763941503d620fc126866c8833096c79c85c886370eb418d806504b61adc3a0833500361b2440c879b102e1f7496281a983524f5a18dd2c52b89042e40c879b102e1f7464181a917b101963a08021075a006c0858b530d86205c3ee831b08321d7c0328401085632146488c23085a4154a3e8c7c885718fc24e8c1108563422032cb530d86205c3ee875f10321e6c40a87a90eaa32546428c9117ba24dc49d8c230c8211ac032949b20b24de40d884aa8eab18fc68d8c591fa6342220cc31b0e8215b434791a315c90c6e962801b02162d4c3a08021047a17d42fc86c3101a1eec40a87e50832237418d83418ad61d6a18dc50106821d5418d4341868218fc3238ac32b1a2b2a3adc18b01ad1d563208aa326d62aaa18dcc8f18f25634637410b82164b14572410ba58a010c12d83ad00361d0401087552b8a0c6c08585f88d3713e44af431b90921d6c18d93d70aee1a6a3adc31b27ae18fc323857715951d562b6875b0ea91286250819e8ebf)) (q (ReplayFast.packedGroup 6 0xb1c79182470c0210bc0908eea848f3b3c41a8ef2839304bc05d803308ae17d42fc85d7008e12243b1841c825f02ec27081ca825b010c24f40bb825e45fc88f84c9054a04b433093210baa091ca7580ba825b04bc88f82b322fe0a942648e8900664dfc02184c1127a1664373889309c60d4481f80130046009c046812d0692456412381f704a220f43b68f26825f1304097859b25c64b140e482651216028c128825b04650996260812f258a25f4971893d0cda199c41f86f909a608cc6d88f3900790726097859b12fa2192097c1c9017704bc05d85a8839351fc2cb92c50ebe0724336866709ce098c061865904ca1b440c6834684cb1b2c962855d039219b42dc868f252a00f2131d2c5047907269628597047a242a097d551222a20ba019c033025e16f4489866d10fa09447c1412f839616fc3d581c9025e245c34791a3047908ce43e8883136224d4119897a825f072c2df868f0ff21eac0e4834300660dbc26f812f0cce211443e8251207a098c01e871284c721f41ef41cb816619920e4c0310db2170427084df04ca098c0e4947f258a1d7ca318967275a50e20e4c307025e072c0e443078db21a3c94a8031039d098e36c85c109be00c40978033060e0f54131836d28fe4b143af922312ce518a131c3d5025e0d540e4c03d258a1572097c12f0b7e1b4c2de868f1b5e4bb481e412f8cca3cac48980b2806747b4021812f0cca0724097803283930724097932104c63cd44894263825e19920e4c12f04c6072433283499126096c6fb412f84c607242de85bf025e47ac12d84df0de61bbc4a6884b0cc61bac046887d0a9504be2df85bd09c204bc132c73703c31fe40f0412f825e138434e818d002a5752097c26304b64c84132812f093109962df85bd04c904be16385bd09be1384a2f855119f6347c64b84870ba216ec0978bb9061232ec3b083488b77562c1a4c99506923e9a2a8c1cb0b7a16fc16381b30aa2315c6078cf70b762ed4ac5899519ba161421683551ee516ee4c293f90b0a04242f691c319b915460e481cb0b7a0b1c2a880b91a66192c0d9863f18f616ec84d8b7c8b773084ac5899518e23ee445a83468aa337dc061426384c6459c16c82638aa216ec2fc866d0912098a2ddc35b07aa1eac33585bb23491eae3478ff28aa315440e7476d9bd6397c3d58e5b0eda39622ddc5bb00651f6e34791f68fab07943af4769811612b40d1475f8fb609b236dc05d03450f861c3868f07c118e622186b90f4a22e2319c04315d118c671a86011c5908d60de823484070ecc178946c83eb039c10180e7258a07d2317c02d00320892311d241156a4b1499a46178892188a175c7d5055e0baa2a5ce091105134e2648e66898f16f477841a38ed6068c3b444c38a96088a253d50b0cd9126ea628a28892f0f3414f849281f704ac09380fb0a351246021812687ff18bc429863087cb34f436d438d8caa52d2194c59d28890c5624d84d2861313bc08a9134858f0ffc96283e51a1d059e08792630376185a09fc38d043d04be353869f177102ce0218033861204fc05985c70b8204bc08583c3058e362c2b485270b564404018866d062a0ca406184c7003600cc7e78fb302564c940b392fb10022022194c02310fa3d0c73c43158986490c24885f3005a00648094309827e02cc2e385c1025e042c1e182c71b1615a429385ab1436014c955841d07da00ce6f58e771cea360473984a70066125a09fc2c7025e042c6c58527027e014c194413f825e042c6c5821e8167149c16380b30c7e0c52097c12f061204fa18ac0e7022a30aa184c66d051b0944369413f825e07dc16385c10ad2149c18485e1027e0c543198c7b051a3192319c64306110c5698c83098932149c09781f7058e17042b483150ebe04bc0fb85270b8e06cc31985270b8215a4163863910ce04bc18487b91129219e6528c7b0806310231cc12f0b8215a42938639194a045418487b90a2918e6293812f0b8e18e43afc11518ca18fc2f6463983ee06cc18487b92b9618ce181877b0e9e067c10a8638861307dc1844315827e33bc657828d89de04549c0412f858e149c09791ed0bf257549909137062904be2e3866d20220b6409792ed039d04be2e085c70cda0b3c8e982c70a4e106c2b4828d098e4064097890a862b011c0ee959c851b0a342fc8b1318a2308454e813f0ebd0b1e2e08569062a171c2008867039218cc08585270366516c88f92ed058e413c26380c3126a22b44a5897b110604544974315a362219a097c013004624d4456894b025e045418a48678b8e447c16d82d9039d18ce2e3911f2022219c31981ce90cf447c1528251209e131c432c4e31f0514ee2bd92d91d3d0c4e25d80c284631154118956d089e2654015814f06251266a2e80e6812b025429d849890bb005c498485380220a7a423c54b0b4520d60c88e1c8b9f173c535482b8d460c8cac2906090530b841cc9516903f070483248158eea1ecc40a481d8f661dd41a7461b870e0ea4336866707ba2d3430d865d113d1e2e1d482d923aa19b44be878a9013202454a9341258a30d240ac2ff0ce65182404c641187108761b3821c87c30b641f09294900314b475e47ff896200123fcd405096e4f9a37ad3b3091653f426186f48787036c1e145398db24e3a24dc155093606ec5fd4493892614e466a47dba986) (q (ReplayFast.packedGroup 6 0x4aba0eec1dd2ada087a154c423221d0a9601480152062234a118c155027210b41188ead09ea39ba14cc63d19ad0a5e08a8cb484ff21142074265a5c60fa20d4c6b707160ecca53941503521bc20edc56d238a22bc886833d09f616a20c9c4f923cd014e02984aa8323023c0468edd1c5206440c98e7883233e0c29281911d7a02447a68333065e0a5c0468e29063242dc79d8f1d0ece076a0c8c08d1c5202447a6808f1dba008c7c18319254e1cbc3b282651cf209fc1968f910532076c0c88f1d220a3c2a13fc08f1dba4a9c39a909d01223d3484c8f3a84cb023c76e808d063902ce88f917f09c21b4c87e8257024a02ca12fc04306d9092e6f183b70185091e00886c48437378410d856d0bc20bec10ed2f50e81086e2f092d1043a106c16786cb0cda139c21286d921fa1144988804119ca020205dc4590175075609c8e32819706f408a81d520ea1ee43cd87510efa0f1c1e0939701960c0a0eac1d5080645e20f5c0e9098d03560aa80d483c31b641af41c9a35a1b0a0dac6b70d2904ee354813a80ab0154339953c83070f24962850082ff0044876415b8ba210620a9c27f0cce1bfc336414f897a15920a6c6f70c4504be10a91ec825b4cbc962812186762992080ce29032a3c2a077c44d0bba46ea06bc38f05a613349f4405f8b2a4a4c02f40638ad247c202fc05f0202496c2ca85691356035c090804300c6496c32d82b1112623a442280e10a55035e02185950ad2035c0774121808616542b486f301af1a048ce40bb9dfe3be422d8da2808b010c0fa403387560a7a018c4130ada41f402780fa804f00c42b48033239201140188569017615842ca8031017601147b185690ac2164cad38fa90d1e497401980272432035c016802b0032175caeb95d50be60e248d1837306e23d0c133890b0cda199c41f8659055e1afc369891504aa127c72840d7806215a405d80450ac2164c7b195a7121619b4333883f055e062ca3f80bf04be00ba022d3b30089009e01392c520de157205fc5f90be6175c0a140059f1a3d546e18f8b1e5212b400240bb89f60fc2022c0310ad200cca7e94050b89009e013825b006215a42f986850bae213cad38044804f4b14013825b0be202ec00d868f006249742b48033070e00f4178928b017e09541288249223e19b4333902114d20784269814d05d102fe018868f24ba096c01380bb061a006c096402784b617c402980bb00361a3c018925d0ad200cc8e4841d07e247bc01383ed0ac615842c9838723460dd41b8803d2812383c1aa890b1de63dec7ba8f671ea612b436d40bb806213ec8fe803104b6212406b8411008b062c0a14031817600cc09090fd123e04848378121036a17d40bf812f0392053c01890810142054c20e83e3017e091c36586c1008a02ec01985e10086060c0f5815b0c5a1f9c3d0821b08c235fc6c184391af1086e21392d1086a2dac09c8eaa82b7180421686311c7a35ec0ad92d083d720242308d7f1af618040f5414f824206d42fa90fd029e072683782ea829f04bc090817f008a00c4365908102a6053c87e80bf048e202423081c9093628bc3008dac839304bc090817f0392054e81086cb02a5053e1238121006243f40a7842d25a60726084804500664c0a0a7c12f021200c4022803326064b4205fc247036a02840bf908102421b2c0188045025e02ec019868f21fa086c05f814f05da092c15281c904ca3f1a152c42d25a509962968eb6829f4084365814f23f61ac4195424b85da153c518424782421b2c097824721fa13cc7d94247824243f443e812102fe04bc05d8033043602fc81094e10b8e170c971903f09be1b6434182a9237a0b54333421b806202ec0198043030507ae66b8cbf090e31b20e4c9ff140e121c4fc41b5a05604820bfd1e5024300cc05d85c702fe04840e48031030a010c02280330256275c0da8e450c4a4c0c0dc93ad08ee156c2c786370df106d601980bb025e00c409081c9030a010c09589d703d616ac292821b037206d42ad824b048e39da125c3f312aa1ee43be824b090e2c9493183ab16f9092e4aa87b90efa039c93183ab1769091e2578057011631ec67b8b451882219c652858d090a01a41cd87cf05c651da10dc9d7025639120f5c0310242010c4eb812b008a36020e4c7f90242010c0188045017600cc0e4891f0256275c6bf41c98ff204840218031017600cc0e4891f0256275c72141c9817600c402181210ff2133c019815d123e04ac73941858c3e294a090c25b042a010c01880bb006604840c1c91f025505fe05d8033123d048600d8031006602ec09085c2825b04b472f41218ada04b473c40318062028405d812f003217543d793af0066170c00a856d008a04842fc94e52141048610d8030814356ec2fa4031824217cc05d80330b8615b40978031014201140218a1b02fa4eb42c74121817600c401985c3014215b409795d50db201142e586870cfe175c2ec85d50be240fc3d79311275e04840218251189e0d5401e8b6f185a3104589839d061104860c281830cd24eb41234045825e02ec019868f008a17d42fc86870cfe011c48f9162808b02ec01986df042a1c0c0e48255006601140bf93ad0a6d0116097804504a619b402181c904aa1b4c05d80330b8615b410a8c4f0e06092c7a192b914364ce401192870be61ebc25281eb007a) (ReplayFast.packedGroup 6 0x7dc927401983de006416686b5071613e462189ad14be030a00cc013005207bc01586b5071613e400c8049005e150c03089ac805f1ad41c58145005e01844d680c3088a14fa030c3b504d201e2024c013005601240f780b7091a0fa40148019028a00bc35a838b11ba1044186828b0e6614f49bd4049802600ac01480190d6a008c27c86910a8a01241f6885b11a6107c3ed8ff8809313e400986b50a8a00a405b802312be111c07783e880330e2c00c93590d3500b635a838b29ce0ea42ce859f299e310c16189ad038e4b22015c08d002600a401686b500461a441f48049005612944694049811a00a4016802f11ba10449a9402d811a0064026869a80531ad401184f9002e00a4016938305ee05a415d835d0ad60762009c06100260e2c02486b529ce16742cf82131886030c04e936080c30e2c02483350d6a010c011811d09f21a4403082cb2592539c1d481eb03a236a406d83d10b3a48f4883807900fe215c35283ed0a0501fe35a818d06f600ac152923308f501e645593730701018602486b507b5012619a86b5023a0e2c27c825f03a6012404795651bc6018438880f7070a553408d82d50e4e09846be406187161c440c6404980c201e4009804f00920e2c6f1820c80f30184009833503a6047412f86b51bc6553416a8727013a14da030c131066a074c08e825f0d6a010c01184f90d2201e4030868712520be41c2811b0296233429b407983a6023495e853680c31a4427c93e502620cd408e86b50086008c4c080bf03a6097c1c583851dda141c96285f71cae0bbc29b91650321008e08e806100f222e4011898100f2018408e88b90c7203fcab2838b23ea01fc08e80791306018432684f90522478c285917d0b4a402486a844326c215f4902407981ea0b2c03c80f5249223c405a88c880f303d41c582d30fd24fa48ea877100f103d6365811d00fe104c083407f8086473c27c806100fe013c09380f51c2e052408e915f0d96097c167901b10824cdc9858aa71fae4e443f191e70a821ad40f041498716457c1679253239e01fc030811d10824fa498584e5154e23c40a9411b84be074c01e8185017e3bb203fc2cf0716473c08e8061108251f4143828f1fae3934985825900fe0e2c1479195231e3a14711824280ff1b2c12f4061871601841679253239e51f403f811b09f222148058149067e1f244a2901508760c442a2414980c249349a68147823a041a03fd45f20325232030c41300fe042c030920307d10186030807f082613e4805838b0d2207c408586af07d10186030840d071613e40a394cf0541051e20684130716051c2a381230789051e03f840d0a320c740a2814704824cfa0a3c1450716493c27c900b0c32083203fc061081a104c27c900b023a0e2c34894cf10ae216c47193ad00fe44a415286af0bc6041e01e83e880c3104c1c5804302460184083841309f21a4435a840d128a051489482a4820f0184209810b04c902e6017885b1bb101862068061017204740a3809105120b2c0834147881a13e4805838b128209ac10b4107aae2557c84b40b989f2402c1c5924f042e0de41bb826b211600ba030c40d09f2402c08e869100c21ae4894898303d205140fd90010b4a471408d82bb03be216c80080b90b4a1eb41dc407f9e26079c017406180c2103408e8107028e15040a2807e828f478c8e285a50976413a083c40d023a046c03fc07f02922512030c14708e2110c21f840d023a052410384f9201601840fd83b1128200bc2d281451e4a210c0be81070786481c1bc8aa6829302e41dc836505962cea0a3c11d028e02e414482cb0771051e20684f920160e2c42d8147128200bc0a2810706f2085a0a3c43f09f2402c206885b08e24d74348802904d6403459881ed02b10476131869105e24b140a3811d045e1af427c81e90c5644a40a482670716010c091422fa39e013c946832b09f20bd4894411d823a051c13192c520da0bc435e84f90d220e9494681e9088218ac15c83f9235a0cb4117825304c248aa117c52503a608bc7798dc11eea3dec1848f6c865b0e940a3869109f21af417892c504c60474836862b235a4a3422083f903d20ae412a81d30a4a0944117890d1e06368c77c8eff072e3b9a117c1d3002202fc05d83c8823b098c10992c5028e098c117849107ae094408e422f89f20bc4348921f258a08ba0a3c2f1028e0cb469b84f90d221844a78432d954234dc2628691256a11320a3cd37028e098c96282f10d7a13e4348912908761102195c0431cad0c761c591cf082a493c0174309819a0e7a131d2c520da098a17ac14909210bbe2ef8441002e07c2131c10b07d1083616a828e83230104210411d82920bd435e87a5251a047430686d0823b1a4435e81490a0a44a43c340bf823a14d204ac2630d6e378c0c88981121603bc33380950be617e405f868702920c24af340958322092c6f1890b0cda037c072866728fe41bc131868f041a1d7c17883b3282a529c177923b0b3a1b6418e85f11d0a4eb44a4825b07de0cac04a8608865718fc571420d8d1e486c10685f105e20bba18ed02111e90c362eb910a8613134c26d419190fa0642131c2630e410c1e00886c885f704ac43e883d1cbd079e0c681e685db20dc1ee42eb8abe01d49e6851c8327064c70b812b2b5a13e41ca4193832604aa10fc44f2ada))))) (q (q (q (ReplayFast.packedGroup 6 0x22c81f8acc8117022ca7a861681171974162866680cb022c04e80a9258a027447f898100ca010c584809d0d1e07dc9f7849d16c902a6045809d015208f404591d501160b7444940a9a9ea0b7492494a327d222840a78220813b0eac049c29f012331dc31f8cec811b010caa3408b81162a5c7ab803d0766009c04a941329ea1682045c08b007a0e2ca5382691e720ecc954865b0c2d022e1e48027007a02540d44089a81a328a043cc7d0c7e33e2042c21504b5008e1b380228107044c40a406380c609d413b8d5480c7352c1398d4c8097018c04280890106198c025406d8c2a0912025c4af04de021c7ad808b1c4a023406f8091219239cc7c6806d1e0222d47a4827100963c6a036c0a9015602b40ae806d0e1e1c543c48753038a15fc1d0409184de022c5378e24811709bc13b82731e36464c7a44089896a3afc042806704de198c044406380c6020e25784b1096a128c7e280831f69018e033826f00c6021404580899d2a0224749827304e237cc2158e86811702140318067011609bc0448f0f08563c5a045c08500c612bc25180871eb6022c7a480910556454c07480df1e0238941de81951f1a4344739408b9ace0eec13982711c4a3c6c04680df21923e341de8f0102de0a12043c4b1095e4d740434089a32654aa043c26f1f4e3d640438e2104ee09cc78c91931e8d021e13788bc810b12bc25884a909463eec7d7808387ea122a03cc5fb07fd018e2548663095e3eec25180931215017e3398d22802b063400a8078809b294c0138316809309541858e1712ee406c85b804f024e03dc013802f0256217441085f328fa03ec36c80490baa19fc88784810a860944026805f227e072202fc249068a534c12f404d83f220ea024c3fd0baa19fc12a84fd1ff24b44024804d201209fc160404d845a006c2838fa125921e347804049831e168c7e78fc10036141a017c30b025614642f8885d004e013c09380f70d2242dc80d89771c2e560c01784130be2095434882510492012435b929504bd01264108691252a097c0e9893f1fe20ba49d080110ace060c1e685a32bd100be20985f10d221ae4368873304be0f4c0c0402b99860af428340198032017c31e8019803200bc1dd803d009200ac4d9817f101e1d2c4cd802723162622024c019003601243f788110d91012600c802f077600f401580491256036c00c802f077600f435d801b01160214044868f0baa4c8403b82f1009a0fec7a58e2705024642026c5d501424a1c990868f003200bc1dd803d0d76006c041808b01120bc490e88230a12083c23c81e51e95012600c802f0116022434c9369048e269440780270e96462c4c8402b803200bc1dd803d0766018c026892b0092203c3f68019005e0eec01e86b70036009c9548649005608d44c4402b811602240154063809a24ac024880f0fda006401783bb007a022c044899b0ba20ecc15a863a809b020c4c040498032006c364402f816a00bc00c803301b6266a017c043258a0064016802f0faa096a017c0190036022c0448f4a805b4ecc23c402b8ba218ea00cc0d7003200b4015804310c100ae0168019005600bc9768838805f00b400c802b010e02140dc810f032e1d34819926320de218a016c02b25da00b43208858805b00b4021802b037200bc096918b20de1d3c443879925024b8c458402f837200b40158087010a043c0cb874d0e9e40cc3cc9263060600bc13c94e8805f41bc460402d805600b432292ed005d00b6016802b010e02140dc810f0c8a065c3a6903324c641bc01388c4805b00ac83780430056221c97681f5004e1b2c4518899016604e444790fd1256189c06a401981fe0124015802d010e022c042806312fe23dc00c894f230213bc3e6819b0ea206e48cc819d10be22c4084839106c50066015804d00c62644024897f010e022c042856d003225ac278855503361f340d98751033a042404e4063809a018c490863f1311018e02480630fe61f2c05c80270c7a036e31f89268173021c04589752302155c2a9894712c615c408e876080c700ac0458089004e036c4cd805f8c8624b2026c02d009200ac041808701160214021805f12fe23dc458918b037a1d343a4874f033640cc820879909d613bc27885530716253c4b585710d5e04747ce854311b24eb40b39051254a0f1c42f810903ee0acc8e78145051e0fb402680b880bf012401580870116035c8c58749208246cc4ba863d025e25ba024c04900c603d4031802b005a010c02f888b025a462c0de874f0f32269c0774063809203fc1c5802d11ee00ac031899123161c443a6894f0f6a045483a86cb12d5018e1c58063005503fe971802a81eb010c45840efa3161d443f092db2675036e9b490fd1255012606b838b0056036c8f885691312462c3a594190091036e015863f0c7a04bc49340d7805a02d6477863f11bd02762b68f051b0e443466d82230b86157c48c407f822620a2030c1130c4501263658962805f009c42a402da40600ae499863f135d00a61d381f9252d008e16c8155004619b41c390a5213d008e1c390db074e427c0aa8027039a424443884df0b7e138434482c90e820bea009d2e3002500661c58023234a05aa009c11d002600f419a802301ae0b2c1b492c880270cd4021811d0716004c0168019115a263447988d5299e0b840de83930eee) (ReplayFast.packedGroup 6 0x21f4224404b9aba03ac2378d611ad603746ab8d21007203ac0258d69036219dc379867b0a86138422a86d50d1e1a4434980cf052645dc85781490e2e09bc25787d100f2028c25f8d4f0ac217ac249404b81ba03ac333846f09c213946ad8d210206012c6ac8d631ada357c067829322ee1c5c3b782bf0ed60eec6a4816f03ad040e72a90c8809703ac6908d5b09ca138406e86670206012c1a98d44809703ac69080dd026611540d8812f0072355c06782930df6012c0a4412f88de3582081c46f1ac203746ab8d6b10fa45dc864871711ce3572075c0dd0cd9038e347868d0d221354657406381ba018c6958d2704e234a206fc601058d037634782cf1ead032e6b080c788ce35aa061c5e906c102fe4038ec4805700549718cae802b010c05f8307101e1dd43d980150056030c1a780e6818718f400a402b8f16030c05f830710321e6c0178623037a0f1c15983c10726205c3ee85b32825005600d8043002a00ac0638b2c8057030c00a802b281a1e2c021801b025a08d457c40c781861e2c015940d0c4608d401740158f160052061c0c3004e451c05f80270022010c06186f714cd030e05f8f39017e0edc015915d05aa16b2015c6b7005602fe3c5803c805700ac35586b716fa190c05f8baa80571aac015867f18ca190c657815d0be900ae063802b05c219fc06185f30bea10040fb91e92045031e35a86ab18e218fc66e40c38d560fa205fc67f26961572015c6ab008602fc0618b4f00560b6430d40c380861aacaa580bf8d56010c33f934b2639028e31782a88143006c1b28f82813f006c08581f71d8a025620b8ba880ef267496e4005800a0a348f640058cda43f481f867f0be63fac36991ed04aa1b2c976906f0cce4b8c0a88d43004e566490181d7096e12f4ad7812f2b36092436085e10b020014174807708aa031c6da8da11ba21da46e640778cce43f497180272b7900160028f908043027c706802080e301c4a558f3480eb0a6466792c51582190466b4015a58a005401e402fa87a00bc9a1821517bd00be0178be32686096c5ef402fa6862f7c5f0812f278100b6562815b15c500ae0218015007a50da010c09f0186224c33382a30de100568378003004e025401083b70d6e010c347849d005a3ce4a0a83b305e24aa444994cb28fe0b6c1f8826d0cda1a2c34b84cb01be175c0c5814304b6381c00a8ac5151e2b4c53580cb1575008674494f5076e3ce40614015985a20245e58b130e1a312a001c02f0042000c2b583290e21000e00a80270042025401e86cb1bc61fac0158003016221f4487897b1362263449a84e9090e13447df400380420254001947f12fa01d416d866d01ca3e92001c015004200bc4c0809512fa575c365814300ea0b6c333866d112e039459d825f0006568a03acde3018500ae0108de30fd6005404a803d0d9647446df82330a2d008611e8021005622ec333402b804200bc0138fe7016200ac27d856b008651f403a851d0682000c093402b804219b40138fe701ca199c32e802f0f3a1bcc01585f50bb2202c7d2402b804e00843368fe701ca02c401795d70d1e5744a3f882110b61a2c2f884b90a01008601780272bae027c01594ab082600843d3950f0cc603ac37886ef05460c4c42485a08057575c017809f0916010c0158077109215ac27d85671bda000c17540778056009c017809f06b2199432a95d70896028424580770a02028c0018233285e096a001d5d7128217642f980030be9028e09f80e32245028614180dd04fa17e2015c02f013e01dcaeb844b014200ac05180bf047a5674017809f004e0d6488087a302f502fe00d90271cbd0286017809f047a09fa015c027005e027c00a82570056472c13f409f8cb6446485d402b84a2575c8f1848f002a01dc04f817d12861ebc12d82c7049a028c9d68233005625b432d890a813f575c013825f013e478c10f825105b6095c24785f904b609f416384cf260602fc9d6802b1e0101de81f802f8d56005435b8512802b02842098411002a19fc03b802f0e22040c6f686e723a901de2fa802704a60eb4253402f802a009c03b80a102d219fc2fa86b70d561acc34091d50cbe0d9484882d90dd200bc44b82ec802b005434788b70752028420980270de61e748484169811e2d32081c7f507961bd2050d47d004e01dc9b3801525ce1a0c40d407781820ebc32e9506801f027c78894ab001e0c1c407877504b607dc17e86730f664a1c200850c801f175400791b5013d003e021838d00220c1c013812d101e1ecc0b492870baa028403b868f0d7620347f180e702d6437c71883930c924e847f4800f0c3a451408192b3043105ae31f8b1882d32cf41798b3482cf010c59a40158d6a0e1c5a683a90dc6310c0c694530029057610a9466803300640d141598032452a082c0190209001e00c800682a700643ab414f803215620a5c0190e45052600c83e6828b0064a7f41318032136208dc0190e51041e00c923081ff006439240fb80321caa057c019015d03d600c87de81df006437e40db8032200a06bc019216902967b680a51ee90356276857b109902e65828405094102d63208b9c815b02b40dd81b917dd02b64f581bd146902ae31e8ca281531b74045d2e3010d019604380650115027612582db1191022e04592e31881022e48e808b013a1aac2ae409d923a)) (q (ReplayFast.packedGroup 6 0x1a403581ad032e06243a187470e8a1cc4077878f015e050421483a30b124c12040c0470096009c5f84079800e011c02b810f00e615b4025829f060e203c40b874b0eea1914983873d1db607dc10080d100f206e48d18a8480f305940af806b033e066404d81a70b5e1c6a039c0530086055402385ab009627340398af7168a2cac0dc8671002a05b43638087101e205c9e4874b0e7a15e40af81a701e2576c0c4407382aa010c4e6804b00e6100403c8015010e41a440787b3035600bc0dc8015010e41a440c879b07820e4c9308b83101e1d2c2bc819f05a2061c9588ab280f301cc200815500862734095805300962fdc65281b924ae020c0d582e105ca1ce43dc815f0ea215e40d381890e861cc495385251c8a26d403c407380a6011c0398081004e33ba040c05300e6010c0aa89cd194a04ac9ab4073802a021c834880f00e620740554073808e01be01394551941014e029804700de01cc04091c508aa43f410f808a810301cc023806f0ada014c22a804302aa43f40408521011741bc81f86ab010e52445c58b9b085a3ecc313802717310206357906d032501ce029810f009643f45f986cb20de2f9c1188b5c80df014c087804302aa012c095806f1cba0d5c0408b5d053601ca040c6cb008601bc029810f03720554025812b1c8a26d472e835700f22e2ca48808a80f3020c39c810f02ca01a40af91df08aa49d4a108135026e1ee41718751247e06243a180ef07c610a42258e6e80df0554021812b00a6043c3658c991cba0d5c0a881d51705014e83780430d962cdc0258af7037205540238aeb0272014c27f802721fa2cfc5a086271d79014e0aa8b2b139a1cfc93a40478086014c03c8047025a02a4043806f15d639043658b36808f014c83780530152021c0408053011e2e5c4ed80470d962e2a023c10f008d023e040804b015a021c03c8053292226143658a3a8113034c06b4081a5da014a03cc053009601e497689ea80f3012c0378b5d00a62fbc0218af7106601ce3658be680df41bc029c05300962fd431f8bd280a7014c673863f18e9014e039806f00a501ce81c806f80de00d696294b30bc2190401a406f8096004c02b831b010e006c025803d00de18f404481bd023a330497c406f809600f418388170fba06f4a068ca1023a473465e40578086015a025c3ab0095015e073863d0c822cfc9628a62809f014c81c404b809e012c02b829f1732006c762806383ee042a02bc04f240633bc9018304809f013c9018053a58a2b32027c78b00964b1400d80bf016a29ca025c04324062d1414f8b3f258a0cec53140238086008a023c57b0d4206ec419939324161f641c9874b0eea34fc0cf82ff030e07cc16f913914e500d631f8aa5258a31da016cf570716004c0168307101a3f8c40882f1006a4fd402090dd28d234942ed8635092a31ba020cd152372323201ace8f012100b600386c10216051c27c86bd0956014c027851e8027001c0218015007a0ecca0982f125521adc385865b021600b401a85a1017a522c009902f040500d6003856b234608da016cf39076e172438281b504920cda010c319007900663c887d301f6046c02d8320802f034c0d280d6800f001c051400b80320592003c00b002e356c00380dd049e40746a98d6b0cf219dc3468d650c42037a00cc0830e71002e00c8d5b000e00b406e86d700420a3c1b2824f01b2494c137817102aa00d400b86d50d1e1a346a38d571aa235ac6a08d530016357441885c3018500b612a80068043001c38180071ab600640bb8017005a018c0208d51000e356c00c8177006a005c071802d0d1a1a4c0ff836515fe25641bc8020808303746978d3104ee37aa016c68d0d221a4c2e78d388033005c6ad800701ba1a34348869304aa01044eb8019049e08440164035802e356c003868d0d221a4c070817904aa05cc0408041008e275c016c0dd0dae0a3c36a868f0d1a0f946978d311a6a37ac2f5827715b5008606e8d5d1aae0ef46a34019800e1a4434981770255005e00d8d6a800f005c00c800701ba1b54336911f1d1212ec02b8666802f19f400b86d706fd005e00b808f0032001c06e866d0cce13941558312802f1b5c33e80350cf219dc00b8621000e028c269837c802f1a4400c80eb09c2001c06e868f0cee1b5c34686930042012c00a806f1c5626040398fd7058e005c0f18287215a018c53d8abb155e2b6c53582e1081200b2037c04b0042006407584e109ca001c33c86770b3a10f40398025055a1122025c01901d6138427280070976037436a865711b5008607580070976037411f823b0cce198400c867d0dae0084789809c80431b54003801909c2139433b867b004100d66908019006a03ac237804a80af1bb415888da80970374333801909ca001c6b08d571a8235ac8bb80cf10fa1c5c418876f1aba0a4c3b582bf1a8e0eec41d8939055e05547968d52806b037433680070a7a006406e86d50cee19ec27284e100421d7200ccd210d1e1a4400c841b1ac100660638182800f001c0c18d210196001c34786910835001e03c804b08aa356c690805701ba1a3c34886931ad2355c6ae8d65019e0a4c0d884b101ea1c3c23e8d6b225e30f43ff806f000e00640aa8d53006a14b46a38ce90fee34b2051c0dd0ccd01e66b5807901d5012e075804b1ad601e606e86670562) (ReplayFast.packedGroup 6 0x13e0438033004e10cc9768023010e00340198043009e20cc593404f80661c22011c0870046105497a86cb0066003401380750a221b2c901807d009e010c976812d292228aa027c6cb240601f41cc84cb00864bb444880770062147409380f70c1e013a043d2030d960034013808680ab15ec1cc8054810f001401984cb00864bb4043808b15f22d440968b39073211aa045c033011a01f4a488cd4810f00cc5168a4d13de390451e40238d960014019800d0632009c265804325da122401180870116023c5168a4d0a9207d44f78a3d05c215ec415905725ae089c967408f8066023c57c8b51025a2ce41cc949300ae04e44888826811f1a9c01982e1011a01f46638cd50732070482e85ff213502360198139011a2bcc604408d906652445fc408b80ea344467e8b4b148e300c2bd82e1027239f2043c01100ea00cc0438a5116aa20cc6824087810e2fec0969491147d021e2bd83150b6a1f643eb87751fc64c344f892630109003683792030019008e1b3865e801b009c01192ed010e1b2c00280330996022c5af8bad171a27742bd800d0fae3f8ca2c8ba88117009c01192ed010e1b2c0198feb0996074c3218b7516fe2d6c4ec81c10a7617f477e4087800a42ac5d04023804e41bc5d1803317661b2c03a857b09964bb44ef802316c200343eb87e11fc61e6c74f90e729d102160218afa804f138404292ed010a4bd4021856d004e1d02042c027004b0094008800281031154205407b88da060a03cc45d030501ce22d818280e3117c0c1406f88ca060a035c06b030501b6234818280d311840c1406588c6060a031c4670305015e2168182806315ac018404d8ad200c2023c2af00d900ae0158cb0808301640ac403d8176060a01ac1dd030500b6016801280674b8c007402d800a3d5a014d10f0081000e001856e804b000c163402180060fa200ac0030ae9003e001800f0027000c2ae40118c4e060a007d2c507d1000e0858021001e000c183880d1fc6009c0088043005a18bc0148063027a0314012804708ae00c400a82510026199c324804d296216c2012c00f0e5a000a010c00f008600b401380630ada148c11280250385000e01480270042018c0198003118e070a007c00f006a004400783df00c9003e031806921f600b4a04803d060e203c3ba8029002207dc02b8303001e074c080400f805a08f40318413007a17c40fb8307101e1dd402b82fd05be00441aa928d001e55b401694091c3a01a418181832bae082cae880291042050c89581951de6090483b89bf12ce01ec0bd4069807a0c1c407877503ee04241818056807b00a401e402d80d2516c1c58029007a369c034810b0426081c10a8063008600b4a3e856b0eb612ca034c0070052018c0858215000615b42b5802c80cb00cc0148907054d014627d8030805301443c58063004e0eac16c909123aa000c26e8071295600a4330405181420eac001805105b20e1c021802900ca048c464406580a20b64014810b008606dc034910900c901a602183ab0006042c16c8225004a2322032c0630756000c028878b0d82042ca358415239e125c2c185b080a3018c1d5800302160b643c5804300a2516c2b6944f0eaa148c09381da80c7018c2f792c50066345a031d40d00af010c019940b258a1c7a026c03301d9010627e81828067190c020863d00662f62020c3bb008217840094041809a1784020404d87b201341c5925f10a60f642f086c1009a0eec0a390ed102e1f7431e8c6f0e32320a029c5610061013e1988030809b17847ab404b8806060a024cd910a9a371a003c0072345006e3548326802b060c08c91ad229e0292001c0350006005401e87fb006a000c00a8043258a07dc00d804f0905006e01a801b007a4b143ea86871f5a4a0c1e783e0803700d40138003003600f402192c50bea17cc84881f708560124265801b0d92205c3ee85b70802055c00d86c9101e1ecc01e82390a2a127c0ca83651c3901260a68120800700d4042803d006a0b640138fe701620f8401a80270006012c8ea9091097a204c3fd81f70996010c024804d009e07d457885871fb9013e9f7834a8093000c3fd90910856009c360812d009a29146428ad5021e02640248dea809b0b641e792968097009c8ea9091097a204c1c3952e806b00d401e404789f615ac085813d037d00d601a829f013d00d61ad829f281500c601a804f25da00d40188047009a012c0028a3680971914018804303ea00d4023804d1386516c10d403b880e060a01ac03500ae00eca0680ab194100ee0238027008e15b400391a3063500c6023804302aa00ec0c1804b00a6018c08581f70062024c59f944d060d018e029804b008e01bc02980470086009c59f4053811a012c14f8307101e1dd408780630605012e025804f00d2014c0028bf080a7012c021806915ee043c0298a850076060c023804f00ca1b740aa81ff06061dec27086cb0f6e072c5f392752aa20c3c01740698372013c01d806500e65244034906f000a2e62039c03b0306011c032804320de1384575860f039501a601d8065009e524483780530c8a29ca029c03b0306516c023403b800e00ec023895b00e500ee0298acd00ae043c02385ab0ce201e404081b927c2289487f86c724c24fb40fb8293101e203440b82e305ca03443a587bb0e7a477c0b2815f0076))) (q (q (ReplayFast.packedGroup 6 0xc03b803f0cd9000e032800700a2004c01380210066211c00b80fd001e008c00680031e1a08b40164013804e00840198847000e00a44ca8fff2ada004a014c065004e00840198847000e005c0078023001a130c0018f0d1e0615347654023804e0084019884700d2001c05180cb018601b402b80111f6d003e0198069000e008400b8027009e00f406580110185001e05f80270052146c2068007067211fa003c4dd004602ec34180b9006602f41c480650052001c05d80b9017e1474007885d036e25dc485804704b9008e01480bf0a3a03dc4768021804e008c01084bf006211f4206940508fd00c60118021006202fc068851b00d2520a011c02700b2008c045803480b3009c01985a6802f02fc014851b002e1472027c847007a028c0368fb71f4601cc6ef403f805211d401f404180ee19b201fc0bf0a35005e05480ce8017070400540018c923eac03480630c520004021866e80030104027805b007e00042e682e10c9e194434f8399002e56a409980db00ba15c43ca880509d614a404480b50a85013e01f800105c2193c3288041204a0b5c02740418002192c32180ac807f1914000c64b000201a40574009804e01f2000c39900020b8432786510d3e01643018229001256a401f90330fe24a9482881fd00f64b5c1df87950e96524429481af01e6053c07f80410e8613dc0c48613012e462203dc00100b200fc81994a0807f1a7c328864f0002016c3018229001256a430385ff07320b843cb882707820efc98681a5056e051408290050f3e191c13c827b05fa1de43b987a90e0214a407980ff0f821ff482f813102a601ec27784f7010200fc0a540098732002202cc39905c24094004c7810f061dd43cb943a8003192400080691f56023a000c2e10ca21a7c1cc80d700b2000400480a710d210dc3c182050f2e1d6453f83be81af192406c80d7016a0e64170864f0ca21a7c00b90252b52180c09980db0ae201743ca880509d6150a02ec3c100ba0efa06cc2e10c9e194434f864901b1036e4c2805d25ad0366034839900ca3eac4e28877002e412a06bc0691f562afa044c64901ae524403e405d8342022200bc6cf0f0620b43cb86e50782005c1df404f8b9a0b841cc869f009e0c8c41581a50f0a1e0c3f287970c160efc02e808881af01a403e806500863eac0fa8a2d138207fc33382b3229902a6054802901a302fc28e40a9881a009c04380d70152114c7f591590a4e4022054c0d701a20384054407784ae01da06bc17500ed034603b80cf081a003c0ba92a309c201e2067c027010e05cc01a807702ea03a4054406f80ee01bc31e949c818f08ac14a811e814701f40dc80c6810b173403e80a3005e13b44029418809b15c42c2804c80db15cc2c2806c80e301c404240cb80e20c52063c0710f6103160388548818701c4483400f8d9a003a060c071111102fe97a800e817b01c48fa40bba07e003a05cc6b1001d02d6357800e81671ab400740b180e22fea057c071180901f6038807c805f01c401740ad80e22f62055c07115e902a603881ce814b01c44f740a380e227b2050c07113ed027e0388af8813b01c4580409b80e227c204cc07116c1024e0388b5e812301c452c408f80e22a22046c0711375022e00786cb0249021e87e800e80f301c40e9404d809a1702011c0b7018212ec011406d801e010c0968065174e01c45228027199a25c46004065a5da003a028c029004e55b41fb401580a2003a002c06500c6005403680710c4600bc72087190fae3f8c74f8649001e00147d5859080db00cc00792ed00c62e2400a862300ca289c4198166802b01c4007801525c6010c59a80631712019401792ed12e2289a00ac00f25da0194292801500d702cc0074015801e018c0328005002a01ac50f8645043501ae0388063005e524438e8b86802b01c402186a1005e2b9c0fa8399027206e400a92810b12162c3cb87930e761e0c4888fe302c60c941908057276e01ac173829d01b50196021800f0d9601c400792e3005e2ca464f806d00ca01be1ab800e80db003c8fd8071001e00bc9718c9f165201965c0949125da2862031d06f001d011e023866680c302e485e4049837611cc0948af0804b0184096402391d60082009c013004a012403280630046364a032cf950a9a3b42024c06d00ca0122012c02500da01946e540259bae018c7cd401380260d34037802480e3480c007400b8226002a016c02d2b0e2912016c5850aee28aa014c02d001e40fc3408029001e40fc97186ad266e336c1678fab0dfe2a9a014c00f004e146c021807706d61a94038903f0d5a00a4726853880ef1b4c0074071801e095481f86ad005101a6002800e80a3001410e402180a2008202fc6a1241e41d2029c4ed0d421c02027c2e10d464172013c6cb001d009676c8fcd0a9a3efa011cdcf0a9a375a00ac05f07d5004e6ef83831b2d00360068efb1e0e01a46cf400d801a01c403c8da2801b36740368efe8007000c87e800c80070054001800d1e22004a010c03100a50036006802308260082011c00d004a4b14009400d804e003497a9203010e008c02780771c82010c90180772406022c321883325da2792045d203265901de03b8bfb00864bb409689ed0b9a498c3228773150e0c7c018800680ef010c976812d24960b841cc8b03209600c43c087070a39) (ReplayFast.packedGroup 5 0x13b428787b90efa41440318bb2803f019451f401d800a021c270808b0395006e03782e107321a8c3218a0d0af63fdc06a85e520ad003e007806e8033010c004400180860002002c04300d2019400240038006009200bc003052d004e0018a208023000c65a40058006004420d800d0256001401d8003000a0454734401180060014008800300ca04ac94d841b1cd1004600180010096021c60e4009800600bc000800d010e0194031809b01320a6c0044001800e005c000800d002600ec170839a8003005c009800d0022001c0018019004e173435382e10066019400080a1010a014ca2d877326b60232000c01909da1734353800109da0b8401980650cea102450b4001800254c4aaa4019804e01943e140118006009c00b80130066019400680070226006c03e80112a3a1dec3db801525e204ac06080790bce391a00bc003002600cc034806300ca003400b8027003a007c00d8018803f3354008807c8037044c35382e109da04e426b87390f021ef40b0815f2096006c2988533019a10c408390cf166600dc01c92550601007600186a705c2287c52680a510a20314516800125aa4edc08f80c709da2094413882d045254c43ba87830f7e1e6c2e9860520a204ec1e0852f022e043406985890295005e00b8003001a004c019806900ca29340528001276e20943ba80c8802f000c0098069001a005c00cc02f002200aa00bc00d002600cc03480170032009c66a4019801a004c0088009002f1a9c17084ed0272015c26b8208802700cc0348063001a01bc5d680010026000c019806300d22eb40498b8500ca27740898027171a207c5d084e1009a017a009c0030066018c034806f175a024c0068b8500ca277408980010d3e17ec0418739104a1b842b8812b0372057c0998027171a13cc20d8b7900961f12008c001003d00360018065002601a420d800d0176000c095806901663e7c734929b00222cba009c0690006019403181f50066009c00a812d00262cd40248b3c8027004c03281f5025a018c00b863316720e643228a61003a4cda00bc003002601940fa812d00c601545768ae70f8e19143248fab14ad0056013806a8027004c04880690c8a027a009c013025a4b1c0198fab013a192429d8008802701a404f80150026516c008808700e10056001802f081202aa009c0030bc201940fa802f28b604ac20d81111cd9003e1cc90510ee61dd47f1877f0f2a4edc98695a9077e0f0400084b5052a06bc06980190ca500360018060800f0014001c0870006019400380430ada0052003c0030ada005c8e44003801a001c001804101ca13a2006c007000602dc03b8fe6800f)) (q (ReplayFast.packedGroup 2 0x24006800b000d0046031801100d20252008c0070026006403f80108027021c000806900ca291a008c0430019003e0338087003a00040088013004e01d400384730086000e03480b119fa0034001800e802701a40008011004e007c032809b148e004c00d804480230004021800d0066004400b802700ea) (q (ReplayFast.packedGroup 1 0x1c01980090006007a004c06901f1001e0198001000e01940218009010e2942003c00700860022003c019008600340138011000e019400d4009801e) (ReplayFast.packedGroup 0 0x10e00040218005002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30833 : (runProg 6 (evenMask 217) (s30833,get4 s30833 0) p30833).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4605 := (m.poolC true [42, 52] [2] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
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
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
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
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h44 h46 h54 h64 h78 h79 h84 h93 h102 h108 h116 h117 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s30833 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z884,Z4842,Z884,Z884⟩,⟨Z1712,Z5637,Z1712,Z1712⟩,⟨Z2623,(R (R Z6942 u44 44) u108 108),Z2623,Z2623⟩⟩,⟨⟨Z189,(R Z4240 u117 117),Z189,Z189⟩,⟨Z1108,Z5237,Z1108,Z1108⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5733 u102 102),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u121 Z2956 121),(R Z7200 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4485,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5351,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2121 121),Z5841,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3323,(R (R Z7475 u44 44) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R Z596 u108 108),Z4648,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R u93 Z1497 93) u125 125),Z5464,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2411,(R (R Z6744 u44 44) u108 108),Z2411,Z2411⟩,⟨Z3574,(R (R (R Z7763 u28 28) u44 44) u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3880,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z909,Z4863,Z909,Z909⟩,⟨Z1762,(R Z5661 u102 102),Z1762,Z1762⟩,⟨(R Z2663 u116 116),(R (R Z7018 u44 44) u108 108),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4290,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u71 Z1158 71),(R Z5258 u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u54 Z1940 54),Z5762,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u57 Z3030 57),Z7258,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z481,(R Z4527 u102 102),Z481,Z481⟩,⟨(R Z1362 u28 28),(R Z5368 u102 102),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2187,(R (R Z6014 u44 44) u108 108),Z2187,Z2187⟩,⟨Z3382,(R Z7590 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z710 7),Z4689,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1577 u29 29),Z5488,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R Z2449 u79 79),(R (R Z6789 u44 44) u108 108),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3642,(R (R Z7814 u44 44) u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3998,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z958,(R Z4885 u117 117),Z958,Z958⟩,⟨Z1797,Z5685,Z1797,Z1797⟩,⟨(R u62 (R u54 Z2781 54) 62),Z7075,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4343,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1208 u20 20) u56 56),Z5280,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u71 Z2018 71),(R Z5792 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3071,(R Z7290 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z519,Z4566,Z519,Z519⟩,⟨Z1391,Z5392,Z1391,Z1391⟩,⟨(R Z2237 u108 108),(R (R Z6218 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3441,(R (R (R Z7648 u28 28) u44 44) u108 108),Z3441,Z3441⟩⟩,⟨⟨Z777,Z4775,Z777,Z777⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5590,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2501 u108 108) u128 128),(R (R Z6846 u28 28) u116 116),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3721,(R (R Z7837 u44 44) u108 108),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4191,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5199,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1828,(R Z5712 u102 102),Z1828,Z1828⟩,⟨(R Z2877 u117 117),(R (R Z7141 u44 44) u108 108),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 Z365 71),Z4430,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1239 57),Z5305,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u120 Z2073 120),Z5816,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7413 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4605 u117 117),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u84 Z1435 84),Z5438,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2342 u125 125),(R (R Z6614 u44 44) u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3503,(R (R Z7729 u44 44) u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z827 1),(R Z4809 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1658 u128 128),(R Z5613 u117 117),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2560,(R Z6891 u28 28),Z2560,Z2560⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3840,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z892 84),Z4848,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1729,Z5642,Z1729,Z1729⟩,⟨Z2634,(R Z6957 u116 116),Z2634,Z2634⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4262,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1125 u118 118),Z5241,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1919 u102 102),(R (R Z5739 u102 102) u117 117),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z2963 121),(R Z7217 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z440,Z4494,Z440,Z440⟩,⟨Z1326,Z5355,Z1326,Z1326⟩,⟨(R u121 Z2128 121),(R Z5849 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3337,(R (R Z7483 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R Z625 u29 29),(R Z4659 u117 117),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5472,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2418,Z6755,Z2418,Z2418⟩,⟨Z3606,(R (R Z7772 u44 44) u108 108),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3884,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z932,Z4868,Z932,Z932⟩,⟨Z1767,Z5667,Z1767,Z1767⟩,⟨Z2674,(R (R (R Z7032 u44 44) u108 108) u116 116),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z306 7),(R Z4300 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1169 71),(R Z5262 u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1986 7),(R Z5770 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3034 57),(R (R Z7268 u44 44) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4534 u102 102),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1366 u28 28),Z5373,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2202,Z6054,Z2202,Z2202⟩,⟨Z3388,(R (R Z7601 u44 44) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z719 7),Z4702,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u93 Z1583 93),(R Z5495 u117 117),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2453 u79 79),(R (R Z6802 u44 44) u108 108),(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3656,Z7820,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4012,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z998 84),(R Z4890 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1808,(R Z5689 u117 117),Z1808,Z1808⟩,⟨Z2825,Z7083,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z336 7),Z4350,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u120 Z1217 120),Z5287,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u71 Z2023 71),(R Z5798 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z7303 u44 44) u108 108),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z535,Z4582,Z535,Z535⟩,⟨(R u84 Z1422 84),(R Z5399 u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2241,Z6338,Z2241,Z2241⟩,⟨Z3451,(R (R Z7674 u44 44) u108 108),Z3451,Z3451⟩⟩,⟨⟨Z802,Z4787,Z802,Z802⟩,⟨Z1633,(R Z5594 u117 117),Z1633,Z1633⟩,⟨(R (R Z2506 u108 108) u128 128),(R (R Z6859 u44 44) u108 108),(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3737,(R Z7842 u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z156,(R Z4209 u102 102),Z156,Z156⟩,⟨(R u93 Z1051 93),(R Z5204 u117 117),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1837,(R Z5718 u102 102),Z1837,Z1837⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R (R Z7148 u44 44) u108 108),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z369 71),Z4446,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1265 121),Z5318,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2078 u102 102),Z5821,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3255,(R Z7445 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z574,Z4618,Z574,Z574⟩,⟨Z1439,Z5448,Z1439,Z1439⟩,⟨(R u126 Z2377 126),(R (R Z6690 u44 44) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3545,(R Z7743 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z847 65),Z4829,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1674 1),Z5619,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u54 Z2573 54),Z6896,(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z901 84),(R Z4854 u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1746,(R Z5649 u117 117),Z1746,Z1746⟩,⟨Z2655,(R (R Z6978 u44 44) u108 108),Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4270 u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),Z5246,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1923 u117 117),(R Z5746 u102 102),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7227,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u14 Z453 14),Z4509,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1337,(R Z5359 u117 117),Z1337,Z1337⟩,⟨(R (R Z2160 u44 44) u58 58),Z5856,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3352,(R Z7510 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u14 Z654 14),Z4671,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u126 Z1544 126),(R Z5477 u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2428,Z6771,Z2428,Z2428⟩,⟨Z3613,(R (R (R Z7792 u44 44) u108 108) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3935,Z35,Z35⟩,⟨(R Z941 u20 20),(R Z4872 u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1782,Z5672,Z1782,Z1782⟩,⟨(R (R Z2691 u20 20) u56 56),Z7045,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z318 71),Z4311,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),(R Z5267 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1995 7),Z5778,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3048 121),(R Z7276 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4546 u102 102),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1374,(R Z5378 u117 117),Z1374,Z1374⟩,⟨(R Z2212 u44 44),Z6126,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3425,(R (R Z7614 u44 44) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z725 7),(R Z4716 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1590 93),Z5501,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6818,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3707,(R (R Z7827 u44 44) u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4025,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1007 84),Z4897,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1816,Z5696,Z1816,Z1816⟩,⟨Z2843,(R (R Z7103 u44 44) u108 108),Z2843,Z2843⟩⟩,⟨⟨(R u7 Z341 7),(R Z4356 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1222,(R Z5294 u117 117),Z1222,Z1222⟩,⟨Z2041,(R Z5803 u117 117),Z2041,Z2041⟩,⟨(R (R Z3121 u108 108) u116 116),Z7372,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R Z544 u79 79),Z4590,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1426,Z5407,Z1426,Z1426⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6386 u44 44) u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3458,(R Z7694 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4793,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1638,(R Z5599 u102 102),Z1638,Z1638⟩,⟨(R u57 Z2518 57),(R (R Z6870 u44 44) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3754,(R (R (R Z7851 u44 44) u108 108) u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4214,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1077,Z5212,Z1077,Z1077⟩,⟨Z1848,(R Z5723 u102 102),Z1848,Z1848⟩,⟨(R u57 Z2941 57),Z7158,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4462,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5326,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u57 Z2095 57),Z5827,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7450 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z580,Z4630,Z580,Z580⟩,⟨(R u93 Z1476 93),Z5453,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2401,Z6719,Z2401,Z2401⟩,⟨Z3551,(R (R (R Z7750 u28 28) u44 44) u108 108),Z3551,Z3551⟩⟩,⟨⟨(R u65 Z854 65),Z4833,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1694 65),Z5626,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2596,Z6906,Z2596,Z2596⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3864,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z905 84),Z4859,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1758,(R Z5656 u102 102),Z1758,Z1758⟩,⟨Z2659,(R Z6994 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u14 Z267 14),Z4279,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u7 Z1143 7),Z5252,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1931,Z5753,Z1931,Z1931⟩,⟨(R u57 Z3020 57),(R Z7250 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z469,(R Z4518 u102 102),Z469,Z469⟩,⟨Z1341,(R Z5364 u102 102),Z1341,Z1341⟩,⟨Z2180,(R Z5864 u117 117),Z2180,Z2180⟩,⟨Z3359,(R (R Z7548 u44 44) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),(R Z4678 u117 117),(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨Z1560,Z5482,Z1560,Z1560⟩,⟨Z2433,(R Z6783 u28 28),Z2433,Z2433⟩,⟨Z3618,(R (R Z7808 u44 44) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3983,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z947 84),Z4881,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1791,(R Z5676 u117 117),Z1791,Z1791⟩,⟨Z2735,Z7061,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z325 71),Z4330,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1203 u20 20),(R Z5273 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2010 71),(R Z5785 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3058 121),(R (R Z7283 u44 44) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z503,(R Z4550 u102 102),Z503,Z503⟩,⟨Z1384,Z5384,Z1384,Z1384⟩,⟨Z2230,(R (R Z6154 u44 44) u108 108),Z2230,Z2230⟩,⟨Z3433,(R (R Z7627 u44 44) u108 108),Z3433,Z3433⟩⟩,⟨⟨(R u14 Z770 14),Z4769,(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R Z1604 u79 79),Z5508,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2482,(R Z6841 u28 28),Z2482,Z2482⟩,⟨Z3715,Z7831,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4035 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1017 84),Z5195,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1821,(R Z5704 u117 117),Z1821,Z1821⟩,⟨(R u120 Z2858 120),(R Z7130 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z361 71),Z4367,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5299 u117 117),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R Z2054 u56 56),Z5809,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 Z3209 126),(R Z7390 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z548,Z4598,Z548,Z548⟩,⟨Z1430,(R Z5414 u117 117),Z1430,Z1430⟩,⟨Z2325,Z6522,Z2325,Z2325⟩,⟨Z3491,(R (R Z7714 u44 44) u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u1 Z814 1),(R Z4802 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1654 u128 128),(R (R Z5604 u102 102) u117 117),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 Z2542 121),(R (R Z6878 u44 44) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3759⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4230,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u54 Z1089 54),(R Z5218 u117 117),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R Z1866 u108 108),(R (R Z5728 u102 102) u117 117),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z2951 121),(R (R (R Z7168 u44 44) u108 108) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4470 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5346,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u121 Z2112 121),(R Z5834 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3318,(R Z7466 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z589,Z4642,Z589,Z589⟩,⟨(R u93 Z1487 93),(R Z5458 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2406,Z6731,Z2406,Z2406⟩,⟨Z3568,(R (R (R Z7755 u28 28) u44 44) u108 108),Z3568,Z3568⟩⟩,⟨⟨Z869,(R Z4838 u102 102),Z869,Z869⟩,⟨(R u65 Z1701 65),Z5632,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6926,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3833,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z886 u20 20),Z4843,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1723,Z5638,Z1723,Z1723⟩,⟨Z2626,(R Z6949 u28 28),Z2626,Z2626⟩⟩,⟨⟨Z194,Z4248,Z194,Z194⟩,⟨Z1114,Z5238,Z1114,Z1114⟩,⟨Z1871,(R (R Z5734 u102 102) u117 117),Z1871,Z1871⟩,⟨(R u121 Z2957 121),Z7203,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4486,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5352 u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2123 121),Z5842,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3326,(R Z7477 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R Z597 u108 108),Z4650,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R (R u93 Z1498 93) u125 125),Z5465,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2412,Z6745,Z2412,Z2412⟩,⟨Z3575,(R (R (R (R Z7764 u28 28) u44 44) u108 108) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z910,(R Z4864 u117 117),Z910,Z910⟩,⟨(R Z1763 u102 102),(R Z5662 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2664 u116 116),(R Z7020 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4291,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u71 Z1163 71),(R Z5259 u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1977,(R Z5764 u117 117),Z1977,Z1977⟩,⟨(R u57 Z3031 57),(R (R Z7261 u44 44) u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z482,(R Z4529 u102 102),Z482,Z482⟩,⟨(R Z1363 u28 28),(R (R Z5369 u102 102) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2188 u108 108),Z6038,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3384,(R (R (R Z7593 u28 28) u44 44) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z713 7),Z4690,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1579 u29 29),Z5489,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R Z2450 u79 79),(R Z6791 u116 116),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3645,(R Z7815 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4002,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z961,Z4887,Z961,Z961⟩,⟨Z1799,Z5686,Z1799,Z1799⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7076,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4346,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1210,(R Z5281 u117 117),Z1210,Z1210⟩,⟨(R u71 Z2019 71),Z5794,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7292 u116 116),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z522,Z4567,Z522,Z522⟩,⟨Z1392,(R Z5393 u117 117),Z1392,Z1392⟩,⟨(R Z2238 u108 108),Z6234,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3445,(R (R Z7650 u28 28) u116 116),Z3445,Z3445⟩⟩,⟨⟨Z778,Z4776,Z778,Z778⟩,⟨(R (R Z1630 u30 30) u64 64),Z5591,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2503 u108 108) u128 128),(R (R Z6852 u44 44) u108 108),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3722,(R (R (R Z7838 u44 44) u108 108) u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4195,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5200,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1830,(R (R Z5713 u102 102) u117 117),Z1830,Z1830⟩,⟨(R u120 Z2914 120),Z7145,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z366 71),Z4434,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1244 57),(R Z5308 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2074,Z5817,Z2074,Z2074⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7419 u44 44) u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4607 u117 117),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1436,(R Z5439 u117 117),Z1436,Z1436⟩,⟨(R Z2344 u125 125),Z6618,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3505,(R Z7734 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z840 65),Z4826,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1659,Z5615,Z1659,Z1659⟩,⟨Z2564,Z6893,Z2564,Z2564⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z894 84),(R Z4849 u102 102),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1733,(R Z5643 u117 117),Z1733,Z1733⟩,⟨Z2637,(R (R Z6967 u44 44) u108 108),Z2637,Z2637⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4263,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1126 u118 118),Z5242,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5741 u102 102),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7218,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u14 Z446 14),(R Z4498 u117 117),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1328,Z5356,Z1328,Z1328⟩,⟨Z2136,Z5852,Z2136,Z2136⟩,⟨Z3339,(R (R (R Z7484 u44 44) u108 108) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u93 Z644 93),Z4666,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5473,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2420,Z6757,Z2420,Z2420⟩,⟨Z3609,(R (R Z7778 u44 44) u108 108),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,Z4869,Z935,Z935⟩,⟨Z1770,(R Z5668 u117 117),Z1770,Z1770⟩,⟨Z2680,Z7038,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z315 7),Z4306,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1171 71),(R Z5263 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1987 7),Z5774,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3045 121),Z7272,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z489 u78 78),(R Z4535 u102 102),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1370,Z5374,Z1370,Z1370⟩,⟨Z2204,Z6058,Z2204,Z2204⟩,⟨Z3390,Z7602,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z720 7),Z4706,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1584,Z5497,Z1584,Z1584⟩,⟨Z2454,(R Z6808 u28 28),Z2454,Z2454⟩,⟨Z3689,(R Z7821 u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4014,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z999 84),Z4892,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1813,Z5691,Z1813,Z1813⟩,⟨Z2836,Z7084,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z337 7),(R Z4353 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1219 84),(R Z5288 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2030,Z5800,Z2030,Z2030⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z7305 u116 116),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R Z540 u79 79),Z4584,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1423,Z5403,Z1423,Z1423⟩,⟨Z2295,Z6354,Z2295,Z2295⟩,⟨Z3452,(R Z7676 u116 116),Z3452,Z3452⟩⟩,⟨⟨Z803,(R Z4788 u102 102),Z803,Z803⟩,⟨Z1634,Z5596,Z1634,Z1634⟩,⟨Z2507,Z6860,Z2507,Z2507⟩,⟨Z3739,(R (R (R Z7844 u44 44) u108 108) u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z159,(R Z4210 u102 102),Z159,Z159⟩,⟨(R u93 Z1054 93),Z5206,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z1839 u44 44),(R Z5719 u102 102),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z7149,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z370 71),Z4450,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5319,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2083,Z5823,Z2083,Z2083⟩,⟨Z3256,(R Z7446 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z575,Z4619,Z575,Z575⟩,⟨(R u84 Z1440 84),Z5449,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u126 Z2380 126),(R (R (R Z6694 u44 44) u108 108) u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3546,(R (R (R Z7744 u28 28) u44 44) u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z849 65),Z4830,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1675 1),(R Z5621 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2576,(R (R Z6897 u44 44) u108 108),Z2576,Z2576⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z902 84),(R (R Z4855 u102 102) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1752,(R Z5653 u102 102),Z1752,Z1752⟩,⟨Z2656,(R Z6980 u116 116),Z2656,Z2656⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4274,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5247 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1925,(R (R Z5748 u102 102) u117 117),Z1925,Z1925⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7234 u44 44) u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z456,Z4510,Z456,Z456⟩,⟨Z1338,Z5361,Z1338,Z1338⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5858 u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3353,(R (R Z7518 u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u14 Z657 14),Z4673,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1553,Z5479,Z1553,Z1553⟩,⟨Z2429,Z6774,Z2429,Z2429⟩,⟨Z3614,(R (R Z7799 u44 44) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3939,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z942 u20 20),Z4875,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1787,Z5673,Z1787,Z1787⟩,⟨(R (R Z2692 u20 20) u56 56),(R (R Z7049 u44 44) u108 108),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z319 71),Z4318,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1182,Z5269,Z1182,Z1182⟩,⟨(R u7 Z1996 7),(R Z5779 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3055 121),Z7277,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z493,(R Z4547 u102 102),Z493,Z493⟩,⟨Z1375,Z5380,Z1375,Z1375⟩,⟨(R Z2213 u44 44),Z6134,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3427,Z7615,Z3427,Z3427⟩⟩,⟨⟨Z758,(R Z4719 u117 117),Z758,Z758⟩,⟨(R u93 Z1592 93),Z5502,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6825 u44 44) u108 108),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3708,(R (R (R Z7828 u44 44) u108 108) u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4026,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1008 84),(R Z4899 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1817,Z5697,Z1817,Z1817⟩,⟨(R Z2848 u56 56),Z7107,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z342 7),Z4362,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u120 Z1223 120),Z5296,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2048,Z5805,Z2048,Z2048⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R Z7373 u44 44) u108 108),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R Z545 u79 79),Z4592,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1427,(R Z5408 u117 117),Z1427,Z1427⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6434 u44 44) u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3472,(R (R Z7695 u28 28) u116 116),Z3472,Z3472⟩⟩,⟨⟨(R (R Z807 u78 78) u79 79),Z4794,(R (R Z807 u78 78) u79 79),(R (R Z807 u78 78) u79 79)⟩,⟨Z1643,(R Z5600 u102 102),Z1643,Z1643⟩,⟨(R u57 Z2521 57),(R Z6872 u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3756⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4218,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1079,Z5214,Z1079,Z1079⟩,⟨Z1851,(R Z5724 u102 102),Z1851,Z1851⟩,⟨(R u57 Z2947 57),(R (R Z7159 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4464,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1276 121),Z5340,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2097 57),(R Z5828 u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7451 u28 28) u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z583,Z4632,Z583,Z583⟩,⟨(R u93 Z1479 93),(R Z5454 u102 102),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2402,Z6720,Z2402,Z2402⟩,⟨Z3563,(R Z7751 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z856 65),(R Z4834 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1695 65),Z5627,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z6913 u44 44) u108 108),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z906 84),Z4860,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1759 u102 102),(R Z5657 u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2660 u116 116),(R (R (R Z6997 u28 28) u44 44) u108 108),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z270,Z4282,Z270,Z270⟩,⟨(R u7 Z1146 7),(R Z5254 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u54 Z1934 54),Z5755,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u57 Z3021 57),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z470,(R Z4519 u102 102),Z470,Z470⟩,⟨Z1352,(R Z5365 u102 102),Z1352,Z1352⟩,⟨(R Z2183 u108 108),(R Z5865 u117 117),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3372,(R (R Z7553 u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),(R Z4679 u117 117),(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨Z1562,Z5483,Z1562,Z1562⟩,⟨Z2435,Z6785,Z2435,Z2435⟩,⟨Z3619,Z7809,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3986,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z948 84),Z4882,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1793,Z5679,Z1793,Z1793⟩,⟨(R Z2745 u61 61),(R (R Z7064 u44 44) u108 108),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z326 71),Z4334,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5275,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u71 Z2012 71),Z5788,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3059 121),(R (R Z7287 u44 44) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z512,(R Z4551 u102 102),Z512,Z512⟩,⟨Z1388,(R Z5386 u117 117),Z1388,Z1388⟩,⟨Z2232,Z6158,Z2232,Z2232⟩,⟨Z3434,(R (R (R Z7628 u44 44) u108 108) u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u14 Z771 14),Z4771,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1606,(R Z5587 u102 102),Z1606,Z1606⟩,⟨Z2484,(R Z6843 u28 28),Z2484,Z2484⟩,⟨Z3716,(R (R Z7833 u44 44) u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4042,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5196,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1822,Z5707,Z1822,Z1822⟩,⟨(R u120 Z2859 120),(R Z7131 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z362 71),Z4422,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5301,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z2061,Z5810,Z2061,Z2061⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R Z7392 u44 44) u108 108),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z551,Z4599,Z551,Z551⟩,⟨(R u84 Z1431 84),(R Z5432 u102 102),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2326,(R (R (R Z6554 u28 28) u44 44) u108 108),Z2326,Z2326⟩,⟨Z3498,(R (R Z7719 u44 44) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z817 1),Z4805,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1655 u128 128),(R Z5606 u102 102),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 Z2547 121),(R (R (R Z6879 u44 44) u108 108) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3760⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4231,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u54 Z1092 54),Z5220,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R Z1867 u116 116),(R Z5730 u102 102),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2952 121),(R Z7192 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4474,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,Z5347,Z1288,Z1288⟩,⟨(R u121 Z2115 121),Z5837,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3319,Z7469,Z3319,Z3319⟩⟩,⟨⟨Z593,Z4644,Z593,Z593⟩,⟨(R u93 Z1490 93),(R (R Z5460 u102 102) u117 117),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2407,Z6735,Z2407,Z2407⟩,⟨Z3569,(R (R Z7757 u28 28) u116 116),Z3569,Z3569⟩⟩,⟨⟨Z873,Z4839,Z873,Z873⟩,⟨(R u65 Z1703 65),Z5633,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,(R (R Z6928 u44 44) u108 108),Z2613,Z2613⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3835,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z887 u20 20),Z4844,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1724,(R Z5639 u117 117),Z1724,Z1724⟩,⟨Z2629,Z6951,Z2629,Z2629⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4254,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1119,Z5239,Z1119,Z1119⟩,⟨Z1877,(R Z5737 u102 102),Z1877,Z1877⟩,⟨(R u121 Z2961 121),Z7204,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4487,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1322,Z5353,Z1322,Z1322⟩,⟨(R u121 Z2125 121),Z5846,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3333,(R (R Z7479 u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R Z598 u108 108),Z4654,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5467,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2413,(R Z6746 u116 116),Z2413,Z2413⟩,⟨Z3577,(R (R (R Z7765 u28 28) u44 44) u108 108),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3882,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z915,Z4866,Z915,Z915⟩,⟨(R Z1764 u102 102),Z5665,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2668,(R (R Z7023 u44 44) u108 108),Z2668,Z2668⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4294,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u71 Z1165 71),(R Z5260 u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1981 7),Z5766,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3032 57),Z7262,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z486,(R Z4530 u102 102),Z486,Z486⟩,⟨(R Z1364 u28 28),(R Z5371 u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2189,Z6042,Z2189,Z2189⟩,⟨Z3385,(R Z7594 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z714 7),Z4691,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u93 Z1580 93),(R Z5490 u117 117),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2451 u79 79),Z6794,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3647,Z7818,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4006 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z969,Z4888,Z969,Z969⟩,⟨Z1802,Z5687,Z1802,Z1802⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z7078 u44 44) u108 108),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z334,Z4347,Z334,Z334⟩,⟨(R u120 Z1212 120),Z5283,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u71 Z2021 71),Z5795,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7297 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z523,Z4570,Z523,Z523⟩,⟨Z1393,Z5395,Z1393,Z1393⟩,⟨(R Z2239 u108 108),Z6314,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3446,(R (R Z7663 u44 44) u108 108),Z3446,Z3446⟩⟩,⟨⟨Z783,Z4778,Z783,Z783⟩,⟨(R (R Z1631 u28 28) u64 64),Z5592,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2504 u128 128),Z6853,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3733,(R (R Z7839 u44 44) u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4202,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,Z5201,Z1023,Z1023⟩,⟨Z1831,(R Z5715 u102 102),Z1831,Z1831⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),Z7146,(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z367 71),Z4438,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1245 57),(R Z5309 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u120 Z2075 120),Z5818,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7440 u44 44) u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4608 u117 117),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u84 Z1437 84),Z5446,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2345 u125 125),(R (R Z6638 u44 44) u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3519,(R (R (R Z7737 u28 28) u44 44) u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z843 65),(R Z4827 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),Z5616,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2570,Z6894,Z2570,Z2570⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3858,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z897,(R Z4850 u102 102),Z897,Z897⟩,⟨Z1740,Z5646,Z1740,Z1740⟩,⟨Z2651,Z6968,Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4266,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1127 u118 118),(R Z5243 u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z5742 u102 102),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7220,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z450,Z4506,Z450,Z450⟩,⟨Z1331,Z5357,Z1331,Z1331⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5853 u117 117),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3341,(R Z7486 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4668,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u126 Z1539 126),Z5475,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2423,(R (R Z6760 u44 44) u108 108),Z2423,Z2423⟩,⟨Z3610,(R (R Z7783 u44 44) u108 108),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3886,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z938 u20 20),Z4870,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1773,Z5670,Z1773,Z1773⟩,⟨(R (R Z2688 u20 20) u56 56),Z7040,(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z316 7),Z4308,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1172 71),(R (R Z5264 u102 102) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1990 7),(R Z5775 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3046 121),(R (R Z7274 u44 44) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z490,(R (R Z4539 u102 102) u117 117),Z490,Z490⟩,⟨Z1372,Z5376,Z1372,Z1372⟩,⟨Z2207,Z6102,Z2207,Z2207⟩,⟨Z3422,(R (R Z7608 u44 44) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z722 7),(R Z4714 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1586,Z5498,Z1586,Z1586⟩,⟨Z2463,Z6812,Z2463,Z2463⟩,⟨Z3691,Z7822,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4018,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1001 84),Z4893,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1814,Z5692,Z1814,Z1814⟩,⟨Z2840,(R Z7085 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R u7 Z339 7),(R Z4354 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1220 84),Z5290,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2032,Z5801,Z2032,Z2032⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7355 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R Z541 u79 79),Z4586,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1424,(R Z5404 u117 117),Z1424,Z1424⟩,⟨Z2310,Z6358,Z2310,Z2310⟩,⟨Z3454,(R (R (R Z7683 u44 44) u108 108) u116 116),Z3454,Z3454⟩⟩,⟨⟨Z804,Z4791,Z804,Z804⟩,⟨Z1635,Z5597,Z1635,Z1635⟩,⟨(R u57 Z2509 57),(R (R Z6865 u44 44) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3741,(R Z7846 u116 116),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4211 u102 102),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1072 u117 117),Z5209,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1843 u44 44),(R Z5720 u102 102),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R Z7150 u116 116),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨Z387,(R Z4454 u117 117),Z387,Z387⟩,⟨(R u121 Z1270 121),Z5321,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2086 57),(R Z5824 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3257,(R Z7447 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z577,Z4622,Z577,Z577⟩,⟨Z1443,(R Z5450 u117 117),Z1443,Z1443⟩,⟨(R u126 Z2386 126),(R Z6702 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3547,(R (R Z7746 u28 28) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z851 65),Z4831,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),Z5624,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u54 Z2579 54),Z6903,(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z903 84),(R Z4857 u102 102),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1753,(R Z5654 u102 102),Z1753,Z1753⟩,⟨Z2657,(R (R Z6988 u44 44) u108 108),Z2657,Z2657⟩⟩,⟨⟨Z247,Z4276,Z247,Z247⟩,⟨(R u7 Z1139 7),Z5249,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u54 Z1927 54),(R (R Z5749 u102 102) u117 117),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z3018,(R (R Z7244 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u14 Z459 14),Z4511,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1339,Z5362,Z1339,Z1339⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5859 u117 117),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3355,(R Z7520 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u14 Z663 14),Z4674,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1558,Z5480,Z1558,Z1558⟩,⟨Z2430,(R (R Z6775 u44 44) u108 108),Z2430,Z2430⟩,⟨Z3615,Z7803,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3943,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z943,Z4876,Z943,Z943⟩,⟨Z1788,Z5674,Z1788,Z1788⟩,⟨(R u54 Z2722 54),(R Z7051 u116 116),(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u71 Z321 71),Z4322,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1184,Z5270,Z1184,Z1184⟩,⟨(R u7 Z1997 7),Z5782,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3056 121),Z7280,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z497,(R Z4548 u102 102),Z497,Z497⟩,⟨Z1379,Z5381,Z1379,Z1379⟩,⟨(R Z2214 u44 44),Z6138,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3428,(R Z7621 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u14 Z759 14),Z4730,(R u14 Z759 14),(R u14 Z759 14)⟩,⟨(R u93 Z1594 93),(R Z5504 u117 117),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z6835 u44 44) u108 108),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3710,(R (R Z7829 u44 44) u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z88,Z4027,Z88,Z88⟩,⟨(R u84 Z1010 84),(R Z4900 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1818,Z5701,Z1818,Z1818⟩,⟨(R u120 Z2856 120),(R Z7118 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z343 7),Z4364,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u120 Z1224 120),Z5297,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2052,Z5806,Z2052,Z2052⟩,⟨(R u126 Z3205 126),(R Z7375 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z546,Z4594,Z546,Z546⟩,⟨(R u84 Z1428 84),Z5411,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6450,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3488,(R (R Z7701 u44 44) u108 108),Z3488,Z3488⟩⟩,⟨⟨(R (R Z808 u78 78) u79 79),(R Z4795 u117 117),(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,⟨Z1644,(R Z5602 u102 102),Z1644,Z1644⟩,⟨(R u121 Z2535 121),(R (R Z6874 u44 44) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3757⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4226,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1082,Z5215,Z1082,Z1082⟩,⟨Z1857,(R Z5725 u102 102),Z1857,Z1857⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7163 u44 44) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),Z4466,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),(R Z5341 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2099 57),Z5831,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7461,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z584,(R Z4635 u117 117),Z584,Z584⟩,⟨(R u93 Z1481 93),(R Z5455 u102 102),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2403,(R (R Z6727 u44 44) u108 108),Z2403,Z2403⟩,⟨Z3564,(R (R Z7752 u28 28) u116 116),Z3564,Z3564⟩⟩,⟨⟨Z859,Z4836,Z859,Z859⟩,⟨(R u65 Z1698 65),(R Z5628 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6922 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,Z4861,Z907,Z907⟩,⟨(R Z1760 u102 102),(R Z5658 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2661 u116 116),(R (R Z6999 u28 28) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z285,Z4286,Z285,Z285⟩,⟨(R u7 Z1148 7),Z5256,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u54 Z1936 54),(R Z5757 u117 117),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u57 Z3022 57),(R Z7254 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z476,(R Z4524 u102 102),Z476,Z476⟩,⟨Z1355,(R Z5366 u102 102),Z1355,Z1355⟩,⟨(R Z2185 u108 108),Z5868,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3373,(R (R (R Z7562 u44 44) u108 108) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R Z4680 u117 117),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1563,(R Z5484 u117 117),Z1563,Z1563⟩,⟨Z2439,Z6786,Z2439,Z2439⟩,⟨Z3620,(R (R Z7812 u44 44) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3988,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z950 84),Z4883,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1794,Z5680,Z1794,Z1794⟩,⟨(R u62 (R u54 Z2777 54) 62),Z7069,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4338,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1206 u56 56),Z5277,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u71 Z2013 71),Z5790,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3060 121),(R (R (R Z7288 u44 44) u108 108) u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z514,Z4554,Z514,Z514⟩,⟨Z1389,Z5389,Z1389,Z1389⟩,⟨Z2233,(R Z6162 u116 116),Z2233,Z2233⟩,⟨Z3437,(R (R Z7639 u44 44) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u14 Z774 14),(R Z4773 u102 102),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1614,Z5588,Z1614,Z1614⟩,⟨Z2489,(R (R (R Z6844 u28 28) u44 44) u108 108),Z2489,Z2489⟩,⟨Z3718,Z7834,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4046,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5197 u102 102),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1824,(R Z5710 u102 102),Z1824,Z1824⟩,⟨(R u120 Z2860 120),(R (R (R Z7133 u28 28) u44 44) u108 108),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4426 u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u120 Z1228 120),Z5302,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u120 Z2062 120),(R Z5812 u117 117),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3211,(R (R (R Z7393 u44 44) u108 108) u116 116),Z3211,Z3211⟩⟩,⟨⟨Z557,Z4601,Z557,Z557⟩,⟨Z1432,Z5435,Z1432,Z1432⟩,⟨Z2330,(R (R Z6586 u44 44) u108 108),Z2330,Z2330⟩,⟨Z3500,(R (R Z7727 u44 44) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z823 1),Z4807,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1656 u128 128),(R Z5607 u102 102),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u121 Z2548 121),(R (R Z6880 u44 44) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3762⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4232,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u54 Z1095 54),Z5221,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5731 u102 102),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u121 Z2953 121),Z7193,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4478,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5348 u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2117 121),Z5838,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3321,(R (R Z7470 u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R Z594 u108 108),Z4646,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5462 u102 102),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2408,(R Z6738 u28 28),Z2408,Z2408⟩,⟨Z3570,(R (R (R Z7759 u28 28) u44 44) u108 108),Z3570,Z3570⟩⟩,⟨⟨Z881,Z4840,Z881,Z881⟩,⟨(R u65 Z1704 65),(R Z5634 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2619,(R Z6936 u28 28),Z2619,Z2619⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3837,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z891 84),(R Z4845 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1726,Z5641,Z1726,Z1726⟩,⟨Z2632,(R (R Z6955 u44 44) u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4255,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1124 u118 118),Z5240,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1879,(R Z5738 u102 102),Z1879,Z1879⟩,⟨(R u121 Z2962 121),(R (R Z7211 u44 44) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z436,Z4490,Z436,Z436⟩,⟨Z1325,Z5354,Z1325,Z1325⟩,⟨(R u121 Z2126 121),(R Z5848 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3334,(R Z7481 u116 116),Z3334,Z3334⟩⟩,⟨⟨Z599,(R Z4658 u117 117),Z599,Z599⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5469 u117 117),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2415,(R Z6754 u28 28),Z2415,Z2415⟩,⟨Z3579,(R (R Z7768 u28 28) u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3883,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,Z4867,Z917,Z917⟩,⟨Z1765,Z5666,Z1765,Z1765⟩,⟨Z2669,(R Z7025 u116 116),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z303 7),(R Z4298 u117 117),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u71 Z1167 71),(R Z5261 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1984 7),Z5768,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3033 57),(R Z7263 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4531 u102 102),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1365 u28 28),(R Z5372 u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2200,Z6046,Z2200,Z2200⟩,⟨Z3386,(R (R Z7595 u28 28) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),(R Z4695 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u93 Z1581 93),Z5493,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2452 u79 79),Z6795,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3649,(R (R Z7819 u44 44) u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4010,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z997 84),Z4889,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1805,Z5688,Z1805,Z1805⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z7080 u116 116),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4348,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5286,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u71 Z2022 71),Z5796,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7300,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z529,(R Z4575 u117 117),Z529,Z529⟩,⟨Z1421,Z5397,Z1421,Z1421⟩,⟨(R Z2240 u108 108),(R (R Z6334 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3447,(R (R Z7669 u44 44) u108 108),Z3447,Z3447⟩⟩,⟨⟨Z801,(R Z4780 u117 117),Z801,Z801⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5593,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2505 u108 108) u128 128),Z6857,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3735,(R Z7840 u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z141,Z4206,Z141,Z141⟩,⟨(R Z1044 u29 29),Z5202,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1834,(R Z5716 u102 102),Z1834,Z1834⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),Z7147,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z368 71),Z4442,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1250 57),Z5317,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u120 Z2076 120),(R Z5819 u117 117),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3254,(R Z7442 u116 116),Z3254,Z3254⟩⟩,⟨⟨Z573,Z4614,Z573,Z573⟩,⟨(R u84 Z1438 84),Z5447,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2346 u125 125),(R (R Z6658 u44 44) u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3521,(R (R Z7739 u28 28) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z845 65),Z4828,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1672 1),Z5617,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u54 Z2572 54),Z6895,(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z899,(R Z4853 u102 102),Z899,Z899⟩,⟨Z1741,(R Z5648 u117 117),Z1741,Z1741⟩,⟨Z2652,Z6976,Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4267,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1128 u118 118),Z5245,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R Z1922 u102 102) u117 117),(R (R Z5743 u102 102) u117 117),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7223 u44 44) u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u14 Z452 14),Z4508,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1336,Z5358,Z1336,Z1336⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5855,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3351,(R (R Z7508 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u14 Z653 14),Z4670,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u126 Z1541 126),Z5476,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2426,(R Z6762 u116 116),Z2426,Z2426⟩,⟨Z3611,(R (R Z7791 u44 44) u108 108),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3895,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z940 u20 20),Z4871,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1779,Z5671,Z1779,Z1779⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z7043 u28 28),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z317 7),Z4310,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),(R Z5266 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1992 7),Z5777,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3047 121),Z7275,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4540 u102 102) u117 117),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1373,Z5377,Z1373,Z1373⟩,⟨(R Z2210 u44 44),Z6114,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3424,Z7612,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z723 7),(R Z4715 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1588,(R Z5499 u117 117),Z1588,Z1588⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z6814 u44 44) u108 108),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3696,(R (R Z7823 u44 44) u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4022,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1004 84),(R Z4894 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1815,(R Z5694 u117 117),Z1815,Z1815⟩,⟨Z2842,(R (R Z7091 u44 44) u108 108),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z340 7),(R Z4355 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5292,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2035,Z5802,Z2035,Z2035⟩,⟨(R (R Z3120 u108 108) u128 128),(R (R Z7360 u28 28) u116 116),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z543,Z4587,Z543,Z543⟩,⟨(R u84 Z1425 84),Z5406,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6378,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3456,(R (R (R Z7693 u28 28) u44 44) u108 108),Z3456,Z3456⟩⟩,⟨⟨(R (R Z805 u78 78) u79 79),Z4792,(R (R Z805 u78 78) u79 79),(R (R Z805 u78 78) u79 79)⟩,⟨Z1637,(R Z5598 u102 102),Z1637,Z1637⟩,⟨(R u57 Z2512 57),Z6869,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3753,(R (R (R Z7849 u44 44) u108 108) u116 116),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4212 u102 102),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1076,(R Z5211 u102 102),Z1076,Z1076⟩,⟨Z1845,(R (R Z5721 u102 102) u117 117),Z1845,Z1845⟩,⟨(R u57 Z2940 57),(R (R Z7154 u44 44) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4455 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),(R Z5323 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2089 57),Z5826,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R (R Z7449 u28 28) u44 44) u108 108),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z578,Z4627,Z578,Z578⟩,⟨(R u93 Z1475 93),Z5452,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R (R Z2396 u78 78) u102 102),Z6717,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3550,(R Z7749 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z853 65),Z4832,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1692 65),Z5625,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2584 u58 58),Z6905,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3863,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z904 84),(R Z4858 u102 102),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1754,(R Z5655 u102 102),Z1754,Z1754⟩,⟨Z2658,(R Z6990 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u14 Z261 14),Z4278,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u7 Z1141 7),Z5250,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1928,(R Z5752 u102 102),Z1928,Z1928⟩,⟨(R u57 Z3019 57),(R Z7249 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z460,(R Z4514 u102 102),Z460,Z460⟩,⟨Z1340,(R Z5363 u102 102),Z1340,Z1340⟩,⟨Z2171,Z5862,Z2171,Z2171⟩,⟨Z3357,(R (R (R Z7527 u28 28) u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R (R u14 Z673 14) u30 30),(R Z4677 u117 117),(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,⟨Z1559,Z5481,Z1559,Z1559⟩,⟨Z2432,(R Z6777 u116 116),Z2432,Z2432⟩,⟨Z3616,(R Z7806 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3967,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z945 84),Z4877,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1790,Z5675,Z1790,Z1790⟩,⟨Z2731,(R Z7058 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u71 Z322 71),(R Z4326 u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1196,Z5271,Z1196,Z1196⟩,⟨(R u71 Z2007 71),(R Z5784 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3057 121),(R Z7281 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z500,(R Z4549 u102 102),Z500,Z500⟩,⟨Z1381,Z5382,Z1381,Z1381⟩,⟨Z2226,Z6142,Z2226,Z2226⟩,⟨Z3430,Z7622,Z3430,Z3430⟩⟩,⟨⟨(R u14 Z762 14),Z4768,(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1597,(R Z5505 u117 117),Z1597,Z1597⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6840 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3713,(R Z7830 u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4030,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1013 84),Z5193,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1819,(R Z5703 u117 117),Z1819,Z1819⟩,⟨(R u120 Z2857 120),(R (R Z7124 u44 44) u108 108),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4366,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1225 84),Z5298,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2053 u56 56),(R Z5807 u117 117),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 Z3206 126),(R (R Z7379 u44 44) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z547,Z4597,Z547,Z547⟩,⟨(R u84 Z1429 84),(R Z5413 u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2321 u61 61),(R (R Z6518 u44 44) u108 108),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3489,(R (R Z7708 u44 44) u108 108),Z3489,Z3489⟩⟩,⟨⟨(R Z809 u79 79),Z4797,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1649,(R Z5603 u102 102),Z1649,Z1649⟩,⟨(R u121 Z2541 121),Z6875,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3758⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4229,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1088,Z5216,Z1088,Z1088⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5726 u102 102),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u121 Z2949 121),(R (R Z7167 u44 44) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4467,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5344,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u57 Z2100 57),(R Z5833 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3317,(R (R Z7464 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z586,(R Z4636 u117 117),Z586,Z586⟩,⟨(R u93 Z1484 93),(R Z5457 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2404,Z6728,Z2404,Z2404⟩,⟨Z3566,(R Z7753 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z864,Z4837,Z864,Z864⟩,⟨(R u65 Z1700 65),Z5630,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2611 u118 118),Z6925,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z908,Z4862,Z908,Z908⟩,⟨(R Z1761 u102 102),(R (R Z5659 u102 102) u117 117),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2662 u116 116),(R (R Z7005 u44 44) u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R Z294 u78 78),Z4289,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1149 7),Z5257,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1937,Z5760,Z1937,Z1937⟩,⟨(R u57 Z3029 57),(R (R Z7255 u28 28) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z480,(R Z4526 u102 102),Z480,Z480⟩,⟨Z1358,(R Z5367 u102 102),Z1358,Z1358⟩,⟨(R Z2186 u108 108),(R Z5871 u117 117),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3375,(R Z7588 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),Z4686,(R (R (R u14 Z678 14) u30 30) u46 46),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨(R Z1574 u29 29),Z5487,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2444,Z6788,Z2444,Z2444⟩,⟨Z3635,(R (R (R Z7813 u44 44) u108 108) u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z61,Z3990,Z61,Z61⟩,⟨(R u84 Z952 84),Z4884,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1796,Z5682,Z1796,Z1796⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z7072 u28 28),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4342,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5279,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u71 Z2016 71),Z5791,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3069,(R (R Z7289 u44 44) u108 108),Z3069,Z3069⟩⟩,⟨⟨Z515,Z4562,Z515,Z515⟩,⟨Z1390,Z5391,Z1390,Z1390⟩,⟨(R Z2236 u108 108),Z6166,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3439,(R Z7641 u116 116),Z3439,Z3439⟩⟩,⟨⟨Z775,Z4774,Z775,Z775⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5589,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2495,(R Z6845 u28 28),Z2495,Z2495⟩,⟨Z3719,(R Z7835 u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4047,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5198,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1825,(R Z5711 u102 102),Z1825,Z1825⟩,⟨Z2868,(R (R Z7135 u28 28) u116 116),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z364 71),(R Z4427 u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1235,(R Z5303 u117 117),Z1235,Z1235⟩,⟨(R u120 Z2064 120),(R Z5813 u117 117),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3231,(R Z7401 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4602,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u84 Z1434 84),Z5437,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2334,Z6590,Z2334,Z2334⟩,⟨Z3501,(R (R (R Z7728 u44 44) u108 108) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z825 1),Z4808,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1657 u128 128),Z5611,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2556 u117 117),(R Z6881 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4234,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1103,(R Z5236 u102 102),Z1103,Z1103⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5732 u102 102),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u121 Z2955 121),(R (R Z7198 u44 44) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4484,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5350,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2119 121),(R Z5839 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3322,(R Z7472 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R Z595 u108 108),Z4647,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5463 u102 102),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2409,Z6742,Z2409,Z2409⟩,⟨Z3572,(R (R Z7761 u28 28) u116 116),Z3572,Z3572⟩⟩,⟨⟨Z882,Z4841,Z882,Z882⟩,⟨Z1706,Z5636,Z1706,Z1706⟩,⟨Z2620,Z6939,Z2620,Z2620⟩,Z3825⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30833 ok30833)
