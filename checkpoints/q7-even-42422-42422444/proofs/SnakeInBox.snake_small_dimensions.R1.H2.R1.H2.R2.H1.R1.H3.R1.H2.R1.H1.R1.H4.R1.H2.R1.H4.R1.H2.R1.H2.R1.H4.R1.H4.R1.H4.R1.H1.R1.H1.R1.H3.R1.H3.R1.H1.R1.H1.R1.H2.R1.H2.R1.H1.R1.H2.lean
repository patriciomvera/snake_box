import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s35650 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211625) (lf 57349) (lf 57349)) (node (lf 15235113123) (lf 1035922480751755308) (lf 15235113123) (lf 15235113123)) (node (lf 125907571875973) (lf 1026943867054456908) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407411765419) (lf 1130517867088445482) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 221195) (lf 98964502642699) (lf 221195) (lf 221195)) (node (lf 90068884478223274941366282) (lf 981884780365168694) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 1117010363788755030) (lf 5436465227) (lf 5436465227)) (node (lf 2007219) (lf 666607517547266056) (lf 2007219) (lf 2007219))) (node (node (lf 5570224147) (lf 123154631475296) (lf 5570224147) (lf 5570224147)) (node (lf 11879686289) (lf 1008916274136809530) (lf 11879686289) (lf 11879686289)) (node (lf 1108007568553951382) (lf 1103489669972656136) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3195139) (lf 7674755343157132083220) (lf 3195139) (lf 3195139))) (node (node (lf 101715631349909) (lf 1080947481909264408) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115288703129) (lf 1008911878103760960) (lf 106115288703129) (lf 106115288703129)) (node (lf 141302345375905) (lf 1130525562327777302) (lf 141302345375905) (lf 141302345375905)) (node (lf 3260715) (lf 130854232637528) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597573) (lf 3539315) (lf 1597573) (lf 1597573)) (node (lf 125906229436579) (lf 9150404814656219037748) (lf 125906229436579) (lf 125906229436579)) (node (lf 117661570236610) (lf 131955757547606) (lf 117661570236610) (lf 117661570236610)) (node (lf 69826572574827) (lf 1130525564072607792) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 139275) (lf 128649974464523) (lf 139275) (lf 139275)) (node (lf 26941055082509) (lf 8855337975369133785142) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 1053962168028708954) (lf 1712209) (lf 1712209)) (node (lf 8523817079) (lf 104462732165128) (lf 8523817079) (lf 8523817079))) (node (node (lf 1243006692703223812) (lf 98966247473176) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12148170915) (lf 1053965465221333050) (lf 12148170915) (lf 12148170915)) (node (lf 6376087579) (lf 1130496974353940492) (lf 6376087579) (lf 6376087579)) (node (lf 3227913) (lf 999883785980543002) (lf 3227913) (lf 3227913))) (node (node (lf 12684894363) (lf 981879282807029804) (lf 12684894363) (lf 12684894363)) (node (lf 12685058221) (lf 1008916274136842312) (lf 12685058221) (lf 12685058221)) (node (lf 15504007363) (lf 1103475377931894816) (lf 15504007363) (lf 15504007363)) (lf 3359031))) (node (node (node (lf 2483200005) (lf 3473791) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912192639614982) (lf 900818886621462580) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14027399365) (lf 128658162139236) (lf 14027399365) (lf 14027399365)) (node (lf 131407411994799) (lf 138001864179780) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1433739) (lf 1138764) (lf 1433739) (lf 1433739)) (node (lf 8707709976289488437388) (lf 8412697182392592056374) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132506252353681) (lf 8855491123045232099428) (lf 132506252353681) (lf 132506252353681)) (node (lf 1117028512710705334) (lf 666609716570521612) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 84023517546404981246148614) (lf 8265006119719660945432) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857884217955877012) (lf 136347898544186) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 191321466421324) (lf 1103475377126588436) (lf 191321466421324) (lf 191321466421324)) (node (lf 3178773) (lf 882806693175001126) (lf 3178773) (lf 3178773))) (node (node (lf 1318945) (lf 11543347244) (lf 1318945) (lf 1318945)) (node (lf 106115691421857) (lf 9150548940839411433544) (lf 106115691421857) (lf 106115691421857)) (node (lf 1892455) (lf 1130496975964553252) (lf 1892455) (lf 1892455)) (lf 3547567))) (node (node (node (lf 319495) (lf 981879286095626284) (lf 319495) (lf 319495)) (node (lf 12416589989) (lf 8855401024664405458996) (lf 12416589989) (lf 12416589989)) (node (lf 981897982089117834) (lf 8855419057754612645974) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507057660081) (lf 1130525565817438282) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 9731940489) (lf 16643981323) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 9150639002936354357302) (lf 16040452263) (lf 16040452263)) (node (lf 14698569923) (lf 1103463281693196296) (lf 14698569923) (lf 14698569923)) (node (lf 2105533) (lf 104463000600588) (lf 2105533) (lf 2105533))) (node (node (lf 18143619768329) (lf 10201579544) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015642742935) (lf 123158187999296) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008928926708973774) (lf 1130491477466808342) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3211553) (lf 1071950177185234986) (lf 3211553) (lf 3211553))) (node (node (lf 123708011454609) (lf 9150548925446248644652) (lf 123708011454609) (lf 123708011454609)) (node (lf 5570650179) (lf 1035937873914544200) (lf 5570650179) (lf 5570650179)) (node (lf 8121098341) (lf 134702926446630) (lf 8121098341) (lf 8121098341)) (lf 3342673)))) (node (node (node (node (lf 548869) (lf 3391851) (lf 548869) (lf 548869)) (node (lf 29140078338053) (lf 9150666019036560490540) (lf 29140078338053) (lf 29140078338053)) (node (lf 1026930679425286276) (lf 1117018059967332428) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9224444023324234301610) (lf 1130534359763107882) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1269899) (lf 1008906378532012039) (lf 1269899) (lf 1269899)) (node (lf 129204361732267) (lf 1080963973643714614) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731147) (lf 8855446081551400173658) (lf 7449731147) (lf 7449731147)) (node (lf 2023603) (lf 675614716802023432) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 1080992560946429959) (lf 12013707411) (lf 12013707411)) (node (lf 132503030833297) (lf 136347495530554) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426882121) (lf 1130517864806744072) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260675) (lf 828753600967917590) (lf 3260675) (lf 3260675))) (node (node (lf 720660063086346376) (lf 7379508371979579588652) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953526425) (lf 9150611986836148224064) (lf 12953526425) (lf 12953526425)) (node (lf 1153045214564843680) (lf 1130493676758532122) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3457325) (lf 114361960693840) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335443) (lf 3424633) (lf 1335443) (lf 1335443)) (node (lf 12148056197) (lf 1026919677798334516) (lf 12148056197) (lf 12148056197)) (node (lf 126458200178882) (lf 125358956118106) (lf 126458200178882) (lf 126458200178882)) (node (lf 69826438324271) (lf 16845881528) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 647185) (lf 9329164346) (lf 647185) (lf 647185)) (node (lf 97318390292645) (lf 100064014467126) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192781) (lf 8634103170363527299168) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523800679) (lf 5534689831825006821388) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268876933) (lf 8264961083723387158552) (lf 10268876933) (lf 10268876933)) (node (lf 819754100241744018) (lf 1053967664244621370) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 52232909905947) (lf 138001058463756) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178765) (lf 828753601907441700) (lf 3178765) (lf 3178765))) (node (node (lf 12684894349) (lf 105564659515436) (lf 12684894349) (lf 12684894349)) (node (lf 105565935550638) (lf 109959619117128) (lf 105565935550638) (lf 105565935550638)) (node (lf 8634112179769926238370) (lf 134702523744288) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3359035))) (node (node (node (lf 10000343173) (lf 10200743943) (lf 10000343173) (lf 10000343173)) (node (lf 15503515811) (lf 900818889976905780) (lf 15503515811) (lf 15503515811)) (node (lf 114362699776136) (lf 128658296356966) (lf 114362699776136) (lf 114362699776136)) (node (lf 1080995317913600174) (lf 16845881432) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1187857) (lf 14362435670) (lf 1187857) (lf 1187857)) (node (lf 7449485359) (lf 8486511180285328752694) (lf 7449485359) (lf 7449485359)) (node (lf 1080987069898670224) (lf 1080989263351119972) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 140754200477940) (lf 8781325796003048243212) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 118207768879251) (lf 9150485864056349065240) (lf 118207768879251) (lf 118207768879251)) (node (lf 1396146124410372118) (lf 8043681241621995257920) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 69825498701911) (lf 138001058529300) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162391) (lf 999900283486847014) (lf 3162391) (lf 3162391))) (node (node (lf 10625612834976808763408) (lf 117659287601196) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 106115691323553) (lf 8412724213885960978504) (lf 106115691323553) (lf 106115691323553)) (node (lf 16040911075) (lf 138001058660388) (lf 16040911075) (lf 16040911075)) (lf 3260741))) (node (node (node (lf 9740205138888510980100) (lf 1080958476085460999) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 828759099600830600) (lf 8855419039062914973748) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8634058124478159274122) (lf 8855446079352376918102) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1085498367919390896) (lf 1103512764549021776) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10805715081) (lf 1026938369496236043) (lf 10805715081) (lf 10805715081)) (node (lf 35737416622125) (lf 1116992771602710582) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232775721043) (lf 1103469878763061256) (lf 52232775721043) (lf 52232775721043)) (node (lf 1153058959936815292) (lf 6493929535256949604372) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 48930482233365) (lf 8486511163792654336024) (lf 48930482233365) (lf 48930482233365)) (node (lf 9076653869361651925142) (lf 131954281152576) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610177982670) (lf 1130496975025029142) (lf 122610177982670) (lf 122610177982670)) (node (lf 3178789) (lf 104465416519728) (lf 3178789) (lf 3178789))) (node (node (lf 2885984291) (lf 8855419034664868462636) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 1080973870188331080) (lf 15235326147) (lf 15235326147)) (node (lf 1621357445350457416) (lf 1130517866820010022) (lf 1621357445350457416) (lf 1621357445350457416)) (lf 3490135)))) (node (node (node (node (lf 286731) (lf 3285391) (lf 286731) (lf 286731)) (node (lf 10773348927599370608674) (lf 7379517383576880857140) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 14430052547) (lf 1117024657037197388) (lf 14430052547) (lf 14430052547)) (node (lf 15906726117) (lf 138001461411888) (lf 15906726117) (lf 15906726117))) (node (node (lf 9887652990688889487364) (lf 100064014286859) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8633859947400709554314) (lf 8412580088802280210486) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966989007) (lf 8634103167064992415834) (lf 14966989007) (lf 14966989007)) (node (lf 1859795) (lf 828753600028393480) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 6715389545532692463640) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607889) (lf 15435874362) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332287234073) (lf 1103512759717183496) (lf 53332287234073) (lf 53332287234073)) (node (lf 3416479) (lf 104463671689238) (lf 3416479) (lf 3416479))) (node (node (lf 828750302635262088) (lf 8412526040109193527340) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 172627285393450) (lf 9150620994035402981440) (lf 172627285393450) (lf 172627285393450)) (node (lf 7181475939) (lf 138001058578458) (lf 7181475939) (lf 7181475939)) (node (lf 3260721) (lf 1071971067906162768) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1089541) (lf 3539321) (lf 1089541) (lf 1089541)) (node (lf 125905692565637) (lf 7379562419573154644020) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120437257) (lf 14630764634) (lf 44535120437257) (lf 44535120437257)) (node (lf 110620845065368920025317422) (lf 138002669437008) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 253959) (lf 1026926277485690944) (lf 253959) (lf 253959)) (node (lf 130304007577741) (lf 125356540198966) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901350691461298454544) (lf 9150621011627589025888) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7986798647) (lf 6124985642184786214924) (lf 7986798647) (lf 7986798647))) (node (node (lf 810731505810817156) (lf 10201022488) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 169328347742228) (lf 1053968763756265530) (lf 169328347742228) (lf 169328347742228)) (node (lf 122610245001371) (lf 134699570364428) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326221) (lf 792723700276658212) (lf 3326221) (lf 3326221))) (node (node (lf 103364428988556) (lf 9150449846254446313516) (lf 103364428988556) (lf 103364428988556)) (node (lf 12819284142) (lf 125357748158536) (lf 12819284142) (lf 12819284142)) (node (lf 1603336999258325028) (lf 1130517866417356832) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3522875))) (node (node (node (lf 11074117765) (lf 1116976278524854279) (lf 11074117765) (lf 11074117765)) (node (lf 127005875298467) (lf 123157382692916) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829174300739) (lf 131957099724906) (lf 58829174300739) (lf 58829174300739)) (node (lf 7584211025) (lf 138004682752110) (lf 7584211025) (lf 7584211025))) (node (node (lf 5435957261) (lf 15033524320) (lf 5435957261) (lf 5435957261)) (node (lf 11879702699) (lf 8634103147273783115830) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 1053968765098475622) (lf 6107619411) (lf 6107619411)) (node (lf 140754200461496) (lf 855777397084340236) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 117657945956498) (lf 117657945423896) (lf 117657945956498) (lf 117657945956498)) (node (lf 1396180759362191382) (lf 900825487046672448) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 69825364451407) (lf 1130514567077117972) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293463) (lf 792726998811541546) (lf 3293463) (lf 3293463))) (node (node (lf 10805780625) (lf 126455380754476) (lf 10805780625) (lf 10805780625)) (node (lf 7121298999747529801888) (lf 8486529204579442917448) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16577781927) (lf 134701180977188) (lf 16577781927) (lf 16577781927)) (lf 3244363))) (node (node (node (lf 110511187370117) (lf 94567329153068) (lf 110511187370117) (lf 110511187370117)) (node (lf 101166882275464) (lf 8634112153373526245428) (lf 101166882275464) (lf 101166882275464)) (node (lf 5167996997) (lf 9150611998930776129622) (lf 5167996997) (lf 5167996997)) (node (lf 974947) (lf 138004682096728) (lf 974947) (lf 974947))) (node (node (lf 14027071633) (lf 1026940568519524363) (lf 14027071633) (lf 14027071633)) (node (lf 11215908654132681342992) (lf 1008911876090232890) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 103367511432038939215151126) (lf 1130494775062216712) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249018097) (lf 6493974571253223391252) (lf 17249018097) (lf 17249018097))) (node (node (lf 10330573011789929414664) (lf 8855464059666025971736) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115288719541) (lf 8412679173491640680512) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332690018385) (lf 138001058545686) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211559) (lf 107764891713604) (lf 3211559) (lf 3211559))) (node (node (lf 11208532131) (lf 8486529189186280128556) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 15301640268) (lf 14161633475) (lf 14161633475)) (node (lf 61030076604459) (lf 1130534359494672422) (lf 61030076604459) (lf 61030076604459)) (lf 3211615)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185315) (lf 8412535051706494795828) (lf 11611185315) (lf 11611185315)) (node (lf 15503909065) (lf 123159664394326) (lf 15503909065) (lf 15503909065)) (node (lf 15906676909) (lf 1130517867491098672) (lf 15906676909) (lf 15906676909))) (node (node (lf 9887797121270128132100) (lf 123151745236999) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1417261) (lf 864791192469504054) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 8634112174264247173210) (lf 16040714443) (lf 16040714443)) (node (lf 2040053) (lf 936849886690279432) (lf 2040053) (lf 2040053))) (node (node (lf 1220629) (lf 8412490000317058220056) (lf 1220629) (lf 1220629)) (node (lf 3959857203) (lf 981902372551442490) (lf 3959857203) (lf 3959857203)) (node (lf 12691900403601495359512) (lf 1130491476795719692) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3547567) (lf 936831191771381782) (lf 3547567) (lf 3547567))) (node (node (lf 14698111123) (lf 8412535047308448284716) (lf 14698111123) (lf 14698111123)) (node (lf 1414162721943142426) (lf 9150666030031676768320) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15772459235) (lf 1130525562596212762) (lf 15772459235) (lf 15772459235)) (lf 3391797))) (node (node (node (lf 4630585349) (lf 3359103) (lf 4630585349) (lf 4630585349)) (node (lf 56628540137507) (lf 8412580087702768582708) (lf 56628540137507) (lf 56628540137507)) (node (lf 5973352521) (lf 131956428636256) (lf 5973352521) (lf 5973352521)) (node (lf 132507192090799) (lf 138003608961118) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 81605370723245044590002182) (lf 13422362631) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707709976289488486564) (lf 136351656640566) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 132506252353743) (lf 8634112179761805312100) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712130743) (lf 855765302456254476) (lf 16712130743) (lf 16712130743))) (node (node (lf 47832447000599) (lf 1080947480969297944) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716973625493) (lf 1117021358502264890) (lf 101716973625493) (lf 101716973625493)) (node (lf 1126020317460381850) (lf 1103469879568367636) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3260687) (lf 828755801064947750) (lf 3260687) (lf 3260687))) (node (node (lf 6375612447) (lf 8043681230626878980140) (lf 6375612447) (lf 6375612447)) (node (lf 175926222913568) (lf 136352864600136) (lf 175926222913568) (lf 175926222913568)) (node (lf 1099008066820260004) (lf 1130534359092019232) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3440961))) (node (node (node (lf 13221798021) (lf 94561892663307) (lf 13221798021) (lf 13221798021)) (node (lf 11208532105) (lf 131953475846196) (lf 11208532105) (lf 11208532105)) (node (lf 99740291233317385788735498) (lf 16107159664) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657386792661942320) (lf 1103512763743715396) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 3288604689) (lf 15704612970) (lf 3288604689) (lf 3288604689)) (node (lf 11745452199) (lf 8855473083357955145782) (lf 11745452199) (lf 11745452199)) (node (lf 12470404365078690807826) (lf 9150666053121420951658) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2056429) (lf 104465953816588) (lf 2056429) (lf 2056429))) (node (node (lf 1253401) (lf 126454038577176) (lf 1253401) (lf 1253401)) (node (lf 135802505339063) (lf 1008911876090331200) (lf 135802505339063) (lf 135802505339063)) (node (lf 123710025195735) (lf 1103512760522489876) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195163) (lf 104465013866538) (lf 3195163) (lf 3195163))) (node (node (lf 15100813457) (lf 8043744281021662281772) (lf 15100813457) (lf 15100813457)) (node (lf 9445602264933327044768) (lf 1026930674659786824) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6913040457) (lf 1130496976098770982) (lf 6913040457) (lf 6913040457)) (lf 3211601))) (node (node (node (lf 13490069641) (lf 12080734260) (lf 13490069641) (lf 13490069641)) (node (lf 58827026571307) (lf 1053941277307781172) (lf 58827026571307) (lf 58827026571307)) (node (lf 5436448781) (lf 1035945570495938646) (lf 5436448781) (lf 5436448781)) (node (lf 2023669) (lf 5903624711100845686792) (lf 2023669) (lf 2023669))) (node (node (lf 1543675923) (lf 1026943867054456839) (lf 1543675923) (lf 1543675923)) (node (lf 12953460911) (lf 1116998268757737530) (lf 12953460911) (lf 12953460911)) (node (lf 14430134423) (lf 134702523547656) (lf 14430134423) (lf 14430134423)) (node (lf 17248952513) (lf 104465953882132) (lf 17248952513) (lf 17248952513))) (node (node (lf 88520954929289) (lf 9150620972045170425880) (lf 88520954929289) (lf 88520954929289)) (node (lf 136902151184567) (lf 8486484164185122619456) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510288929) (lf 1130514567211335702) (lf 6510288929) (lf 6510288929)) (node (lf 3326247) (lf 936856486981271620) (lf 3326247) (lf 3326247))) (node (node (lf 11476983971) (lf 1026915281496997932) (lf 11476983971) (lf 11476983971)) (node (lf 97926681079912863791333380) (lf 16643981388) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1630361895557480490) (lf 138001058709546) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3342687))))) (node (node (node (node (node (lf 90117) (lf 3228009) (lf 90117) (lf 90117)) (node (lf 8338730055520019054755) (lf 8855491092258906521644) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125357748953282) (lf 1117015860944044108) (lf 125357748953282) (lf 125357748953282)) (node (lf 129207851638955) (lf 134701583630378) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 352267) (lf 100059450884107) (lf 352267) (lf 352267)) (node (lf 90068884532267570048622602) (lf 1008906378532044854) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6376005711) (lf 8412724223781565628506) (lf 6376005711) (lf 6376005711)) (node (lf 2056439) (lf 5903633718300100444168) (lf 2056439) (lf 2056439))) (node (node (lf 5570256915) (lf 1080989262411497479) (lf 5570256915) (lf 5570256915)) (node (lf 16174686381) (lf 1080973869248479290) (lf 16174686381) (lf 16174686381)) (node (lf 53332287348809) (lf 1130511267736879112) (lf 53332287348809) (lf 53332287348809)) (node (lf 3219847) (lf 6493974572352735019030) (lf 3219847) (lf 3219847))) (node (node (lf 101715094446217) (lf 1116976278928293912) (lf 101715094446217) (lf 101715094446217)) (node (lf 136902151184565) (lf 8486529200181396406336) (lf 136902151184565) (lf 136902151184565)) (node (lf 140752589668560) (lf 1103512760656707606) (lf 140752589668560) (lf 140752589668560)) (node (lf 3375405) (lf 936856487383924804) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 12148121765) (lf 900818886352912436) (lf 12148121765) (lf 12148121765)) (node (lf 126457663258818) (lf 136353804124246) (lf 126457663258818) (lf 126457663258818)) (node (lf 69826572574823) (lf 1103512762401538096) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 139271) (lf 131948912001035) (lf 139271) (lf 139271)) (node (lf 1351106279510458404) (lf 9150485880549023481910) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 62127843434569) (lf 9150666044325327929434) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147495) (lf 7674728314962298044424) (lf 8121147495) (lf 8121147495))) (node (node (lf 10268876947) (lf 8855247886883911794712) (lf 10268876947) (lf 10268876947)) (node (lf 12148170899) (lf 1117015860944044090) (lf 12148170899) (lf 12148170899)) (node (lf 6107586635) (lf 1103478675124649996) (lf 6107586635) (lf 6107586635)) (node (lf 3260681) (lf 828753601639006240) (lf 3260681) (lf 3260681))) (node (node (lf 10403094669) (lf 1053936877918699564) (lf 10403094669) (lf 10403094669)) (node (lf 1548469) (lf 1053952271081635912) (lf 1548469) (lf 1548469)) (node (lf 15504007331) (lf 1130496975696117792) (lf 15504007331) (lf 15504007331)) (lf 3408183))) (node (node (node (lf 4630683653) (lf 3506559) (lf 4630683653) (lf 4630683653)) (node (lf 10847144912193109417990) (lf 109963242962996) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13490495625) (lf 131956697071716) (lf 13490495625) (lf 13490495625)) (node (lf 1080995317913796814) (lf 138002266832970) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1695883) (lf 117653516156939) (lf 1695883) (lf 1695883)) (node (lf 1433647) (lf 8486484158687564480566) (lf 1433647) (lf 1433647)) (node (lf 1080987069898670280) (lf 9150639028225121796196) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2039929) (lf 8191020978444014092300) (lf 2039929) (lf 2039929))) (node (node (lf 84023517546408279848181766) (lf 8486367048604578218008) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9002857885867424645268) (lf 900825483691229248) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1826911) (lf 1103478675661520916) (lf 1826911) (lf 1826911)) (node (lf 3195157) (lf 909828290939273254) (lf 3195157) (lf 3195157))) (node (node (lf 35736342749209) (lf 1026915279751970860) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115691389105) (lf 963880279876485192) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913024039) (lf 1103478676735262756) (lf 6913024039) (lf 6913024039)) (lf 3178821))) (node (node (node (lf 1122313) (lf 1026915279751708679) (lf 1122313) (lf 1122313)) (node (lf 11879620745) (lf 963869284760207412) (lf 11879620745) (lf 11879620745)) (node (lf 1053955576127045770) (lf 9150566962934502342742) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 141303419117745) (lf 1130534361910591562) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10805715085) (lf 16644137080) (lf 10805715085) (lf 10805715085)) (node (lf 16040583343) (lf 1053942376819408950) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 1103464381204840456) (lf 14698569875) (lf 14698569875)) (node (lf 2007277) (lf 999876089399148556) (lf 2007277) (lf 2007277))) (node (node (lf 48930482233367) (lf 8265105198911463276568) (lf 48930482233367) (lf 48930482233367)) (node (lf 135802505322647) (lf 125357211287616) (lf 135802505322647) (lf 135802505322647)) (node (lf 123160269373654) (lf 1103473178237517846) (lf 123160269373654) (lf 123160269373654)) (node (lf 3244321) (lf 104465954111536) (lf 3244321) (lf 3244321))) (node (node (lf 1008911880453030032) (lf 8412697176895033917484) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1614019) (lf 8855491107652069310536) (lf 1614019) (lf 1614019)) (node (lf 7584129097) (lf 138001461329958) (lf 7584129097) (lf 7584129097)) (lf 3227987)))) (node (node (node (node (lf 286727) (lf 3457387) (lf 286727) (lf 286727)) (node (lf 55528894341157) (lf 1080958477025542188) (lf 55528894341157) (lf 55528894341157)) (node (lf 125357547602052) (lf 1080990361923141708) (lf 125357547602052) (lf 125357547602052)) (node (lf 9224435015574619766954) (lf 134702523875376) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1400971) (lf 1008906378532012043) (lf 1400971) (lf 1400971)) (node (lf 129204227498147) (lf 1116992771199549494) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449862223) (lf 9150593986731289870426) (lf 7449862223) (lf 7449862223)) (node (lf 2056419) (lf 6493974564656153624584) (lf 2056419) (lf 2056419))) (node (node (lf 14161191059) (lf 1117021359777448042) (lf 14161191059) (lf 14161191059)) (node (lf 12953460881) (lf 14362001466) (lf 12953460881) (lf 12953460881)) (node (lf 48934106505241) (lf 134699301928968) (lf 48934106505241) (lf 48934106505241)) (node (lf 3285391) (lf 855780696290361366) (lf 3285391) (lf 3285391))) (node (node (lf 828750302635278484) (lf 98967589650476) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16711688377) (lf 1026926276613275712) (lf 16711688377) (lf 16711688377)) (node (lf 140752589553824) (lf 1130494776270176282) (lf 140752589553824) (lf 140752589553824)) (node (lf 3178801) (lf 122058542137432) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (node (lf 15369412773) (lf 1053941275965210676) (lf 15369412773) (lf 15369412773)) (node (lf 1646665) (lf 126458467762266) (lf 1646665) (lf 1646665)) (node (lf 69826438291535) (lf 134703329247300) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 253963) (lf 105562445021248) (lf 253963) (lf 253963)) (node (lf 97318390292621) (lf 117659958689846) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192777) (lf 8855464099248444571744) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523800663) (lf 5682263784414951669772) (lf 8523800663) (lf 8523800663))) (node (node (lf 12147957909) (lf 8412535036313332006936) (lf 12147957909) (lf 12147957909)) (node (lf 1482805) (lf 1080989262411497530) (lf 1482805) (lf 1482805)) (node (lf 52232909840411) (lf 138001461116940) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195149) (lf 855777398694952996) (lf 3195149) (lf 3195149))) (node (node (lf 87971266199692) (lf 8412580083304722071596) (lf 87971266199692) (lf 87971266199692)) (node (lf 12886466742) (lf 117661166649416) (lf 12886466742) (lf 12886466742)) (node (lf 1876069) (lf 138001058627616) (lf 1876069) (lf 1876069)) (lf 3391803))) (node (node (node (lf 11074084997) (lf 10200743947) (lf 11074084997) (lf 11074084997)) (node (lf 12282355879) (lf 12080218164) (lf 12282355879) (lf 12282355879)) (node (lf 1663051) (lf 131956831289446) (lf 1663051) (lf 1663051)) (node (lf 1080995317645164718) (lf 134705074126942) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1140957193) (lf 14630871130) (lf 1140957193) (lf 1140957193)) (node (lf 3154468903) (lf 9150593966940080570422) (lf 3154468903) (lf 3154468903)) (node (lf 8855446076609906933904) (lf 1117018060370149476) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1153058410315284664) (lf 855774098549407756) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 118209782161559) (lf 900803496814116888) (lf 118209782161559) (lf 118209782161559)) (node (lf 1396180759362289702) (lf 8265042170506912530496) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 69825498701903) (lf 138001461182484) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211543) (lf 1071957877524906022) (lf 3211543) (lf 3211543))) (node (node (lf 10625756950164884619280) (lf 119858310889516) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 141300197744817) (lf 8634085142770878251080) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504007335) (lf 138001461313572) (lf 15504007335) (lf 15504007335)) (lf 3342661))) (node (node (node (lf 9740205143286557491204) (lf 1080958476085461003) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 101166882275492) (lf 8486529193584326639668) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535388921925) (lf 9150593984532266614870) (lf 44535388921925) (lf 44535388921925)) (node (lf 9445818464107209818288) (lf 1130534362313244752) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 11879456905) (lf 117657073336406) (lf 11879456905) (lf 11879456905)) (node (lf 35737416605713) (lf 900825483422728250) (lf 35737416605713) (lf 35737416605713)) (node (lf 48934106587159) (lf 1130491476527284232) (lf 48934106587159) (lf 48934106587159)) (node (lf 1720444884563640414) (lf 828744804740546580) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 48929945329673) (lf 9150593950447406153752) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076626847213796245654) (lf 136352327729216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843297) (lf 1103478675795738646) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 936845485422542896) (lf 3195173) (lf 3195173))) (node (node (lf 2886000675) (lf 9150566939844758159404) (lf 2886000675) (lf 2886000675)) (node (lf 1663171) (lf 14362001484) (lf 1663171) (lf 1663171)) (node (lf 1621361843396968520) (lf 134701315194918) (lf 1621361843396968520) (lf 1621361843396968520)) (lf 3277145)))) (node (node (node (node (lf 286739) (lf 3309935) (lf 286739) (lf 286739)) (node (lf 10773348923200854310916) (lf 100067638165556) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503794371) (lf 131949851967564) (lf 15503794371) (lf 15503794371)) (node (lf 15906726061) (lf 1103489672657010736) (lf 15906726061) (lf 15906726061))) (node (node (lf 9887797105876965343236) (lf 100064887291958) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1053937981860438154) (lf 8486367065097252634678) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16040730831) (lf 8855464095949909688410) (lf 16040730831) (lf 16040730831)) (node (lf 1859763) (lf 855780695350837256) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 774702702684110872) (lf 12013756563) (lf 12013756563)) (node (lf 8855301943827497320592) (lf 16107044922) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526963769369) (lf 1130534357481406472) (lf 66526963769369) (lf 66526963769369)) (node (lf 3449251) (lf 1071961174986047510) (lf 3449251) (lf 3449251))) (node (node (lf 1269787) (lf 810742499382820908) (lf 1269787) (lf 1269787)) (node (lf 172627285393434) (lf 1035933475868033088) (lf 172627285393434) (lf 172627285393434)) (node (lf 7181492323) (lf 138001461231642) (lf 7181492323) (lf 7181492323)) (node (lf 3309873) (lf 1071978764487606360) (lf 3309873) (lf 3309873)))) (node (node (node (lf 872488965) (lf 3187075) (lf 872488965) (lf 872488965)) (node (lf 125906229436549) (lf 864790089602433076) (lf 125906229436549) (lf 125906229436549)) (node (lf 5973286981) (lf 125359358771296) (lf 5973286981) (lf 5973286981)) (node (lf 110621361578709332299202606) (lf 16443179096) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 385055) (lf 105562445430848) (lf 385055) (lf 385055)) (node (lf 103915460010125) (lf 126456051843126) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553901350691461164236816) (lf 1035951068054077536) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7986667575) (lf 6272559594774731063308) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 981868287690752024) (lf 1237015) (lf 1237015)) (node (lf 101716973740197) (lf 1080990361923141690) (lf 101716973740197) (lf 101716973740197)) (node (lf 1126021967331868874) (lf 1130534357749841932) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3162383) (lf 1071957877390688292) (lf 3162383) (lf 3162383))) (node (node (lf 103364831641740) (lf 900814488574951468) (lf 103364831641740) (lf 103364831641740)) (node (lf 1581121) (lf 126457259802696) (lf 1581121) (lf 1581121)) (node (lf 125909316706469) (lf 134700912541728) (lf 125909316706469) (lf 125909316706469)) (lf 3350935))) (node (node (node (lf 13221601413) (lf 1116976278524854283) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981531652258) (lf 125356405981236) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99739700883462732043010058) (lf 136355146301546) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584210993) (lf 1130514570298343492) (lf 7584210993) (lf 7584210993))) (node (node (lf 2214731785) (lf 15301640203) (lf 2214731785) (lf 2214731785)) (node (lf 11879702695) (lf 8855464076158700388406) (lf 11879702695) (lf 11879702695)) (node (lf 5839151171) (lf 9150666050922397696102) (lf 5839151171) (lf 5839151171)) (node (lf 2056427) (lf 765688908372852748) (lf 2056427) (lf 2056427))) (node (node (lf 963870386017198226) (lf 119856968712216) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 105015777091763) (lf 12885524544) (lf 105015777091763) (lf 105015777091763)) (node (lf 69825364418639) (lf 1103496267847827476) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326231) (lf 104465954062378) (lf 3326231) (lf 3326231))) (node (node (lf 12953329817) (lf 131952938975276) (lf 12953329817) (lf 12953329817)) (node (lf 9445602264933595545776) (lf 8634103157169387765832) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1108016365720846502) (lf 1103512761596231716) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3342667))) (node (node (node (lf 13490004101) (lf 819754091852234763) (lf 13490004101) (lf 13490004101)) (node (lf 101166882259080) (lf 8855473082258443518004) (lf 101166882259080) (lf 101166882259080)) (node (lf 42336231399437) (lf 1026938371241181270) (lf 42336231399437) (lf 42336231399437)) (node (lf 974899) (lf 1130534363252768862) (lf 974899) (lf 974899))) (node (node (lf 14027202705) (lf 1053962168901124186) (lf 14027202705) (lf 14027202705)) (node (lf 11216124826914795126800) (lf 1026926274868150330) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12618104419557713788950) (lf 1130496974085505032) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17249018081) (lf 720657310145576980) (lf 17249018081) (lf 17249018081))) (node (node (lf 88520954929301) (lf 9150611964845915668504) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416639157) (lf 963875881829974080) (lf 12416639157) (lf 12416639157)) (node (lf 53332690018337) (lf 134702926315542) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227943) (lf 12752191576) (lf 3227943) (lf 3227943))) (node (node (lf 11476967587) (lf 8634103141776224976940) (lf 11476967587) (lf 11476967587)) (node (lf 15235375299) (lf 15435874380) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545429098570) (lf 1103478677137915946) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3244383)))) (node (node (node (node (lf 1138821) (lf 3359091) (lf 1138821) (lf 1138821)) (node (lf 12148056227) (lf 8486322028001467220020) (lf 12148056227) (lf 12148056227)) (node (lf 15503843523) (lf 125358687682646) (lf 15503843523) (lf 15503843523)) (node (lf 1080994218402152620) (lf 134701986283568) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11611021453) (lf 123151745237003) (lf 11611021453) (lf 11611021453)) (node (lf 26941055131685) (lf 900819986133090358) (lf 26941055131685) (lf 26941055131685)) (node (lf 1827023) (lf 8855473103149164445786) (lf 1827023) (lf 1827023)) (node (lf 2007269) (lf 101164197281800) (lf 2007269) (lf 2007269))) (node (node (lf 29138736029715) (lf 8855211858086892765208) (lf 29138736029715) (lf 29138736029715)) (node (lf 3959873587) (lf 1026938369496236090) (lf 3959873587) (lf 3959873587)) (node (lf 12691900407449987383320) (lf 1103472078054785036) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3383707) (lf 999881586957287446) (lf 3383707) (lf 3383707))) (node (node (lf 119857170497674) (lf 8633895976193365557292) (lf 119857170497674) (lf 119857170497674)) (node (lf 12953559221) (lf 1080969472141819968) (lf 12953559221) (lf 12953559221)) (node (lf 15369789635) (lf 1130534358689366042) (lf 15369789635) (lf 15369789635)) (lf 3424565))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (node (lf 56628540203047) (lf 8486367063997741006900) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933703852041) (lf 136354475212896) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507192058063) (lf 134706147819630) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1187979) (lf 13422362635) (lf 1187979) (lf 1187979)) (node (lf 8707655931444491223180) (lf 12214845494) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132506252353737) (lf 8855473108646722584676) (lf 132506252353737) (lf 132506252353737)) (node (lf 16577781975) (lf 7231790286609372577804) (lf 16577781975) (lf 16577781975))) (node (node (lf 47832447049751) (lf 1116976278525132824) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424759972) (lf 128651317035066) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 794715) (lf 1130491477332590612) (lf 794715) (lf 794715)) (node (lf 3293455) (lf 8781415882289246978086) (lf 3293455) (lf 3293455))) (node (node (lf 2080595991) (lf 8486403088396713525292) (lf 2080595991) (lf 2080595991)) (node (lf 175926222913568) (lf 13422805064) (lf 175926222913568) (lf 175926222913568)) (node (lf 1099004218327990436) (lf 1103473179177041956) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3473729))) (node (node (node (lf 7231862348606289805445) (lf 94567328596012) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416589991) (lf 136351522422836) (lf 12416589991) (lf 12416589991)) (node (lf 129206509461699) (lf 16644030584) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507192107217) (lf 1130534361507938372) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5436088337) (lf 16107044871) (lf 5436088337) (lf 5436088337)) (node (lf 12819226795) (lf 9150620988537844842550) (lf 12819226795) (lf 12819226795)) (node (lf 14698602707) (lf 1117021358905032810) (lf 14698602707) (lf 14698602707)) (node (lf 2056381) (lf 936849886958714892) (lf 2056381) (lf 2056381))) (node (node (lf 18143619768341) (lf 128653061865496) (lf 18143619768341) (lf 18143619768341)) (node (lf 101717107859607) (lf 105561572606016) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025195727) (lf 1130534358286712852) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244315) (lf 1071961176328224810) (lf 3244315) (lf 3244315))) (node (node (lf 15101075617) (lf 8412679162496524402732) (lf 15101075617) (lf 15101075617)) (node (lf 9445602263833815416992) (lf 8634112164368642523208) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8121098343) (lf 1130500274633703462) (lf 8121098343) (lf 8121098343)) (lf 3244369))) (node (node (node (lf 13490135177) (lf 1026919677798285319) (lf 13490135177) (lf 13490135177)) (node (lf 58827831877675) (lf 1080962875072053300) (lf 58827831877675) (lf 58827831877675)) (node (lf 5167947789) (lf 8855491115348650704982) (lf 5167947789) (lf 5167947789)) (node (lf 2056437) (lf 6493920521460625080328) (lf 2056437) (lf 2056437))) (node (node (lf 1812111379) (lf 1026943867054456843) (lf 1812111379) (lf 1812111379)) (node (lf 16174686383) (lf 105561572507706) (lf 16174686383) (lf 16174686383)) (node (lf 16577716439) (lf 138001058430984) (lf 16577716439) (lf 16577716439)) (node (lf 17248821441) (lf 101165002588180) (lf 17248821441) (lf 17248821441))) (node (node (lf 101715631349911) (lf 8855491081263790243864) (lf 101715631349911) (lf 101715631349911)) (node (lf 12416639129) (lf 8412724209487914467392) (lf 12416639129) (lf 12416639129)) (node (lf 53332287299617) (lf 1130517865746268182) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162411) (lf 107764488273988) (lf 3162411) (lf 3162411))) (node (node (lf 12013854883) (lf 8634112148975479734316) (lf 12013854883) (lf 12013854883)) (node (lf 11953940559313576148996) (lf 1032268) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407546245323) (lf 134702926479402) (lf 131407546245323) (lf 131407546245323)) (lf 3514795))))) (node (node (node (node (node (lf 155653) (lf 3309929) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 9150638997438796218412) (lf 1351717) (lf 1351717)) (node (lf 109964384813188) (lf 1035953265466703948) (lf 109964384813188) (lf 109964384813188)) (node (lf 9224444023324234498250) (lf 1103503965905731626) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 614411) (lf 12214255627) (lf 614411) (lf 614411)) (node (lf 90068884532267569981440010) (lf 1026920777309962294) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449747535) (lf 8486511200076538052698) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 6493929528659879837704) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 1080989262411497483) (lf 10134659219) (lf 10134659219)) (node (lf 106114751766673) (lf 1117002666804314170) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769431) (lf 1130514566271811592) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227907) (lf 828750302432985110) (lf 3227907) (lf 3227907))) (node (node (lf 101715631349897) (lf 6715425585324827770924) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416622745) (lf 8634103152771341254720) (lf 12416622745) (lf 12416622745)) (node (lf 123709957996704) (lf 1130534358420930582) (lf 123709957996704) (lf 123709957996704)) (node (lf 3391789) (lf 107764890927172) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335435) (lf 3375481) (lf 1335435) (lf 1335435)) (node (lf 11611185285) (lf 12080070708) (lf 11611185285) (lf 11611185285)) (node (lf 126458200129730) (lf 14362329174) (lf 126458200129730) (lf 126458200129730)) (node (lf 69826438324327) (lf 1130534360165761072) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 253969) (lf 136348770959418) (lf 253969) (lf 253969)) (node (lf 1351104630041640972) (lf 12214435894) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 53331750395977) (lf 1080983765792981082) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147479) (lf 882780299661443080) (lf 8121147479) (lf 8121147479))) (node (node (lf 99516071190675) (lf 810731504266543128) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282388643) (lf 123153758814266) (lf 12282388643) (lf 12282388643)) (node (lf 6107586587) (lf 1130500272888872972) (lf 6107586587) (lf 6107586587)) (node (lf 3293449) (lf 101165807894560) (lf 3293449) (lf 3293449))) (node (node (lf 12684845205) (lf 1080958476085575724) (lf 12684845205) (lf 12684845205)) (node (lf 1548461) (lf 1080973869248512072) (lf 1548461) (lf 1548461)) (node (lf 15772442819) (lf 1103478676466827296) (lf 15772442819) (lf 15772442819)) (lf 3424567))) (node (node (node (lf 4630814725) (lf 3539327) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 8265042163909842763828) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027399305) (lf 136354743648356) (lf 14027399305) (lf 14027399305)) (node (lf 1080995317913796782) (lf 138002669486160) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1695919) (lf 14362001415) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 8855419040162426601526) (lf 3288719403) (lf 3288719403)) (node (lf 1008921229322158224) (lf 1053967665586847844) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121147481) (lf 8781316788803793485836) (lf 8121147481) (lf 8121147481))) (node (node (lf 84023517546408279781031942) (lf 864774699795087384) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1499191) (lf 109964048269376) (lf 1499191) (lf 1499191)) (node (lf 53332690034775) (lf 1130500273425743892) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227925) (lf 936849888703545382) (lf 3227925) (lf 3227925))) (node (node (lf 35736342700049) (lf 1080958476085723180) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115691389089) (lf 8265123239698251857992) (lf 106115691389089) (lf 106115691389089)) (node (lf 7449927719) (lf 1130500274499485732) (lf 7449927719) (lf 7449927719)) (lf 3195205))) (node (node (node (lf 9739988966106397196292) (lf 1035922481624170540) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416491657) (lf 8412697181293080428596) (lf 12416491657) (lf 12416491657)) (node (lf 1053962173398212746) (lf 8412724221582542372950) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1153054011731837136) (lf 134704133767248) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 11879456909) (lf 1138814) (lf 11879456909) (lf 11879456909)) (node (lf 8781505959783715651750) (lf 9150666024534118629430) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 981902380672499858) (lf 1130485978969063432) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007229) (lf 1071933684510818316) (lf 2007229) (lf 2007229))) (node (node (lf 48929945346057) (lf 8412679151501408124952) (lf 48929945346057) (lf 48929945346057)) (node (lf 7010591510958326464662) (lf 126456722931776) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123160269373646) (lf 1130494776001740822) (lf 123160269373646) (lf 123160269373646)) (node (lf 3277089) (lf 101166881636400) (lf 3277089) (lf 3277089))) (node (node (lf 1335331) (lf 8486484153190006341676) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 9150639012831959007304) (lf 13624713411) (lf 13624713411)) (node (lf 8121000009) (lf 1130514568285077542) (lf 8121000009) (lf 8121000009)) (lf 3359063)))) (node (node (node (node (lf 548871) (lf 3162479) (lf 548871) (lf 548871)) (node (lf 55528894275589) (lf 1116987274044571692) (lf 55528894275589) (lf 55528894275589)) (node (lf 125357748953220) (lf 1117019159478976588) (lf 125357748953220) (lf 125357748953220)) (node (lf 9224444022773874507946) (lf 138001058758704) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1663115) (lf 1026920777309929483) (lf 1663115) (lf 1663115)) (node (lf 129204361715875) (lf 105565330604086) (lf 129204361715875) (lf 129204361715875)) (node (lf 14027448523) (lf 1008926171754922074) (lf 14027448523) (lf 14027448523)) (node (lf 2056403) (lf 828750301493461000) (lf 2056403) (lf 2056403))) (node (node (lf 10403111059) (lf 1117024658312331376) (lf 10403111059) (lf 10403111059)) (node (lf 16174817457) (lf 15033172026) (lf 16174817457) (lf 16174817457)) (node (lf 66526426882073) (lf 137997836812296) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293443) (lf 104465953898518) (lf 3293443) (lf 3293443))) (node (node (lf 828746454143238280) (lf 7896017206044386557996) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711622809) (lf 8634112159970596012096) (lf 16711622809) (lf 16711622809)) (node (lf 1859683) (lf 1130496975293464602) (lf 1859683) (lf 1859683)) (node (lf 3211569) (lf 130854635290712) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597603) (lf 3473785) (lf 1597603) (lf 1597603)) (node (lf 15369281669) (lf 1080962874132086836) (lf 15369281669) (lf 15369281669)) (node (lf 48933703852101) (lf 131956025983066) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826438291503) (lf 138002266783818) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 385035) (lf 12885426187) (lf 385035) (lf 385035)) (node (lf 95119232770189) (lf 119858981978166) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553310987325458780586000) (lf 1026943868799320160) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800631) (lf 5903624713299868942348) (lf 8523800631) (lf 8523800631))) (node (node (lf 99516071190661) (lf 9150404799263056248856) (lf 99516071190661) (lf 99516071190661)) (node (lf 169328347856932) (lf 1117018059967332410) (lf 169328347856932) (lf 169328347856932)) (node (lf 122610245066955) (lf 1130514566540247052) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244301) (lf 765702102512386084) (lf 3244301) (lf 3244301))) (node (node (lf 103364831690900) (lf 8633941012189639344172) (lf 103364831690900) (lf 103364831690900)) (node (lf 12886466734) (lf 119860189937736) (lf 12886466734) (lf 12886466734)) (node (lf 6778806309) (lf 138001461280800) (lf 6778806309) (lf 6778806309)) (lf 3440955))) (node (node (node (lf 13221568645) (lf 981868290979348504) (lf 13221568645) (lf 13221568645)) (node (lf 15503581351) (lf 117659824472116) (lf 15503581351) (lf 15503581351)) (node (lf 58829040083011) (lf 136354877866086) (lf 58829040083011) (lf 58829040083011)) (node (lf 1076488969238724782) (lf 138003609010270) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 2214731789) (lf 15033171975) (lf 2214731789) (lf 2214731789)) (node (lf 7449468971) (lf 1008906380545622070) (lf 7449468971) (lf 7449468971)) (node (lf 1080987069898621072) (lf 8855491124144743727206) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1153058410315284664) (lf 738667310608580620) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 118209782145171) (lf 10201169944) (lf 118209782145171) (lf 118209782145171)) (node (lf 1396180759362289686) (lf 8486403099391829803072) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 69825498701855) (lf 1103489670777962516) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227927) (lf 104464745431078) (lf 3227927) (lf 3227927))) (node (node (lf 10625756967207516225552) (lf 123156845821996) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 141300197744801) (lf 9150593976835685220424) (lf 141300197744801) (lf 141300197744801)) (node (lf 16577847527) (lf 1103489671851704356) (lf 16577847527) (lf 16577847527)) (lf 3162443))) (node (node (node (lf 9740205143287027277830) (lf 1116987274916986924) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 96768164659336) (lf 8855464075059188760628) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436448843) (lf 8486529212276024311894) (lf 5436448843) (lf 5436448843)) (node (lf 1153054011731607728) (lf 134705073340504) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 14026940553) (lf 1008926172627337306) (lf 14026940553) (lf 14026940553)) (node (lf 62126769446957) (lf 12885426234) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232775720983) (lf 1103472077786349576) (lf 52232775720983) (lf 52232775720983)) (node (lf 210015244697710) (lf 855766402504769556) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 48930482233353) (lf 1008889887871205400) (lf 48930482233353) (lf 48930482233353)) (node (lf 9076653869361651826838) (lf 12885934144) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510338137) (lf 1130500273559961622) (lf 6510338137) (lf 6510338137)) (node (lf 3227941) (lf 999895880608448560) (lf 3227941) (lf 3227941))) (node (node (lf 3422871587) (lf 981879285223211052) (lf 3422871587) (lf 3422871587)) (node (lf 1728707) (lf 14630469708) (lf 1728707) (lf 1728707)) (node (lf 1621361844068073544) (lf 1130525563401519142) (lf 1621361844068073544) (lf 1621361844068073544)) (lf 3178845)))) (node (node (node (node (lf 548883) (lf 3342703) (lf 548883) (lf 548883)) (node (lf 10773348927598900822020) (lf 7896026217641687826484) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14430101705) (lf 136347898544204) (lf 14430101705) (lf 14430101705)) (node (lf 16175177957) (lf 1130514568956166192) (lf 16175177957) (lf 16175177957))) (node (node (lf 81000834017446539126980612) (lf 475147) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1053936882281627786) (lf 8633941017687197483062) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1695947) (lf 9150612001129799385178) (lf 1695947) (lf 1695947)) (node (lf 1728691) (lf 104465953783816) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 94568200896536) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 16643981370) (lf 1466419) (lf 1466419)) (node (lf 66526426767385) (lf 1103463281961631756) (lf 66526426767385) (lf 66526426767385)) (node (lf 3482023) (lf 7674728322658879438870) (lf 3482023) (lf 3482023))) (node (node (lf 10404224882845061103626) (lf 100067101294636) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 172627285327898) (lf 8855491103254022799424) (lf 172627285327898) (lf 172627285327898)) (node (lf 106993846205060452603936802) (lf 1130514567479771162) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3326257))) (node (node (node (lf 1409359877) (lf 3219847) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 105565196386356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166948361) (lf 126458870415456) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507192090855) (lf 16845832280) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 647199) (lf 109956263641095) (lf 647199) (lf 647199)) (node (lf 130303739076749) (lf 128655075131446) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573321) (lf 1080987064327864416) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712130791) (lf 6493920523659648335884) (lf 16712130791) (lf 16712130791))) (node (node (lf 30238247673875) (lf 1008889885857628184) (lf 30238247673875) (lf 30238247673875)) (node (lf 101716973740181) (lf 1117019159478976570) (lf 101716973740181) (lf 101716973740181)) (node (lf 1126021967331868826) (lf 1103464382010146836) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3211535) (lf 104464611213348) (lf 3211535) (lf 3211535))) (node (node (lf 2214846491) (lf 109962706092076) (lf 2214846491) (lf 2214846491)) (node (lf 21475369008) (lf 128656283091016) (lf 21475369008) (lf 21475369008)) (node (lf 130307497435301) (lf 137999447425056) (lf 130307497435301) (lf 130307497435301)) (lf 3375425))) (node (node (node (lf 11074183301) (lf 83572212875288) (lf 11074183301) (lf 11074183301)) (node (lf 11879637157) (lf 126455917625396) (lf 11879637157) (lf 11879637157)) (node (lf 99740291179273090748661770) (lf 15704506474) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856716849) (lf 1103496271069052996) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3288473609) (lf 15435874315) (lf 3288473609) (lf 3288473609)) (node (lf 12819243183) (lf 9150611981338590085174) (lf 12819243183) (lf 12819243183)) (node (lf 5839151123) (lf 1080990362862747750) (lf 5839151123) (lf 5839151123)) (node (lf 2056411) (lf 855780695619272716) (lf 2056411) (lf 2056411))) (node (node (lf 117659959230615) (lf 123155503644696) (lf 117659959230615) (lf 117659959230615)) (node (lf 105015777091751) (lf 963875879145537600) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825364418591) (lf 134700107235348) (lf 69825364418591) (lf 69825364418591)) (node (lf 3490073) (lf 101166478983210) (lf 3490073) (lf 3490073))) (node (node (lf 15100813465) (lf 136350985551916) (lf 15100813465) (lf 15100813465)) (node (lf 9445602264933595545760) (lf 8855464086054305038408) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7584145509) (lf 1130534359360454692) (lf 7584145509) (lf 7584145509)) (lf 3391821))) (node (node (node (lf 10268844169) (lf 98959939239947) (lf 10268844169) (lf 10268844169)) (node (lf 1400875) (lf 1035926878798266420) (lf 1400875) (lf 1400875)) (node (lf 5167996941) (lf 8855473100950141190230) (lf 5167996941) (lf 5167996941)) (node (lf 679987) (lf 5460866824533992112136) (lf 679987) (lf 679987))) (node (node (lf 7674638256168252833928) (lf 1080983764853276679) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11216124835161333678096) (lf 1053947873035026490) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12618104422856315822102) (lf 1103478674856214536) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 17249018049) (lf 828753600833699860) (lf 17249018049) (lf 17249018049))) (node (node (lf 84122774184073) (lf 1026904286380720152) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107974297) (lf 8265123235300205346880) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332689952801) (lf 138001461198870) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260711) (lf 122058542874718) (lf 3260711) (lf 3260711))) (node (node (lf 12013838499) (lf 8855464070661142249516) (lf 12013838499) (lf 12013838499)) (node (lf 55530505183301) (lf 15704342604) (lf 55530505183301) (lf 55530505183301)) (node (lf 1630363545429098538) (lf 1130500274902138922) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3277151)))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 1204357) (lf 1204357)) (node (lf 15369281699) (lf 8633895980591412068404) (lf 15369281699) (lf 15369281699)) (node (lf 15503909059) (lf 126458199326806) (lf 15503909059) (lf 15503909059)) (node (lf 1957999) (lf 138000521166896) (lf 1957999) (lf 1957999))) (node (node (lf 11610988677) (lf 125351036928011) (lf 11610988677) (lf 11610988677)) (node (lf 26941055131661) (lf 109963377180726) (lf 26941055131661) (lf 26941055131661)) (node (lf 1958095) (lf 1035947769519194202) (lf 1958095) (lf 1958095)) (node (lf 2007221) (lf 1071957875511640072) (lf 2007221) (lf 2007221))) (node (node (lf 29138736029701) (lf 9150359763266782461976) (lf 29138736029701) (lf 29138736029701)) (node (lf 3959840787) (lf 1026940568519524410) (lf 3959840787) (lf 3959840787)) (node (lf 1794139) (lf 1130493675819008012) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 1071939182068957206) (lf 3178761) (lf 3178761))) (node (node (lf 10805797013) (lf 8855256905078282829868) (lf 10805797013) (lf 10805797013)) (node (lf 12953559213) (lf 1116998269160849472) (lf 12953559213) (lf 12953559213)) (node (lf 15369789603) (lf 1103473178908606496) (lf 15369789603) (lf 15369789603)) (lf 3473717))) (node (node (node (lf 2483134469) (lf 3408255) (lf 2483134469) (lf 2483134469)) (node (lf 10846928735012479320070) (lf 8633941016587685855284) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5436416009) (lf 15033417824) (lf 5436416009) (lf 5436416009)) (node (lf 132507192058031) (lf 138004682702958) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1433745) (lf 13422911560) (lf 1433745) (lf 1433745)) (node (lf 8707709976289488486540) (lf 9150548930943806783542) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085524113) (lf 9150621013826612281444) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577781943) (lf 7453151215494289850380) (lf 16577781943) (lf 16577781943))) (node (node (lf 84022336846697872777953286) (lf 83571339903000) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002857885867424759956) (lf 1117024657037197370) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 745549) (lf 1103472078591655956) (lf 745549) (lf 745549)) (node (lf 3326223) (lf 828759099599880230) (lf 3326223) (lf 3326223))) (node (node (lf 6375596059) (lf 9150485875051465343020) (lf 6375596059) (lf 6375596059)) (node (lf 106115691421881) (lf 8043744296414825070664) (lf 106115691421881) (lf 106115691421881)) (node (lf 9003074083391570215076) (lf 1130494776941264932) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506497))) (node (node (node (lf 73735) (lf 900814488306286603) (lf 73735) (lf 73735)) (node (lf 11879637129) (lf 12080627764) (lf 11879637129) (lf 11879637129)) (node (lf 129207314800843) (lf 8412697199984778100822) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192107185) (lf 1130517869235929162) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5436219409) (lf 16107044875) (lf 5436219409) (lf 5436219409)) (node (lf 16040452267) (lf 1035927978309894198) (lf 16040452267) (lf 16040452267)) (node (lf 14430134467) (lf 1117024657439916144) (lf 14430134467) (lf 14430134467)) (node (lf 2105589) (lf 101164465717260) (lf 2105589) (lf 2105589))) (node (node (lf 13745439023113) (lf 131951596797976) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642841255) (lf 117660629778496) (lf 105015642841255) (lf 105015642841255)) (node (lf 123710025162959) (lf 1130488178931875862) (lf 123710025162959) (lf 123710025162959)) (node (lf 3277083) (lf 882798991359115306) (lf 3277083) (lf 3277083))) (node (node (lf 123705863905425) (lf 8486466138791496826924) (lf 123705863905425) (lf 123705863905425)) (node (lf 1597507) (lf 8855473093253559795784) (lf 1597507) (lf 1597507)) (node (lf 7584145481) (lf 134702523793446) (lf 7584145481) (lf 7584145481)) (lf 3260753))) (node (node (node (lf 900803498022609028) (lf 1026919677798285323) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 58827831894059) (lf 1116991672091082804) (lf 58827831894059) (lf 58827831894059)) (node (lf 12248998395249496195084) (lf 9150666042126304673878) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2007267) (lf 828743704423596040) (lf 2007267) (lf 2007267))) (node (node (lf 5570207763) (lf 1117015860944044039) (lf 5570207763) (lf 5570207763)) (node (lf 132504104607919) (lf 109956263641146) (lf 132504104607919) (lf 132504104607919)) (node (lf 14967038103) (lf 134702926200840) (lf 14967038103) (lf 14967038103)) (node (lf 1157561459784024256) (lf 882809990501924884) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 101715094462601) (lf 9150638986443679940632) (lf 101715094462601) (lf 101715094462601)) (node (lf 16711622839) (lf 8486511185782886891584) (lf 16711622839) (lf 16711622839)) (node (lf 123710025113761) (lf 134700241453078) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195179) (lf 1071964475802632260) (lf 3195179) (lf 3195179))) (node (node (lf 15235080355) (lf 8855473077860397006892) (lf 15235080355) (lf 15235080355)) (node (lf 11953940561512800755716) (lf 1026938369496236108) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 131407411962059) (lf 138001461362730) (lf 131407411962059) (lf 131407411962059)) (lf 3342691))))) (node (node (node (node (node (lf 286725) (lf 3342697) (lf 286725) (lf 286725)) (node (lf 55528894275619) (lf 1053936879261270060) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026930679425286276) (lf 1080989262411497548) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9224444023324234498218) (lf 1130525563669954602) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1155211) (lf 12214951990) (lf 1155211) (lf 1155211)) (node (lf 96218878664867) (lf 1053942375476838454) (lf 96218878664867) (lf 96218878664867)) (node (lf 6375989323) (lf 8634085152666482901082) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 828744803935240200) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 125352782102539) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607917) (lf 622650) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287348761) (lf 1103496267042521096) (lf 53332287348761) (lf 53332287348761)) (node (lf 3252619) (lf 720658409657204758) (lf 3252619) (lf 3252619))) (node (node (lf 6789122479188201341064) (lf 810742494819418156) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622837) (lf 8855464081656258527296) (lf 16711622837) (lf 16711622837)) (node (lf 140752589668512) (lf 1130491477735243802) (lf 140752589668512) (lf 140752589668512)) (node (lf 3440941) (lf 111063425810506) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597579) (lf 3408249) (lf 1597579) (lf 1597579)) (node (lf 15369347237) (lf 981883680853540916) (lf 15369347237) (lf 15369347237)) (node (lf 126458200178888) (lf 123159932829786) (lf 126458200178888) (lf 126458200178888)) (node (lf 69826438324303) (lf 16443228344) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 385041) (lf 8456192011) (lf 385041) (lf 385041)) (node (lf 1351106279510409228) (lf 1116992771199696950) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 62127843418185) (lf 1117012562812010586) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147447) (lf 936823495189987336) (lf 8121147447) (lf 8121147447))) (node (node (lf 12147925139) (lf 100065759117336) (lf 12147925139) (lf 12147925139)) (node (lf 12282388627) (lf 1035953265466703930) (lf 12282388627) (lf 12282388627)) (node (lf 6107521051) (lf 134702523580428) (lf 6107521051) (lf 6107521051)) (node (lf 3326217) (lf 882809991307231264) (lf 3326217) (lf 3326217))) (node (node (lf 10805747853) (lf 94566456180780) (lf 10805747853) (lf 10805747853)) (node (lf 106115691372719) (lf 1117002666804346952) (lf 106115691372719) (lf 106115691372719)) (node (lf 15772442787) (lf 1130500274231050272) (lf 15772442787) (lf 15772442787)) (lf 3522871))) (node (node (node (lf 9463472261) (lf 864774700667502616) (lf 9463472261) (lf 9463472261)) (node (lf 12282290339) (lf 8486403092794760036404) (lf 12282290339) (lf 12282290339)) (node (lf 114912455598217) (lf 15301853284) (lf 114912455598217) (lf 114912455598217)) (node (lf 8855513644349823500462) (lf 16443228248) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 113261375783050) (lf 14362001419) (lf 113261375783050) (lf 113261375783050)) (node (lf 3288719399) (lf 8412724203990356328502) (lf 3288719399) (lf 3288719399)) (node (lf 1080978823360086160) (lf 9150666049822886068324) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 206716307161176) (lf 675616915825278988) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 100615582834835) (lf 109961363914776) (lf 100615582834835) (lf 100615582834835)) (node (lf 30239992635415) (lf 7896107289032050409536) (lf 30239992635415) (lf 30239992635415)) (node (lf 69825498701915) (lf 134702523645972) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277077) (lf 101166210547750) (lf 3277077) (lf 3277077))) (node (node (lf 53330676293657) (lf 1116987273641558060) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197744825) (lf 981894678385999944) (lf 141300197744825) (lf 141300197744825)) (node (lf 61029808365607) (lf 134702523777060) (lf 61029808365607) (lf 61029808365607)) (lf 3227973))) (node (node (node (lf 79791760533807327459983364) (lf 1053936880133685292) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12416589961) (lf 8486484157588052852788) (lf 12416589961) (lf 12416589961)) (node (lf 1053962173196812426) (lf 8486511197877514797142) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1153054011731837104) (lf 1130525566220091472) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14026940557) (lf 981902372551442443) (lf 14026940557) (lf 14026940557)) (node (lf 1450033) (lf 1080963974583681078) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 1130488177992351752) (lf 1761367) (lf 1761367)) (node (lf 1941693) (lf 5903633724897170210836) (lf 1941693) (lf 1941693))) (node (node (lf 18143619751945) (lf 8412724187497681911832) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361651925158) (lf 128655746220096) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123160269340878) (lf 1103475377260806166) (lf 123160269340878) (lf 123160269340878)) (node (lf 3326241) (lf 1071957878195994672) (lf 3326241) (lf 3326241))) (node (node (lf 2617548835) (lf 8634058105779951190060) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 9150666034429723279432) (lf 14161584323) (lf 14161584323)) (node (lf 8121098313) (lf 1103496269055787046) (lf 8121098313) (lf 8121098313)) (lf 3424599)))) (node (node (node (node (lf 155659) (lf 3244399) (lf 155659) (lf 155659)) (node (lf 10773132750418740527108) (lf 7084369478396991160372) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13893181635) (lf 1117021358502264908) (lf 13893181635) (lf 13893181635)) (node (lf 16175177963) (lf 134702926528560) (lf 16175177963) (lf 16175177963))) (node (node (lf 1155085) (lf 1080963973643681803) (lf 1155085) (lf 1155085)) (node (lf 783720904639398026) (lf 8265006136212335362102) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1712335) (lf 8486529214475047567450) (lf 1712335) (lf 1712335)) (node (lf 2056371) (lf 720650713075810312) (lf 2056371) (lf 2056371))) (node (node (lf 12013723795) (lf 136348771008632) (lf 12013723795) (lf 12013723795)) (node (lf 16174686353) (lf 15301640250) (lf 16174686353) (lf 16174686353)) (node (lf 66526963769417) (lf 1103503963624030216) (lf 66526963769417) (lf 66526963769417)) (node (lf 3318163) (lf 101165136805910) (lf 3318163) (lf 3318163))) (node (node (lf 828750302635278472) (lf 8043591158634331406380) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9150449853405433594008) (lf 8855473088855513284672) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 6913040483) (lf 1130500273828397082) (lf 6913040483) (lf 6913040483)) (node (lf 3244337) (lf 936856480538820676) (lf 3244337) (lf 3244337)))) (node (node (node (lf 873787397950750852) (lf 3506553) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 125906229502117) (lf 1116991671687921716) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436416069) (lf 136354072559706) (lf 5436416069) (lf 5436416069)) (node (lf 110621361578709332567834670) (lf 134704134553680) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 647179) (lf 963875882702389312) (lf 647179) (lf 647179)) (node (lf 97318390243469) (lf 123157516910646) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901283135817486237712) (lf 8855473106447699329120) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7986798679) (lf 6051198665889813790732) (lf 7986798679) (lf 7986798679))) (node (node (lf 12147925125) (lf 83567984459800) (lf 12147925125) (lf 12147925125)) (node (lf 169328347856916) (lf 125352782102586) (lf 169328347856916) (lf 169328347856916)) (node (lf 122610245066907) (lf 1130517865075179532) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260685) (lf 855780697229885476) (lf 3260685) (lf 3260685))) (node (node (lf 103364831690892) (lf 8855301941074556616748) (lf 103364831690892) (lf 103364831690892)) (node (lf 105565935550638) (lf 123158724870216) (lf 105565935550638) (lf 105565935550638)) (node (lf 6778560549) (lf 1130514567882424352) (lf 6778560549) (lf 6778560549)) (lf 3473723))) (node (node (node (lf 10000375941) (lf 1026904284635267083) (lf 10000375941) (lf 10000375941)) (node (lf 15503646887) (lf 119858847760436) (lf 15503646887) (lf 15503646887)) (node (lf 58829979623499) (lf 15436071014) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974385) (lf 134706147868782) (lf 1974385) (lf 1974385))) (node (node (lf 3288473613) (lf 15033171979) (lf 3288473613) (lf 3288473613)) (node (lf 7449468967) (lf 8486529194683838267446) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 9150639029324633423974) (lf 1728595) (lf 1728595)) (node (lf 136905708437688) (lf 828753600296828940) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 100065759912082) (lf 83571340050456) (lf 100065759912082) (lf 100065759912082)) (node (lf 11437512780695877238806) (lf 8855337980866691924032) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825364451415) (lf 1103492969312894996) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277079) (lf 855780697632538666) (lf 3277079) (lf 3277079))) (node (node (lf 87046201075363972919787536) (lf 125355869110316) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115288670369) (lf 1008916276150272072) (lf 106115288670369) (lf 106115288670369)) (node (lf 16040911015) (lf 1103496268921569316) (lf 16040911015) (lf 16040911015)) (lf 3195211))) (node (node (node (lf 10268778629) (lf 94566456066055) (lf 10268778629) (lf 10268778629)) (node (lf 101166211170440) (lf 1026919679543509044) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535388921869) (lf 8855464093750886432854) (lf 44535388921869) (lf 44535388921869)) (node (lf 1153054011597390000) (lf 134706147213400) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 11879587985) (lf 1026940568519524359) (lf 11879587985) (lf 11879587985)) (node (lf 62126769446929) (lf 981890277923356730) (lf 62126769446929) (lf 62126769446929)) (node (lf 52232641470487) (lf 1103473177297993736) (lf 52232641470487) (lf 52232641470487)) (node (lf 210015244697694) (lf 675621313871790100) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 10330573015638421454868) (lf 8486529178191163850776) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 9076653868811560468630) (lf 8265105220901695832128) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338081) (lf 134702523662358) (lf 6510338081) (lf 6510338081)) (node (lf 3162407) (lf 1071953475720118320) (lf 3162407) (lf 3162407))) (node (node (lf 6644097059) (lf 8412724198492798189612) (lf 6644097059) (lf 6644097059)) (node (lf 1859779) (lf 15033172044) (lf 1859779) (lf 1859779)) (node (lf 1925227) (lf 1103512761730449446) (lf 1925227) (lf 1925227)) (lf 3293533)))) (node (node (node (node (lf 548899) (lf 3457393) (lf 548899) (lf 548899)) (node (lf 10773348927599370608644) (lf 8043600170231632674868) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 15503843529) (lf 119861129461846) (lf 15503843529) (lf 15503843529)) (node (lf 16175177901) (lf 1103496269726875696) (lf 16175177901) (lf 16175177901))) (node (node (lf 9887797121270329483274) (lf 1138746) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1053937981793255562) (lf 9150449851752004452406) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14966972619) (lf 1026940570264436826) (lf 14966972619) (lf 14966972619)) (node (lf 9224480056518695862450) (lf 882806691161735176) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7748434236364146507923) (lf 8043555118842196099096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 1032250) (lf 3691421747) (lf 3691421747)) (node (lf 12691792317210438467608) (lf 1130484879725854732) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3514795) (lf 909809594007109654) (lf 3514795) (lf 3514795))) (node (node (lf 10404368998033136959498) (lf 8043600165833586163756) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1414162721943142426) (lf 9150639008433912496192) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504023779) (lf 1130517866014703642) (lf 15504023779) (lf 15504023779)) (lf 3375413))) (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 8265006135112823734324) (lf 1368103) (lf 1368103)) (node (lf 4899512329) (lf 128657893703776) (lf 4899512329) (lf 4899512329)) (node (lf 132507192090831) (lf 134705074077790) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 647215) (lf 109960491532360) (lf 647215) (lf 647215)) (node (lf 6936768500368374268044) (lf 131953610063926) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 132505178595529) (lf 1117015861346893920) (lf 132505178595529) (lf 132505178595529)) (node (lf 16712130775) (lf 828743704692031500) (lf 16712130775) (lf 16712130775))) (node (node (lf 30238650343447) (lf 1053925882802421784) (lf 30238650343447) (lf 30238650343447)) (node (lf 99517816152213) (lf 1080992560946430010) (lf 99517816152213) (lf 99517816152213)) (node (lf 1126021967331803290) (lf 1130485979774369812) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3244303) (lf 1071961175925571620) (lf 3244303) (lf 3244303))) (node (node (lf 2214846487) (lf 7896107278036934131756) (lf 2214846487) (lf 2214846487)) (node (lf 21475368992) (lf 131954818023496) (lf 21475368992) (lf 21475368992)) (node (lf 1099008066820260036) (lf 1130525562998865952) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3408193))) (node (node (node (lf 13221666949) (lf 810742494416699403) (lf 13221666949) (lf 13221666949)) (node (lf 12416508069) (lf 128654940913716) (lf 12416508069) (lf 12416508069)) (node (lf 99740291233317385855918090) (lf 136355548954736) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7583965233) (lf 134703328460868) (lf 7583965233) (lf 7583965233))) (node (node (lf 5435957257) (lf 15436177510) (lf 5435957257) (lf 5435957257)) (node (lf 16040468655) (lf 1026920779055136822) (lf 16040468655) (lf 16040468655)) (node (lf 6107586627) (lf 1117019159881777254) (lf 6107586627) (lf 6107586627)) (node (lf 2105595) (lf 792710506137124876) (lf 2105595) (lf 2105595))) (node (node (lf 117659959222418) (lf 125354526933016) (lf 117659959222418) (lf 117659959222418)) (node (lf 105015777091735) (lf 981890277923455040) (lf 105015777091735) (lf 105015777091735)) (node (lf 105784551419033653416149022) (lf 1103503964429336596) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162395) (lf 1071957877793341482) (lf 3162395) (lf 3162395))) (node (node (lf 12953329809) (lf 11543756844) (lf 12953329809) (lf 12953329809)) (node (lf 9445602264933595480224) (lf 9150611991234194735176) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8121016421) (lf 1103475378334548006) (lf 8121016421) (lf 8121016421)) (lf 3178833))) (node (node (node (lf 110511187435657) (lf 12080021515) (lf 110511187435657) (lf 110511187435657)) (node (lf 32438747504683) (lf 8855491096656953032756) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535388872717) (lf 9150621006130030886998) (lf 44535388872717) (lf 44535388872717)) (node (lf 1666396739890462770) (lf 5534689829625983565832) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1204243) (lf 119856096591962) (lf 1204243) (lf 1204243)) (node (lf 11879702701) (lf 1080969471201902650) (lf 11879702701) (lf 11879702701)) (node (lf 14967038163) (lf 1130500272620437512) (lf 14967038163) (lf 14967038163)) (node (lf 17248952545) (lf 855780696156143636) (lf 17248952545) (lf 17248952545))) (node (node (lf 101715094462613) (lf 8855473066865280729112) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526455) (lf 8412697187890150195264) (lf 12953526455) (lf 12953526455)) (node (lf 6510288977) (lf 1103489670912180246) (lf 6510288977) (lf 6510288977)) (node (lf 3309863) (lf 130854635896942) (lf 3309863) (lf 3309863))) (node (node (lf 15235063971) (lf 9150611975841031946284) (lf 15235063971) (lf 15235063971)) (node (lf 11953832472922519257092) (lf 16107044940) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1630363545428901930) (lf 134702523826218) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3424627) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 8855256909476329340980) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503909071) (lf 128657222615126) (lf 15503909071) (lf 15503909071)) (node (lf 62129856929895) (lf 1103503966308384816) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 774698310208405636) (lf 128649974464519) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 24741897609229) (lf 8486403093894271664182) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 8855491117547673960538) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 882809989696618504) (lf 2023543) (lf 2023543))) (node (node (lf 10182836929063844724740) (lf 774702707247513624) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12282405043) (lf 1026943867054456890) (lf 12282405043) (lf 12282405043)) (node (lf 6376087635) (lf 1103475376589717516) (lf 6376087635) (lf 6376087635)) (node (lf 3211529) (lf 828753601236353050) (lf 3211529) (lf 3211529))) (node (node (lf 10805797005) (lf 9150404810258172526636) (lf 10805797005) (lf 10805797005)) (node (lf 1581245) (lf 13422395464) (lf 1581245) (lf 1581245)) (node (lf 15772475619) (lf 1130494776672829472) (lf 15772475619) (lf 15772475619)) (lf 3522869))) (node (node (node (lf 4630618117) (lf 3441023) (lf 4630618117) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 8855301945472603127860) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5973286921) (lf 126459138850916) (lf 5973286921) (lf 5973286921)) (node (lf 131407411994831) (lf 134703329296452) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695889) (lf 1008916274136809479) (lf 1695889) (lf 1695889)) (node (lf 8707709974640019669132) (lf 963870384271835190) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132505178546321) (lf 1035953267077333092) (lf 132505178546321) (lf 132505178546321)) (node (lf 16577650871) (lf 7674512144379207122956) (lf 16577650871) (lf 16577650871))) (node (node (lf 84023517438318590189256710) (lf 105563317338136) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002839869819446395028) (lf 131949851967546) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 794701) (lf 1103473178103300116) (lf 794701) (lf 794701)) (node (lf 3490065) (lf 104465954029606) (lf 3490065) (lf 3490065))) (node (node (lf 6375596055) (lf 900814491930394668) (lf 6375596055) (lf 6375596055)) (node (lf 106115691421873) (lf 8265105225299742343240) (lf 106115691421873) (lf 106115691421873)) (node (lf 1099008066820014244) (lf 1103475378200330276) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3522881))) (node (node (node (lf 188423) (lf 981879282806915079) (lf 188423) (lf 188423)) (node (lf 12416508041) (lf 8412679166894570913844) (lf 12416508041) (lf 12416508041)) (node (lf 129207314768067) (lf 8486484176279750525014) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507191877809) (lf 134703731114058) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 82209907429036952849055752) (lf 16107266160) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12819226791) (lf 8855491097756464660534) (lf 12819226791) (lf 12819226791)) (node (lf 14430134419) (lf 1103458883646619656) (lf 14430134419) (lf 14430134419)) (node (lf 2105581) (lf 1071957875780075532) (lf 2105581) (lf 2105581))) (node (node (lf 48929945346069) (lf 136349643374616) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015642841239) (lf 119859653066816) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245099727) (lf 1103469879702585366) (lf 122610245099727) (lf 122610245099727)) (node (lf 3178785) (lf 999892582073565226) (lf 3178785) (lf 3178785))) (node (node (lf 123708011454617) (lf 8855401020266358947884) (lf 123708011454617) (lf 123708011454617)) (node (lf 5033730115) (lf 9150620998433449492552) (lf 5033730115) (lf 5033730115)) (node (lf 8121016393) (lf 138001058676774) (lf 8121016393) (lf 8121016393)) (lf 3293521))) (node (node (node (lf 106507) (lf 1080962874132037643) (lf 106507) (lf 106507)) (node (lf 90067113590792198824411146) (lf 12214288438) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 1080981566769725526) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 855765302187819016) (lf 2007251) (lf 2007251))) (node (node (lf 1812127763) (lf 1117015860944044043) (lf 1812127763) (lf 1812127763)) (node (lf 12953460909) (lf 13422362682) (lf 12953460909) (lf 12953460909)) (node (lf 16577650839) (lf 138001461084168) (lf 16577650839) (lf 16577650839)) (node (lf 3187075) (lf 104463537471508) (lf 3187075) (lf 3187075))) (node (node (lf 88520954912905) (lf 9150666008041444212760) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953526453) (lf 9150593972437638709312) (lf 12953526453) (lf 12953526453)) (node (lf 141302345490593) (lf 137998776336406) (lf 141302345490593) (lf 141302345490593)) (node (lf 3244331) (lf 122058139484248) (lf 3244331) (lf 3244331))) (node (node (lf 12013887651) (lf 9150620983040286703660) (lf 12013887651) (lf 12013887651)) (node (lf 125907571876035) (lf 1026940568519524428) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407411962027) (lf 1130514568553513002) (lf 131407411962027) (lf 131407411962027)) (lf 3539301))))))
set_option maxRecDepth 524288 in
private def p35650 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b4c50389a7016226dc4e1868f0d0636141b5903706fa0dcc1bd84d1141a264c48f86a51f3a0c647d388251076206a831d05d1c12416c8319069878638f2831c3b320ba38244d386d3140e09f44378083016238948238e6b0db61b5c36a83b106ee0f6c7de8e73208241b4827505d8da641660459058a0b741741d9905b01621b5404190631ce641c406282c305be0b546f88e2500c241a2838c08307660ec41a283611be201840f582cb047a1dbc3b986ff0e0e1e2c39b90711c4a41b4178507181620c2c1e48db920e2031c23f84910172036c73550718db641be0438089035d418e041905d20b602c4820906307620d141b08df100c207ac165823d0ee61c1c39b80b9019241b41e48db9019a036c6998e6b010e41440638d9b091a14ac731506d8192389406780d51a66344c0439067808e027a831c6d50da60304062905120c5417682e905b81621b546c2905b1ce641b41d680c505b615a470484e7206f419c07b80ff206d41b682d8e731b0a017c05886d5076641ac06282c305aa0b6c7128e09010641a682290471b723ef4735505b9b0a017c05886d52082153c81f80850a56366c044819b20b603dc7049067076641a4835c3b106ee38f2834c0b1018a0b0c16a8e25208a413c6dc80cf033e34ca833c05f07560eb41a282c305be05146f8875103d608f4832c70f0eed40fe36a86d3207d418e6cd852b08ca398a830c83d101320dc404505f8eee02e4387873aa0bb40bc1d550518daa414282dc6d320b30b6c14940b1a0a636e40588d9b0376361471e905786ae41561e283aa8163414c6dc80ab014a06740cf8d5b1a6600ec048872b0e061e348298db90166029405883ad07660f241788e24a0a71b540da81b71b363614821c08920a139c60f5823c816302cc05886d50182031416f82db20a637c47048e7303d615a42b284e720aa0eac1a2823d0eea1c2c3a790431b36066c07b810d020e36146ad814102be39c2821c1bb206b40bc6c249b78daa26dc1d588172086030406282c305be0b5416d8df11c4a38240308083206a414c739856520ab41546cd81b503b636e282ac6d50336076c0868db9036e3612829c6d5037e06f46c28d9b20a304340cd503587661b548228db9208e39ac7de8e732082413c06780d51a66344c81a809ea09f0bc4826c0b920971e2c824c8330e65411e36a86d301ba0bc43c586ff0e6602e4240903ea08b1b5406c82f10f161e4437f870b0e661d9405c90411ce615942b581cca08726dc1d850418daa1b4c243903f9822398a40bc0bd07611c5638a8816a07b150c2c4503b817a03ac81cc3db075940d636c868b0cf6012c02685bc937b1a2c3419038936f1b6436b868b0d0619ec73889b7206a16dc36489bd087239ac7df9039849e174a81bd0311b3540d636c86d70daa1b4c34586830cf616dc36483ff140a27ac43689c708ce113c73149b7a05e26da819c22b181940c636a89c58112066a4dbd0311ce21b6436b86d50da61a3c346868b0d0619ec6c2836b0b7216dc2e98059136e140424d8c111f7e15947318fc11cd619941e283ad017a030416a809f1c4a34cc32b846f138926de36a89b709da39cc24d8568936f1b6436b89dd0bbe176c4db89df08820984335503186aa38f2817c3571c79270e36a89e30da627cc6088e63089e270a816c2e307591e9e36c86d70da60e9c18686670cde124c32647198e321e9a801d0030f5107f60fd81fd0d2d40ae806871b8e3620e2814c14b06d5409e35086ee9ff73fec3d450258632408e363832f2043209c80fc8370f31406634e9018a03b12fc063501b8f720ed238dc71b104a1b1a80cc31f06790de635c86990dea0de436650178d321bc436550158d321bc436450138d421b1a808c1f7005d403e38d87b4a01b1ab4377500b838e0eda804c71b0f6a0eda803c3b7069a1e863da879b90761e82389c79b076e1c4c3dc50059072400e41d8796a0030c5c1974fff82720d3240fc81f0ced3ff608a875582261a5a38bc7170ea93fee41d88249ff31a643644ff783b6162a7fac7130f4a0d323f2c83b0fc90c46415879a85fb0c4417e80c69fe700a401585a89fe30b6c1474fef85de07141dd44cd85b20a42261c4c3017e13327f6c6ad06953fae00e802b08093fa627e84f7022d3f0e1f58fc29823023424a83eb08d1303634e837f07360cea602cc05182217542f08c0c982330442eb8c0a980b302460385db18091b4637986d09fcf0bcc7f2c76f10661e2a7f1c39d0dd13f8621186bb084105fe074817f00f93f7e408874e9fbb030c01741f783ea07dc34b4fdb892a10827ecc6650cde3f5e16b8fd5893e031a7e9c6850d2214027e8c6f50da13f3e35a86ce9f9b1a643684fcb8922132a59dc6d316753f2607783129f8f20cc3eb4fc585ae192a7e1c08d092a11827e0c6d70b1516062c086e89f6f02341f28fb69f7f123c22083e308453ece2478fb29f7b15f424885649f77123c22284229f7303b4223807c9f6f12342304fb5891e11142104fb3888a132a110c233044200ba7d8c6a70a261b1a7d7c39f0dd13eb616e82929f5707e41474fa98b9e300a7d3c5910ced3e9625a84bd018d3e8e3768fa1904a3e7e41d88389f3b1a9428686c69f3730e42828c209f331a9c3634f978d8e19cc1964f9586360e42601c1f905b2094a151c2ed054512ae25384ab1805) (ReplayFast.packedGroup 6 0x41ac36d81b120f70124222817e90cb1b54432906b1b1e06f40da8e211f7a369a83acddb208e41746fa81eb059e01841a2823d0eea1c2c3a787730e0e1cdc692807f01a2121405c886520d6363c0de904f1c4141ae0449050a09f126c694c6d510e313f42b44865868a376c0308d6d1f4e06dc0df90311b4e388407b810720d63514273814102be38723c9c0b105be1e4c823907b10e20eb41d8837706c2093c70686d70db60f6c1d980a5059a020c36a8d29053a2194178878b0f1a1bfc381877b0e56413c7de80f120a6031c0ce848d0122001c01d82810be23542827c6d90dae19ac32990398da627f483a8a0290e302c483d8793208e417416f903909460eb41d88361049e383469483b30daa0a74827847f090a122c43280c701e207842b28e6690cb1b4c43888670c4a219283ac625141540e616f86db0dae40e416f9074a09f020c14e80cf209d41ee3c9904720ba0b7c6fc907586aa0ec2838c065000a04f2836c09105e241a63959067906a1e3267dc08d091a031a3c9ccfb04ae1e4a4f5c9eb01712e6e411874c971f1b4c5cd8b950c4a2e3a81ac74d1a13208c39b49eb8e723f7c09e479385be37c467d808713d602c436d86d7075a0ec406383b307b60d840cf903505323422387c70f0f253426684849b20a7414c6cc81bf1ab9414e0dd81bd1b013426706904908fe413c24782591a11413e16486d50da60bc4827878b0016017c37f8d690ef6304414085f11af1412604080831b19342606e80d51a1140d60288dc9810e027a67dc2df010e27ac05886db0db21b5c15c83ad07620ecc1aa83611be20f6c063819f1b9237e46b88e0d1b220b340dd808108fe021c02f904f01aa419c67d4fa79b1e06ec6b64dc99c1a372414d8df89cc720cc3a44d3380be34ca71ec05f006e034c0b08e2580ca382605c90490e3937c636d86d701c640e24f5c6d31be102c636d86d90da602c4838808713d6344c16f9069057237c60fc82969bab11042034db987860d541d54d1393d637546f881e700c202c414c86db0db2344c05280b320a636e482d8e2505720b6c1d883ad1b0b0d141d990789a2702c46898e2505aa356e17f83ac9a2727ac6ea8df103ce41c404380b105321b6c36c86d305ce0ae416d8297005240c46cd80811a2627b406c8db9094638f2689c2db20e2021c731847f018d27b616380610172413c39b83b30e0e0eac3b98345047921be437876e93d727b41a2907101620abc712907b1a26035402e89eb1b720ab470482c51f4e0eb416f81a71be2356c73880350ede1bfc38e80651c7a05741ab8d849f4f27ac83649ed93d636e47d383aa93d727ac83d8d1293d741c405882ad1c1241d416f8df103d60abc71282c5010627ac1d583b313d927ae83880b1055e38941568e0903d60b141a289eb206941ee1328e3ca0f30bc47f2823ca0ef20cc3b75075838241c405882af0db61b5c1d883ad06ee0f6a834c2d520d20eb2839c8350eb141c6058904705aa0eb40589069208f1b6c36c86d3057a0b0404582db208d398e05886db0db21b4c05d80bd075a0c1473182bd0582411e0f982969cc702c405e83ad060a38941d98817017e02ec14c86db0dae1b5436980e701c603842328e6b1b720f6c6898e6320a60d5402e80851be20b1c823506b8daa15a42b180c503b60eb2831c8350e69416e16a904587920eb2058c0b11c7940ee37f90378ebe072a817c6db0dae40ea739c76f10661d7a4e1c3ad018e0ecc23f81c9017241243af40b1a0ba38244e184a31b7202c471283c307560d141ab83551b0a37c402f81eb05960984133823d1baa344c3b7803701a6058472dc6ff0e3a0192251c3c5075902c682e8e0901620a6c6ea89c31b7209942518d129a6703fc05c87330e6a1cdc37f87030e0e1d7c3ac874d0396065c2a2813e89470b1404183b1075a0d5c1aa83b31b0a37c40b081eb0945270e058905d1c12020c16182df05aa37c471281eb053637544e183ab07660f146dc89ed04ca344a4f6c4a302b2059c0b08d5b1b0a1e46082814e89470364829806103921d7c3b187650dfe1c1c38587330ede1c843c880b9047e01b403282f50b82128c01c8e6b1f7e396a4e1d05d1c1202c416a8e250536375414e8d3305be37c40f582c3068a0d5c6c282651a2627ac6dc819f034e270a4f5c061047a1dbc37f871d01aa414c4f58161000a01924f5c06102c204f411e89e78e9e20443ba49c39b3603fc0dd80611ab60994689815d006a03544d0c13d00ca245e3a4886f90661c72430c76110bf20d43a140b190be0eac81786d510de27b442f83ad05be0eac058905d1c121a3c3418d8506d640dc1be837b0d5627ac48b86ed1f423e7242fc3b320ba382436a886f13421b4c4f3827d10be02c4041886120d602f406282d51c4a411c8228e6b1b723ef47399041209e033c06a8d331a2626de0238179123f111403e486190de26dc4e186db0dae1b543478683123e0ec41bb836b049e279443083db061a17544f44861923e0ecc82e8e090daa21bc4d086d313ce09f4430885f0162020c1e48e25208e39ac07889a7891e031a48fc3b320ba382436a886f13421b4c4f3827d10be02c4041907090df02c482e8e0901061b4c82d886f134e281c13e891f0766418c838c0c505aa3894822906d9b723e9e1e28e3c923f0eac817905d1c12416c1d682df0756)) (q (ReplayFast.packedGroup 6 0x424e17381949af336bc0db8d78a1230d5c0a750478632411a68ecd1d1aba06d46b04dc19b4606d40db8d8d20d635a2690c8330ef51e666e087991a4127b604582db0da60a4c14b829903ca27b2846c3b305e9421641187729b830a8414e8dc0a0ff1d8c70ec8230e411c4603087109bcb05840e446ff80be02e481a8144832b1e4c36a86d30dfe0654682cc111bc9065636a86d318220652500c0dd017106560ca86ff1c59065603086ff032a02c434682c90f261b6436b868b0d0636f450082650cce174c6798d791a0a194c2e2897702c236bc25182db1bfe387483f5047865a400c1c94e5390761ea2500c6ff0d1a1e4c05886db0db21b5c34586830cce174c72990470ca6171415c8dc11c3a2802729c68b0cf61b642dc826d1b7a394a823c2db207342141d64e538daa1b4c608908d0ca6171481c8cbb208e16bc07080471ca6423e221807ca11b0a6414d905d1bfd422e16d83aca10b0ddc1d850678daa1b4c83e4dbd87120dec1d546ff8dfe02c434687930db21b5c36a86d30d161a0c33385d30ca6171464d8ccd089e302a68ec1b70376361a678c77d171f419c1794799853634720bfc04902fd1bfe3c986ff1bbd1c4601a80648dff02c43c9868d032a42146ec85f10dfe367c1e283ab06fa0dcc36c86d70da61a2c341867b0cce174c3298ccd166e336453b8b8f0bae0c641db8cc10f6e16e438882050f320cb237fc0b10f261a340ca90851bb217c46b2805f0912021416486d90dae1b4c06c81b701721ccc37f878b0cce194c6a282f505360ecc6de83ab04ca0dec678816112f542166b2805f0912021416486d301160b6c1498297053200a48188d8b03761c0c6cf904d81b234b63298d448e071a3c34184a306d60ec20cac7931a5a1e4c381819519e63792824c8350e55351682682f299e71b4c36a8c10832b02c42e281948e0f0d147384703a0d606543c980b10e0617146c5409f810e027a381c0b10e0617c40ca85270db21b5c36a86d30e0d26de8278e668e0f32843118667193d1c0e8359049032a02c434682c90f261b543698dd91b1a0184608904f136e37fc7038489037a14ac05c87330e6a1cdc37f87030e0e1e2c3ac87731a8a08f41a283ab07660bd4311861f1941065683580b10d1a0b243c986d50da6304482781951a5a37647038d8d1bfe122c83a49b78192036406e80d5019e368c7008cf3136e348283ad04f1c0e14ac0de808500c241ac84280b90192037406a8e0119e6111483a5085810a018439a87370e061c1c3ac8773047e351600981969a5b1b4c04582db05260a5c1d882191a890656827906b01621a341648793032a34b42f890891b1642146f65089810601840f5870b05021dc4843c8350ef9421605887930d1a065469685f10daa1b4c34586830a56420e2e98c989a5b020c82786d30daa30448358d951bca39840de81eb091627b406480d901ba03540678daf1cba34144db8d2c832b194c0ca4d099a121dca694c1db07b5203e0438051013f039c04f4195a09e41ac1648195091217c4318880f0e0e1dcc6948ded1aa301843854d298db21b5c33386d50da6242464f870b0a56362a0cac29d0106413c36986d5182241ac1648d2d1b2a379473080610e16122c0de87710ee61c0c38387590e6e203c05c863101ba09ec72e86d30daa30448358d950592123c6948e61091606f405c819501b203ec6d781a71aa14206028809e9c3b1b4c70e8ccca0ff3794682870b01aa3f9a83ec08d08c9280636989fb1402188481c50758db641d403e817902ea06b283ac6db1f4f011c02481b09be30234246846490cb12344324dc58e6e02e26a2c35704d51c2e0f5823e8d1b1e4c058868d0e1641ac83e8d8f1bea413c7108ddb0b8a1b54369868b0d06304470a85d30be214ac64c4865810e1b5436984648e173714052868d01621e4c6ed82cf00c235b483e8df503d637c467b80d31b4e067c4328d8f047a03fc3ba870b0e9e04f40ae81a71a8937c63c9868d20fa37140648e0d008e021c36d86d904ca37c270ec27b166537c615c809e9b8b1a3404387931bb602c483a907d1bea37c40628dc51c3a3e9a6e2c1eb059e01846e2906b1b1e41fc16780610ee61c1c39b80b9037a34a47104df18f26376c058868d20fa37d40f5808720ea41fc16780610d1e1a0c1d683b106ee0d146f8836b047a031c83587731b1e1c1c39b80b9037a126c710507d810e1b4c16d8293055a0eb41d8837704d541d636980810106363c6fa903105b6414601482969f4f41fc167806101721cdc38387731f4e0d141d882db1bea07ac6e24fa780c21b4c11e8e7103ca37d416d829690cb0d1443283aa9c3b021c8288fa713bb067c6d3468d816241fc3c98ddb059e018436a90471a4a417403f8df50d1a0eac4ee8e1d01720ec406080c520a2369c83a8d6d037e38840ed8564a0a306d40db8d8f20a235b283ac6d520d6363c0de88711c4138760f582cf00c21cdc38387731b8b171411f49dd8d1a0eac69280cd1b4e21961e28e0c8d1b1e4c058868b0d06174c83a8e191bb6411c82e8df503d60b3c0308345047a1dd4385874f0ee61c1c39b8d2500fe41fc36a868f0d1a1a0c43280b9019a032c6d38cf71f7a41f4710836b1ada09946e2829f0b8a387428084ed13b941fe36a86d30912304470a507d9a4a01fc36a8fbd1c42122c05c80cb19ee) (q (ReplayFast.packedGroup 6 0x11a4721491f858a020c826489f893a1b5c36c86d3018e1924073866e8efb38446fe82c50106036425186d50da603142348e43113e0b846f1908903d6170414086430efa193c5c7489f9c2237f4162808301b2227c72848a1a0d635d40db80d900be1b543698297018a0b0c16e84651ca2390c042889f891234b23bdc4a320d635d402f8e110daa1b4c0cd819f005200ac0838d2b1a9601fc067803b01221cac394883510661cd43c6877b113e0a5c06282c305ba11a41798e511c8619542448e4501723ef40df8e4c913f34ac03f8e111bfa0b1414081eb03d2378c6e582571c51219e70886db0daa1b5c36983b307ae066c0cf8029020e34ac6a5807f019e00ec048872b106a1e3417882c3058a0a5c6fe46cb854e364a251c6db0db21b4c0458087057a219a153c347054e247c6c7434784ee1a3c34186d3068e29c425186cb20d642ec81c83ad06d60bfc186824f1406191485889fa8d9709dc1a386cb07561e9e1e18d908d9709dc251834714e219ec34186d70da61e9c17f83c3061a41745018d8d113e093c36589fb0bb6281244fc6d31b160b2c84485c10c46191468947a784ee0d1c346ca710759128e1a38a710da6356c50343479b261a2c33d8e2904c21b642dc906b0d1e1a0c12d836f0dae1b4c1a384a313362b441818adf0bc23fe457044a389460b9c18d872107250d1e369868b0cf6098436c85b90d1a096c34189ad170a0c0c17b8b950baa0d1c5c64721876a403c3d4468d85fe0e2c1868a0313e6178450244a38da6268c18182ff05ee0eb471486d3166e19ec34586830db2096c13085b91652175459883478ba60c7624e864884ef1a3c34186d304ee2cec251834714e20c7483590bb20720eb41b5830d049e2cdc598864521610c761a384a304ee364482d8d8714e21b4c6de826721320c7449b4347894609dc6c98e2920d60b9c33d868f0d161a0c36c86d304b609841b785b9150e2ca41a38af507160c3459c85e1166d0d1e14c90b720d60ed46ba8dfd1bc61edc1658347203e38f2251c27709461a347088e29053242dc36986db0dae1c8457a837707160dfc1c483d7150e2ce45158937062e067c0ed8799164208147d88783a0420cb2390ce2905d60ba414c90b720d61b4c450889f1aea37f4854829b053a378c6e58d2b03d609940d1828519fe352c3bf90b502ba208c39080648d1b09dc6c984a385321b4c82e8a71054e36346c88dbd094642646c489371b0e0c766ae816119cd0a9e538909b2072383213bc6db0cf61a3c34186d3063a1ea441d87830f2e09dc5388a1d216641ac85d909706d60cf41d6824f054e1e9c0ca42a7a176093c53883ad2136425c36d867b0d161b64369905b04aa0c340d985b90c8a023c05882a70d1a42fc1058cb90c463302153c6d314f2331410582a6a16728746c84a778d5615243774a1d84ee29c481c4277a17a0c743d4883b0f6a09dc7088e2904c2372c1da8a1c84ef42f46c9906b1aea0a6485b8dfd04ee29dc18e87a910761e5c14d829d1a56068c6a580f9216642fe18c832ca17b0c743d4883b0f2e0a641a2831b217a42ec85b8dfd04ee38f46f18e292153095c12d8dcb0536384271ec34521760a6485b8dfd010638a4854829b053e3844695826719fe03948358d7501121b54369819b033e00ac6d681b71c7a11fc063846905ae42e672184891ca142de04486d3217142a6714808905321b4c6e5832d04ca098467f8e11215234ac14e8dfd03e60a52854c0d5216a41ac6ba81a31a9603e40ae8711215242da85ec3451b2642ee53883b0a1730a54014903095c7079414a4a3d886e00e40344a1d8cf61a2c36c86d30b7228f454a8ad10416287251ec37706e628f41058b8494ef19ec347868b0d061b643698ae306d20dbc1be8257049e336c2dc8cd10bae331218ec6db0cf61a3c3698393072a0c7418d831904ee42cc5718a7906e60cf484b8d9314e229da859d0b321721a346738d911b13099c1328d8f0536362285ccd9319fe41ac6ba90b91a56068c0cf8d4b1b5a056c8358d75033e36b40db81a31a96017c09e87490e9e20cc40887410eea42dc73880411bc609646e550b9853e0a746e582631c2142ce36a90b31b2602248358d75217636b40cd819f020e34ac6a580cb02ba42e285dd06b1aea034c0b090b9a16a0174032871d0e3e20cc41a876f0e8639c46f190b71a560a7c14e8dcb04aa384285bc1a3023e352a85ac033006a34ac0d18d4aa16729c43468a77875a1b4c6c88a1d86ee0dfc50e468d94e21b6c84b909b20720eb4346808f0366416c7064a7185c60b540ca468da0d6425c36d867b0d1e1a0c369868d061a0be41e183b1067a0dac1278a770c8a29c4858c62301611a3636d86d70d1a3494171819f215f40e41ed509ba0d61a3c34186d305ce0654171903907620eb484d836aa15b0c6c1c950ab82c2057469d819f1a2d20e641d8839204d42a63a188350e3d429e6c685f11b2940be074902ea14b12a42278e5ca13b1b5436b86d90da63ef424f90958cde192248fc2e7032a0b8c1d89095213a0b9c0ca82e30db61a3c34186d70db21b4c1b583ad07b61274324827104d619bc07481790096247a851c493018d428616282c71bb1427e1738270a13b0b9c0ca82e30da640b41d8909b849e1e9e3d386449a0b121c682509986ae0ec284bc1072061425684982e32071) (ReplayFast.packedGroup 6 0x15d46468c870c4a339e67380b8a1d706f40da8db6a1bf0b2c73843098daa1b4c1848e4521be11fc4219100a1bf0c24722808100ba1b5486f8e4d21e612440da88430ad2402427380b90e6e413c4118d750e9a442286fc3091c8a03cc036808100ba1b5436981bd21be210c8048e5101721cd441a87590f9e30447218e3d018e0b446fe8da79b4e42aa71ec6d50da6022c71e88f290871b4c16b8842a1bf0c24865c48f1c89427623f86d50da60b5c3248c110cbe399c2438e5ca12b05b40e548b781e62cc2184c309212a11fc2428481116e40fa84ac3090102017436a849b0ad222dc27390092129383641a87ce9663022c16880c6861301b4040805d0daa1b4c5988fc71c9a378c0de8c111c860c248048e5101721ccc39a8833106a1c743e78e0d07ba005c86f842b21390c2636982d70c92193418485c11bfa10f41658fc09f8f1b54369848309023f1a860c0ef018d427686084229f83017405c873310661c7403480071cb50c26369808b05260c240634b3180da020402e86d50da6030c062847f1c9a06f4608849d1c86402472880b90e661cd441988350e521f3c7068009166237f422bc5f108da115a598c6d316620a4c695829908de0252706d0ab08a637f42378b311a55369e00a81969a3334ac5988dfc80db432c03680c901a6035406580d721e6369c68c82d520b6021c6d888a18922031a036d0cb0db61b5c706806d11420b7c3c983ad07620d5484e83da80db383403686d5219643ac2b281930db643b47e080f3220643a2706d0f721fa441c706510981fe429a883d0fd00da432c87581930db643b487d82d5220b03cc0639103810e06ba87ed0f70c3a1b5436990fd2203304485c50f780da1b5486590eb0aca394487b88a121ff43d4857ce5105c60eb436a86db0dae3ef485748a1a19643ac36a85690aca01b42b584e700c6391472490f3209e3ef445081b51aea03fc85390f9a0761d2287bc6d70da60b5c87686490cbe162a036d0eb00da435c728848521f21e4c70882c921ed43e687590cb0daa159403684a10dae0b4c87c90eb00da435c7288485217a43da036c4a1219643ac0368e51090a43f487d8194a1fb402487b50fb8daa159436b90f9a0b6162a87bd0cb0daa43ac2b484e70102017484ad04f1aea392407f81bb02ca40d605c9035027d01b625090eb21961b5c36c86d3116e01b4161909480db432c87588b709421b5436990f500da30442408e42a1eb1b5c36c86d305c64252036d0cb010201748278d751c9206ec0b2843b00d922de25086d50aca15a436b86d305ae304486d864d0b16021c20c905b1a56390c237843d116d43ce36a8e451f7a36b2878c193036a34746d690ef86c20ec2876c6d51f7a416c7224469811a11a2875c49b219543a616980c69a331b546978fbd1a31369e36a8da71f7a3862873c2e12129439621884aca1c741fc0e750e180ba430286fc05d001201a286ec56b09611196046849708c9436e36a86d70936159406380f321b303bc2c550d785c2344a86ac6d70db21b4c16e8649218619ba865c6d50da630448654b3185a22cc271cc2d51c720eb2869c34507614346046848d01e6031a728c0b11ca1431601980949b5f034c06a90c51b5d433e70e877ea19b126483350cb8a42149c7304fe585ea3f947384e39878638e2692c0d501963492864c7d7095d431e36b86d90cdd431682d8e14a1871b6c36c86d301160a4c14b80c703e6039c16050c18b82396a39ec73d017142f685d82cd1a26394285dcae11bf942ce6fe82cd1ca142c605c873310661c7403450a780ba058409f4d9b84ee429c6cd50ab8be21162854c5751641426670e87da9a271b4c689507182c2280a831c16114f1417e14d8dfca09b1ccc05c4d2d9a5a37f2825cd451bfa0a6c6e55041817240e682582f4a0431b543698487201f304472150099ca20b3c6f14fc79822398272dd05f047d38f62f88dfc9c1b18740ca481d906e207433b4d5d80ba35726dece1d0f1d01b6704806c9b6b0f8c2104d8981a635fe02e806c9abb00dc0324d5b82c2034c16389a09a6f01747124d2d858a3842672c05d19c9344e2e7864c9a13017401c843700cd341636a86d31a09268602e8d090fee1ddc11e8013000e2682684c05d0e4a1d448384ceb89164102673cd090485339672d8732971f0b541d84b8d97361d6a59dc0190172418c3804b3985ae19323e3c8230f8d2cde08290909663021c36982ab05252c8605c84b11f8e1cca57ac2d70cc92b86045891e877724dc1dd489f9142227a568c05d01962b4256fc15d1a912b460488067150f38743964a7981fe04f2515c2d5075909fe041827e923f1b4c48f4a1da0d6425c0c34a07837e409c1c98a05907a1eae41b87aa9407017406981b7039204f44fdcb9b0ec51e06408878093e71b6c81881070366023c83590ab1a6e059c6b049ad8fc21ecc39849a3a0b6363a4cdc1df0b1524de41487b8923f07e416c82968e1b1fdc38648a1914235840b68ce4914305940b18cea913f35fc6da81611a19210e32f86488f5340243d44829905620a23f4c73b01711df66c9906b1ae91dee6b886cba0d63642251c7e90ff6210a1a3c15b065d0a9e18c832e84ef09dc1a382a70d9641ac6ba877b1b5a06dc02f8e1109461b6c36a86d3033600a40158107036622846fe877d113e394448f847f0912)))) (q (q (ReplayFast.packedGroup 6 0x403a184c30905a237f253cc301018d219636d86d510c928f60368d9a90e335a48388da28f9f01b436d86d505ae364c044819b020e12743e748658112066c08387cf8f9e031a421c06d01a6032c06b8db11a5e067c6cb47cf81ca03bc0d9476f8926210a184c06d0daa1b4c6c98dfd01120c223a7c06d0daa1b4c6ca8dff061341440cd406d8612032406a80d700da1d3c6928e19010e06543acc2e321451d3e036830901a643f2036c30901aa3844036830901ae1d3c722875905a6123c67547598eb201b418480cb01ae1d3c72280c90daa1a2c34186d31a56394404388651c8617c4650848f018e0bec64f862321051d6618480d51c220c240658d188e9f0c2406a874f0926210c708474f8612035c06580d50192386469782d7010e1cd624e80c686130c243a781950e9e1cd423f887106121b4c30e82e3075a0ec4326864907660d1432787590ede433412780b7215e1f3c44f8d051bd9227e02e8fe48f9f38542438e208edf0c2439a874f0da611fc17190c70c911d6630e847f0ede1f3c3ac90cd1bfe121c8578e068e9f1cd43a786d50da644023a7c73508fe435c6dc8a3d0e6a02d405b847f10e2017403186d52042378c726856921e63ef427e84e71aea227c07f90a70e921d3c41988110e3a1dd4032870b007217046cf4a3d8e6a1b543698d7b2201247e1bd83668f9f11fc86a476f9c3237d439dc2dd21851cd618487350e7606523acce0105b61d6239dc73510e20c2436982e307621cec3b784930c9a093c369873505c60c244388ae30f9e0b1439d876f0926192432783ad07661874040805d215e37b40de90408edf36ac6f4473b95c61f3c162873505c60ec41a283ad076621c4040805d0da639c43bb876f0fee20cc39d878b01720bd40de864f14f219223e7c73505c62b8c43887590926344c571830910e21cd417187590926321c369864d0b8243346ff83b1068a1874040819300ba376485790a119ce41d4829475987620d141d683b300ba1b4c700808b123e417414b8de90532079416390788e6b21c4184806d0102017436a86d31ae228f45708d2d01721cd441a87590f9e376c7168e511822369c7214e2da17628f26edc871147a391424990d69b3f3efc7204a3d90e235c4040805d1b3e402405c873310661c747228a3d0d161a0c2e94a3d9f7e28f47204db990e239126bdc49d061243546fe4d71836a43cc4db4ae3861235ec5718194990f0b6c8614ae39af621c41848e1901020174369861d09260b8c86183b10c9a37d41a285c11a26376c85782cb1c4206f4673487186121b5436984a110e211fc2428481207e43d48074871861236e40ca84a106121b5c36c8db90cd601b46bd8e311c5a1b544388db9201235ec25083090dae1b64335806d010201743698e511bc6321c32a8d71011617046a28e5b05322b8a716cd7b09420c2436b86d91b7219ac0368e2d1c632b84643c6d50da639446fe86551822321a716c49b136e1b4c36a806d1b72128418486d70db219ac6bd8c1120120314061808100ba39447218655193e35142f88299052637f26dcc4a11b720c246fcc49d21e936e625083091b3e36ae24e8c9a9b3f1b5424e8d9f10e306ec4384d9f9af61274184808100ba1b4c6f190d5058e37f40f590e10c9a190c06080bd0c9e351414c829d053634ac8408dca9af70c247084d718caa280a64dc6d70db21b4c8734c879c8617c464f4a038daa1b4c6528c9f0c4a326a479d0a10596376a22bc66f0c890c2603686d50da60c24169845708fe280c6898e510912321c07980c711ee189c4794c87a0ce3972501c47f090a120486b903e88af0c241698457140643c482d90ed136d280e22b830905a62b84040819300ba1b6c6cf905b075a0ec41d9834506c2321c68980b114060b3405c873710461d348828d7a9407368c6b4816101fe280a643c08100ba321c6b882cd01721cdc411874d091e35ee02e8db120c635ea6cfc45706120b4c03690cb1a2633ae7228e5101e6434467580c69ae312742478e6a990f123c7004a79893e124c733445786120b4c36a8c8708ae06ec878905b10e326dc4388d7488af115c18482d307620d841a28db920b6321c5708a7921ae3942675ce3d1c85115e040805d190e0c2416990bd01721cd441a87cf15c201b436a86d308ae321c86b8308990f0c241698ae1190e416c1d88db921e20d141b0849d016229e6040805d1bf20b3405c873710461d346b88a7902c236aa646c9fb039d321e643849b136d321e1848ae1093a42cc036808100ba1b5436980b90e6a20d43e784579bfa394460884571c8526de0de8e4c86131a3c341830905aa0eb41d883c306d6321c64689b7209e42724dbc2d5016233ac24489b721a2413c7304c8d88fe128487d8fc6990f0c2403690db190e323405882d5075a0f0c36a86d31c6230440798e2d018e022c47985f11bf1323616a83ad0786210c7184c87a1b60c2416a83ad20b601b436a86d70da6128487d85891c72367c6f68575191a321c47682fd0c92322431080b09c73416c87582d5075a1b4c71c8e51061a192286dd0db06120b541d683c3091e38c286dc0c306120b5482d90f721b643aa87bc309093a02c406182d5075a0f0c6ef82d521b638e687e84a105aa0ec41a2905b0dae162487b8e38a1fb0b541d683c320b636aa87bc08100ba0b3c03686d50da6) (ReplayFast.packedGroup 6 0x3c4263427d87b21b841e842778f661f4a11fc8330ead02e6714827d0172390c83580890db619ec34786830db2066c12f826506de08fc0cf81850582067485b83411c221e64433867b0d061b5c364838e847f41ac3bd819b03261df46f18dad1c22372c0db80d92062079c1638085032609dc01580f7020e352c02087471cb608fc228870c8e8f02142e085c51ca212747dd875f1c891c3600c870d0eed1cce06c80850e8e15ec81d87328f4f022418e479385ae1cd23bdc05f00c2359222bc49d0c9902e605c806d08ad1dce1ad814e8e7700b4205445799fe097c71440b98172364a184c08b1f5902e613e80811c86378c70880b90382115c72890b90e7643cc06e83091c5201b467f82651b96079c163876f80c2171472d473b8e76115e0e08de31c2201b467f845721e61dbc6e582651c511dbe24f80810ebe0c260dd83088ebf079c06e8481058e018436987471cb61ccc2e088330c8619343c5864f05ba417c17944579bc602044db8e4d090e14ac714806d19fe03a433d868b0db21b4c0c2826508ae1c2c72085bd0ebe022c16e8297088a007c03e475f9b96384436d86d50db237f415c829b0b5e278a385c04d1f71115e708806d19fe09946e581e7058e018436b86d90da6391406e8e5b0b821c2c16e84568e17384406e8dcb1bfa0a6c32b8d44817309f472180b90a4e1c2a39dce4d0a561c2e7288e110d161a0c36b86d90cce174c3298a02817338a47088dad1bc6018405c849f0e151cde16e864c8e1703640da86d50aca15a4827856b1c92139c6ba80ff02c643e409f40b99b5a06d40408e4d090e1d7c249873b00da33fc2498e1101b2018416380b90e6e208c3b98dfd0e160994825470b858e0184369864f0c861704385475f9b5a06d40408e1101b201841638e4d090e02e439988330fda14ac722857508da15023acc42b09611d3e05c865520711d365618ac50baa2b023a4c061047d1ce639c80b88e8f1204500472b85321c4602380e11b911c1e2378c048d9703cc4d3431d81e62282184d04f1ae909f60368cff04ce38a213cc2f9018d072617d80c6833733fc036c309039209f416f83ad07620ecc1a2836100da09e482d8d1d0336125c432427980da09f413c830880db0c2418e909b04fa0c240368793063a022416f83ad0dae1b6c1d8835507b6075c063849f06c207246b681bf1c4101b618e830904fa0b7c1d88361068a0eb41d98ae120b62194036819b093e02c218ec30904fa0b7c1d8836115c2072436a8d1d20a628f482d874884fb33cc13e86cb06120c740ca470390221d1a036c1c900da09dc6e085f11af10c76184906b0d96187417183ad07621c0c1d983450336127c87f419b8daa02240cd80f720d6072418e9071037e36da18ecd610372360213ec6cb03920294059830900da01743698d8b1b1e09f4045905d05b60a5c14c83ad076207946c2427d80da072405280b306121b4c51e8d8d05c60eb41d883b3068a227c327831c84f343343c941c999e60c2403682770daa072457082df075a0ec41d9834506c209e44218daf0e0e02240cd87cf01ee416c3b788710be202c213cc30903920b7c1d8836106aa0eb457086db0dae1c44395808904f21e4c1ed81d70eb237e418442798daa1cac044819b01ee0c241d88345075a0ecc036827700c61b5c82d886513e6287443882cd04fa09e4058893312261dbc24f83070b1224bc49c90a512691cae18483ad00da09dc3698a3d1b1a0b1413e82791b1e127432482fd060e216a388c30903920b7c1d88355075a017436d86d50dae1c44044819b212e03dc39583db03ae031c23f874d0172020c042874e8e9b0c2416f83b106aa0d1402e873710461d343af8adf02791d7e18482df07620d54036877a8e571b54044819b01ee0c2484b82df07620d841a283ad07662b8402e905b10ca27cc43880bf08fe020c4e180b91a7600d467247118612072416f83b106aa01b46c841c986121a3c34181c90e0e41ac3e78a2b171e0f0c1b5470781aa034c184806d1346361a0e4c3090daa1a3c34186d303920b0c1d683b107660d14383808920d6066c381836b005203dc1e1829711e621c2383c30905860eb40368d8b058e1e9c6c741c98d960c240ca81c908fe1c1c0448309212e1b2c17180c7190e43d20e4c3090e0e29c436a8089033603dc014906b0612017436983ad07621c0c14b83b3068a27cc438808301721ccc39b883310461d7c3a681c9027a3582383c6cb061201b46c78d951b161c1c2438489090236648578d968e0f01b46ca80850612017405c89ed0e6e28f46c6882305c61dcc38383b08d970c24036868f0d060b541d683b107861b2c1b5430980da1b543698d930112066c015830908ce390a184c06d0efa364c36a80890336041c6a5815d06121f3c85a8277010a1c446f18ae11bfa34b42f88e510e5634dc0df81b71c9a36b43a4c49f1f7a326a395c47f21ad1c46042806d0efa364c36a80890336041c6a5815d06121f3c85a87110e3e20d43958749037e06dc7268dad21e6067c695846f01251d261848e1100da1df46c986d50112066c0838d4b02ba1f3c388871d10661d2439982c7010a03dc02e80b9027e11fc24384e70ad23932650c655095d327e25d866e990f1b6c571c0f113bb039c0d947cf81a603544ee8d24861301b413b86d50da61f3c72883090be2)) (q (ReplayFast.packedGroup 6 0x42061f58422a0f31bc4374440d8c2a19ba201c4030042103283ac3e5080941c67fc86850b7141b63cf832ca0d707042c35067845e0d02831c50f0d8d417e37c830d0ccd41761cd822b0685414e37d8582a0a31bdc374504f80f60642826c6f70976162a825c3170699411e34885b90b6e01641f38404a0830e6c374503f863e0cfa81dc39b067940e63d68311054d40de35f814b06d140c631085f6a0431664302500f83b60f52804c6e70dc219927f8c07b08913f9637c830d07b53f6e2ce859b005d3f667e785889fa324dc1db4fcf83b2031a7e3c5990b713ef618c83969f7307cc1484fb390521b1a7d6c4911f5713040634e718b2217e21ccc31b073139ae16d83b09ccf021c07180c69cc3126c27b852f03b2158272ec0f11141396e01c80d5086e01a2726c59f0c0939260678473007e02522afc55f1c8b136c2994e43817e02f450e859f0c9136060488d810395390626d85590a6538f60c8814e9ab70f8c27e8d5a9c73034401f8477012935a63088d6893e70a6c0f489f29c63014c6e44e2d8792078a710cd9504dd386601b80688eaf169c3ab4e158056042408584291c2317242e686969c0f041427e81509c030b541894dff87de0fb434b4dfd87460cea6fcc86f0e9137d60298ded922610126f4c48f0845378e7ec85829bb70d140a74dd983ce3574437823c9b970c7c19d4dc1893610a26dcc4830ff536de0278dc89b6315f40f14daf806610c423b8dad80ce36ae54380929b4f1c9c3f084b08cef19dc38c834c9b471e841da4d9f87860ea26cdc5990b6d2cde16581eb010601846e29085166d366633186610dd1365e1668dc49b2b039402882af1b91364e16a86ca9b230b5418e4d0d9a1a192a6c7c59f0c15363631b80c69b171fe43bc4d87820a055a6c2c5c10845360682487609af7127c50e4d7986c60d7c34b4d75858e171432986309ae30b8c7ea4d6d893613f42134d698b32182a6b2c7450e5935864f382429ab7126c2104d4b847e065a69dc53f039534de18c83909a6742fc80183909a5f11dc0494d2d891e1082695c32d1a4b407c3db83b49a3b03ec0904d198af6072a689c48f0989343632485c90c152b4656887489a0b14e42b442b5817a0eb2159c2b505661ba21e3c3c70dd1340e1f1840499ff00b42034cf78eca072a679c43f1afd33c6823811e93f715cc27681cb13f604fa675c2c70b8a194c673cfe70e9133963fd903699371fec8644c87805208d2602c127043600ba5c6c389075d1c0e09f8b8d032d0066090870300312e3e1f184289067035414e8832966f08f4570c34507512b7e28e819695a3139c2e08428958707dc11a4a719c3a01a244fc0d50876227a51ec69d0d320e3a50ec2e30c95281e24784289407184c15c4a0185c61cd215dc03b01210ade15d86e7056d27ce1628cf1050127b60718dc8938700a4087833d046926de17180c693470ecc1d4440987c6102249cc0e7098d24d63a281209267433c034492f8f7e0eda489c3e907ce1a5a479c1bd0ff5227e32a8485095d21c617183ae90cf1e6c3cb48658de23f3242dc0f1098920ee1b68150906f0ce441ac05502610db635f836686cb0d94344836c906700cc048482b837a34ca411c07f20d920860308e5a903f0184673481b809204c240cc1bb140d205606b90e490270214855481180fe2b42406c1b7214d202e0db8d5a900f01fc862480585964222034c05d00d1019602e806480d70174035406780ba019a11ec0610479025603f8094813301fc04c428181060a020cbc081032d024603f809088ab021422a424180c20902122c0610489090e0308242828b017c0a2413f80be04fa0a0c05f0281050e02f8142827b017c09e4453810a114a049c07f0125025e03f8096850b020c1424459810a1162141c083050519ee34c867a900720ac40f47e790561f9a3d2c82b0f491f5641b87d48f0b20dc3c244d990461362382c8230e091ff641188028edb208c3b6474590461d123fdc83320991f36419880c8f8320cc3e647bf8f821efa3d8c7c10f611e7e3e0879e81bf1fec06f47b39032202a384c83b0e1116563d985948ff31ecc40a47f78f66201a3fac7b30ff11f863d987e08f971ecc3e547ef8fee204a3f5c7f710091f8e40887f48f8b20443f5476590221d92380c8350e011dae41a87c48e7f20d43b54677904219da384c81b0ced16563fe85948a831fbc2a044d98fc6136206fc73f01bd006638480188e0b1c1400c47018e020062421c06121bd133604584cc8fdb022c7f846d18d321b423e9c6991f9d1f3e34c8fd08f3b03b47d94461811a11822dcc69b0b710cfe34e833e86831a741a04463811a118a233c08d08cd181e3698606852f022c14b428f81160a3a148c08b05210a4e04582928f33022c7d5429581160a5229ac6d50a69182e369860a8a6f1b5429b45398daa14e2299c6d50a6516de34d85b68b7f1a6c2df45bb8d3616ea2dec69b0b79182636986088c1b1b4c30646058da6181219ec69d06790d0e34e834286771a7419d46cf8d321b3a366c6990d991e260bb8b368f031ad480a477d87d63f6a036c06d1a191dee0368d028eef01b467b475f82f6053a3aec1730f211d5e2d2802e8e871c7c41a874302411d1e152879d0e1b20643c446c9873a0ae2341c179029d19ee35b86c888a315942b384db0a710f663c0875c87a3) (q (ReplayFast.packedGroup 6 0xc0c16052018d5a1bb28ffc3f308d147f607881aea007400c69b51fb852e00b423451f9a00a1bb28fbcc510c4631228fac6210c4a2f728f9c6210c4a312a8f8c5470a92305a8f7c6210c4a29ca8f6c5050a1e2eaa198c331104d47ae26f869698cf153c6334c9b81ba326a83cc69920f147a637b85889b0f361c0c751e7860a0b0284ec69921393ef67de9003217d479630f8c4e907320e4363518ba3163e628f1c7b310821bb28f0c7ab1f29477e11385bea3bb089c2dc51db80f606228ecc1f905b20a5a8ebc50512a1475685691d3940a1bb28d1c2dd0c9140ae356902a9b0303346c04c05845230124fdc1b913f5270e08289c29047033c4114ed581b2468a3e8c3df0fa13b2e76a8ecaa2af01fc8ab509581a642528e8c4910acd385624e8e14a36f021c8db4e2d81de38b28cec03d23391c060308700a39f07542c350f78bae43da697c0d11a5d473616a90c0993f1bdc64f4daf81a236ba409c489102520460198810a36312048d850a5874642928d0c03b234145e637c9178a1cb0b84872505d86fe4172403c0cb100d40863089020a2730e8489c510f8de6443a8a3c12b228d1e6616c8798a397014411a51c9a38a22728e3c2670cd1471604080831f79470e24f91c185ba031a8dfc20b054946f61c68fcca37714c430651b98b3218442dc4d8782aa361c0c84bdf89320b7430086468d5f1abc35286ab19ad2f5e2f185dd0bce32f25eac5d50bc617845ef4bd197ae2f545e8452f822a14ba8dbc0e11ae1244e34b8913236b168c01751b387c634b28d8c3df08d6114a266c1f9099946be022842f0b5e0fe22b2c4970a6215928d6c10d212146361d286f7231946ae0109153063e04c2322c1f104a5190e32180c50c892c8632b8b208a0f141c2868c3a8e371c6c37551a98ee21d228d3c1b701b240d28d2c4c7221241428d1c2a1012106a60d486e88e03020c0f58700a3430334049519f8e8a1d6a6b2c03b019a35928cec2a10129466e0f3823ca33309ec7ca51978c4644028cac6a50d8d464e06a82c70ff640d438e800500c946460f588209aa30b2c6a8518f8e7e1e328c6c6170dd1462e413901f200146262989158a30f07bc0f68708a30b1be47d751838b2e16e2198d01f06613bbe0b08eeea3031a84375517f83ce45a2883c1bb220d35960498d65024145f63078462a2f718542db5179873a0c1c1ed51778c321ba2695c3171a5545d66de82f2a2e73a6c0b18e86828b09144f38144a2e30e7c0f1516fa01a45b61da916b8f7e21128b4c2c71041459e0898109035945960f382cf0e9129c653887daa2c7011c070807c8fa31204235845307ee1f1c3e851619fba108a8afc49d084545762cf860ca1df0b7c877515b817e02f4326515987ca11828abc2c9019e3712297c52f138945560dd80ff02891fa602f81bf0fd1454e26e915187e61a5a0b9c17302a119b62988fc28cd319a436f866ca29f3e942c1514d985a14f45fb4f178326112c29b4ec78a1a04e47638f1908de3c5a8a5c6bf0d2d3f8e37d8fe2940f281c22451498d720df4366514786ea42e2058c6d301620b8c3224db78dce06bc6db81aca28b165c2db51438b7216dc02c9074a283187c2c985f2a27f0ffc200802ea27b0e1403d818c9b1f02340458d8ea2773ce47a185f11e9541b635a82008fff41b43ff5139810e022c30c822f057d44de11182b69eeb088c1a14df99bf201a2476d12711d923de1cd833a91db234447691170a76232a476c8c911ee150c4768901811a022429b48f789ce17e406180c10762159c7ba48ed920223b42a488f6920315142a78900a26b077c1ed51338c2a1ba2889c0870112444a898c60b0c1a183c325512f8c3a1bb2896c6350ccd44ae3078608a253021c04481b0a24f0e7c0438089224d3b5614f829b1da93cbe413901f217d3b2e765829d1e5d449e0ed81aea24b1acc7ff45f9873e021c011801b01120e241bf81310361113e2c8827b089e17e2891c38d221d448630b82bca23f1ecc3d7511b8d4e446a88ec7ab0f453fd67fa883ea23344641a6511b869a1b1c88cc7191061410634e9040a22f0234044911589b614e2543c03300ce2a1c4035113873e074c0d750078d4e0c6c80351118f360d32887c6b70d994436401883ea1570e74855510b8d6e080637a86cc83ff07fc1008696a2130e9404f510781fe40d2882c085090e1fea881c0e505563722880c6a90dd943fe24e842685530b4415490fd83e60a3a87dc3b71f2f1edc3dc901f10523e5a87cc04b00f943de2f285e117b92f562ed85df0bae2f5241cc839104916c62c885b0a1eb11bc2358ebaa1e73f447cc50f19d82059475450ed88c218321a8c0f101c63afa1a4c3490ce60d424f9c5f113e543ae019846f0125439e29584529e770b2479d50e58b9e094a870d099095d437e0218120a1b7022c16d80c68e8710d43a18066a1af03e407f8eaaa1ab0d1482a50cf82262712866c0bd075d40d602f9034a1971adc864c6f31ff1431e2d086bd0d2d431605f80bd0c91430e16281e905360a02834d06905e542f60868156a177126c2135081892a420285cc31f07460cf21d4c2db07510ac615890b781ca372285ac3110f7142ce13d86211eb542be1ed8d910b1542ae17f83daa14f0e2c3e750a582560cf2850c2230675427637a86e8a137136c29a50898c421bb2841c60f0dd1) (ReplayFast.packedGroup 6 0x1854810860b03e64dc29cbd147063e20ea9cac31f22954e4e22f9020907720ec1b253919bd2457c334538f89c606649c3938da55614e29c3c5330a6a118c0cc8fdc90cf48dc433904aa2331a8488c9012a6934d2477f422184424dac9c3538b8d7a4d9c34b538985a6174a9c3c12706794e161f1936a9c7b38f40c353838c2a0a549b89020a703143c57f537f9ed23cd414d8f58a6fb0dac9bdc1110d2d4de69b38366a6ef336c13d8b40a6eb1afc8f553738b721a4c19d53718c1618e4147536f8b721a4c2cd859d06824db6093802ea6d70c84191802ea6cf0c949b35369828e06229b3c327005d4d9624884c4a6c71934334534b8dee4144333902d017147c64a38513175d3e8e3508fa28e371a8438d519380c2464a631c54918c530ee8f8934a8a23257c2888c3aa6c328ac05c535f96b614fc5c0535d8dde28141ca4a95952a18945495333a6662daa9adc6bf09be0c9c34b5359938a06c2949d29318b54d5e35f9028a6ab2c5c85f8a5ca6a7052c1b2535182560d0a9a7d1d307294a369468b6aa69b1aa456d5349a6923c429a5cc190a9e309a9a4c15d1d414d1e3d2883ea68b04240858696957b1a8455e5343864e0d9a0e8c1d1018d4d0680190bea3bb166430991dca67f138c29a533d8d4631e299dc6130da63f8a99cc1d520994cde29e894ca66b14344ae533396ba143449f4c1792a6143460b53318a2a2542984c02326114cbe4e4850d12294cb660f850d12b54cae5da8509183d4ca65a2850916b94c9e35d85d29373308c4af850b1771267e09c899e936726cc29e89b8a64b1a843538ae6a647175c2f08a72a64306cc98fc0e71c614c763799148a63707542c553198b2217ca98bc27121f209aa98ac5d919a513c635584f0a6270dfc7f253118a86403281ec1c120794c3e35e85d2a61b4bbc19d530b817a3722984c01b026244a2983c83f24014c163569300a60714f45f553018c424bfe1769270957b1aac3568abca5fb45ac37652fba43a480297cc6b521912fbe5f78c2ea5ef144c4ab52f58a0a306a979c6f905fa0f6a978c53f1549491e35d8697236b16848da44f19f3e153c37744a3894613c241cc6a110713ece37c924694ef29dc7d9883e8fff14144e445b18ffe16c2977c21b045200ba5fdc53f17f54bb618b86ad10054bae1c48fe4a54b1afc95252e989ba431a604c53d18114b9e3e08728a5cb0c3c25f8668a5c714fc4a652e18c42491296fc7390fc6155a96ec2ed22d94b6e0c981ac990f0154643506d871641b296cc3870d9d4b5e1c686ce92eb071c4ba52d58a8e152463052d3a01a401491b4a158d561ab450a51e3a3c64b462c885f4a3db47b429c50b5a16a0cba967c31304d94b360bb817b03594b2e29f8bf0a59337fc21452c7835a06bc962c04f02613e8e7d186c68a2314445dc50a5870a4292961c38121494b0611585baa57f137434b52bd825e08cc1a052bb93da4ae602981b0a56f188490052b586fa1b3a959c4010b754ac617582e90e714abe29f8a4aa55b30ec29f8bf8a557125c23152a98a7e2faa953c4db24dd2fd629f8bf4a54b0dec81452a38dbe16fa950c5970b754a7e30a9182a53b0e240c849ed835a27b40d8529b803e00b42025299809a09b294bcb9f0a7e2eba94ac22d0b7d4a4e61e850f17754a4611b928f862e1a9c1a5528d96c2143c5a251ed892e159a281d28d23da140a946cc19187614245d745039846140c5dc528b8d421a9c3518adca51305441b252878b3a08742de5285892e49ea941c5930c3e17d2837c0bb03c641ba940c1ad0362038c0f1527f85da0ed293ec22d0b7521860908861039549ee1f28462a4f318848c052778dbe1b3293ac6bd049e165c2e952738c2a41e2938d16d0dd949be2e9926d893a1082660c3e508cd2f4e66085e10bce2f4a660ccc10bca2f8a935c2ed041634aa934c61d0ccd484629f8ba297ff151c908453b8a7e14ec5ff4b758a9e151c6354b59862e408a554c53f15512d5e5ab8b590a7a2dd25abc53b0a7e2d5a933cc010a7a320a932c54f18c9498e2ce821d0b71498630a9144a4bf1aec34b525d8492168c101525b81b245fa92bd2570adb15e42b69259876e45ac80652579f3243cc412856f24ab3e7c80649138d7a244a91ac625246a41848805253954a14f45564b5f96be14f45a95251985614f45f94c31986214f45fd524f985214f45f84bef8a7a2fe25f6cbed0a7a14ec5f7524d97e614fc61a4bed97da14fc6134a4f949e14f452546eba46a4184375524ba45a41f2375c6250d521baa924c5490dd548c636f9230a48f0c341e94af595ea19ba922d16d24012ce659c866ea4871af41b550158d6e4052920c20b242f485c7cc523f8de245220e4c30f039148f61868c9ea4770b9c3345239841648de18b832ca2a30fc48a852358b2618942f9523389761992918c4bb0b0548be17382b8a4530c5c914522d891a160a915c303243516a61f985a8a45317141a552278f360d2a912c1932135488e24684990cd54886181866ea43f0fac24a8462a43b24bc422521b844e0ae290cc6a10d5232f290bc3170f0547ee05e80bf23f54856153832f062e2a12198c3310d8d484e1818668a423152462e4be58bc2178c5f2520f8f5a3ece3508fb2a41b0ddc1b2520b8056008409852098d321bcc374520789ba00ba1ddc3bb0d8d481637b8582a407))))) (q (q (q (ReplayFast.packedGroup 6 0x3932a37c4db274907362ba81cca8db1b9c0d74dbd9b7a3572a35c6d50dd146062a3918089471aac25186ee90c303e40db8860a77b167c9de546986e6372aa33c6351c9944260d591090359519637281aca8c7032c034546185ba0a5aa2fc48f084d1c863908f948fcf0ddc127826a89e71e943f3834d0cea13caa2ec58301e2161aa2dc39b06720f6a8b9c2e30c913c3e8b9816d02c23c3aa2cd073032d515e07f813ea8ab03fc0cb5453873e06baa28c1ff051d462624b9188a89f0a7416282f09b7b36f4178527b81e6131a774c44123653a1601980669cf7123493d49e19dd23a1473d474f85921d3a380c2cb0e01267e48e899f13c132360db944f191a04f2a27c15b1d6d51363e58730a56b1ae495a544b874a184c9044d1981b63462a24c10d02a1511e07481e2a88b12541f58428a88717148b287790fee17a2a20c13528354a161f985390a6a4a142dd53ff8c2a417a8d4c61127fd0d3e02f8061069d1c0638091a88d93185c364543f8dce19baa1ecb9b0e0a134c783543b87123ecaa1cc10502a548b62ad922d0a6545d606a917500d1407625b901c8e77016439d8234a86f074c1cf92eaa86b12eca19cc9f15ea19941878734a86310749b39356a85f1204257542d818e18ec2e9542b849a031a53bc50514ed50a61f1840aa84f111413854258a8645baa11c22b0b2e508619d86e70b710fce34885350a720fcc955510da21a1bbaa0fc6950d121402a0ed32f13a9506e2ab819720e61fc2420c83d1082202438a9141283311b432c5417849e1af4a0ac59f0ba5488e91186370c0950361cd940ca8270e6c115940ca823117c299540f841242fa1b8c371203150361b88dcaa817016479648678d5a219a7fac6ad1fea4032650c0dd194142c602e90b0a81306fc2768f06a80f03b445054058882356aa01c0fb036a065a6d6c43508e636b2a00c573037242523a1c0350e850f061e683c10dd13ba60b381611dd14ffe2cc8606a7fb035403453fb8d4a40929fcc72300cd4fde80282a6a7eb180423153f386320e4a9f8c19321594fbe1e48270a7db056c1db53eb86321c229f4c31b06954f9e30b86f9060e199a9f2c1ff052d3b5601d8ed4a7c7056c9f153bd8c1e4ef29a8c3a326a14c4e1cd9312a57b0e8c95e519d819e467215dc0cd0575167630c859c82e704140b9493582be24d24f5c05f13d520ae040882aa7c706dc78353e1886200e403353df8eea1c8c03280070e91441e0409106a7bb18d423150118096404276cc29d1db14f6e024807ca1430e8485053d9849a174a9ebc5b724c644fa9eac0ed00f6131a9e9c05708094f46191833ca79f03c4851537385ae430285ad0b5076d2ce659c8664a6574cac2ac8efaa4fb0c9c1928597082644fc93e93669df72ed42878c369d373bec74d815d1e1d479e04d91e68db71a6c30a86db074608ac9b985b906fe0e14345869320a24af4837936ea79b02240468538a79705341b553c986d2095c1b753c5a6ce4dd29c8c089011a11444805387828e0daa9b0c521204d4a1e17d863d0cd137d617d86390cd11b6e30a869b0db60e9411383030b7e16e4160868b0d261a146fa51e98d7a093c937459b8b7e16e42cd84049d0b059c0ad8e84a08f0d9412a85b91ddf1a4c34283688db7185436d92610b6e166c7779390a013092c1d64eef8c2a1b6c2db868b0d36411c7779287252a49842cd91e920a20bec2128de90dee40242c1855d0c994cf6839871ea3d32fb49c79387257e3f742b346dba67a185436d86f70cde4f247df4ded873e076c0d947a78a86161a36dd33d1fd60c341878e3126c247a436d8c8b05f60c3c37b86150d361e9c9e285b90d261a146f6801b279947a617d830f1fd647a42028027279547a60ea801b00ae06ac8f489c4a6c31bdc30a869b0dd21a2c8a19360a79b3f3c25c8de28f4f162c2c387a703554f2e37b81d50b163eb42c351e9818e12e42ad91e8a79318549e3d3c523054cf699e93c5845a340a9e1c55f018d4cf630a9047230616e42cd8bed21024e74299459d8b3a087c2dc4835836606bc08388349917015c0984c63864e27125bacb7518c6322a95fd117271e00ba357c6bf257d08ce357933c844308cc1104f55874606cc0d781271ea947e68fc90be834315649e081a10b0d4f062ac909aa77f0a6c1da53bd8c6a181a8f5c29b1a6d3f1e35d91ea9eab02240174f518f324eda7a7c6e103653cc630a85b89e5704a402d4ed19eaa3d9414e8edc9d973b2c7a78ed105423caa5fdcbfb18793cb60468fc69dcb1b843334ed78daa4ef2766cecd1ea23b5c14f8f309da73dbc14e8ee49d9b3b3414d82a11da53b36766829d1e594ef69b3914a96a714fc5a953bb8256078a9dcc3a3024e06640d852a78d0e4a9a9dbd3270ef94cfe0cc933ea76b0b44149514b89b6452a9d9d32708414ec616882d70c0d4e068a190209ddf4e0477753af85a20a3a697c03f1a5d4eb60f98294a75704340a753818c2a16648a193989f8f0f940174ef3a7022c32233c4670b360f942de4eef8c2a3f1a740ce891de63bbc74053a9827e003c3fd4f0781f204fa744ce8f1d12059c7834e8f82b6057474753a78be20a029d2c3f108c14e8e0a8836a8e271c4c196534d8dde40349a653a18f562074294839284430e8c110539f85c619329cec49b08454dde9bb8a0ca7371ab482553998b32) (ReplayFast.packedGroup 6 0x126c2e78eb1058e211ca0a8e5d018e3afc0748e75087a50bc75e85fb21a950be04284811f8117ee07485fb0891435624d8847282a031c0748e750b9e3ac4163877d09fa3aa487889a11d72435475b541585c63ae22fdc3e31a2e345495585fb1d720b8c1e083aca7b718c46c5cd8b0e9141569ed8ead20aa3ae29edc1b503723aac761939189fa42f296bc2e30761364e0be8eb684ff211c32886531d7e364c75a420f83d20a6c107827f207340e49f951f1874a026c0d945118a2246f68f885150a1e25528a1c073089144562898c32a07f185c18194cc9ff713dc27d81fc9eab426c7e14f058c8a09ca746cf251d1a05947824f019f322b5a773c16502d605b47734de581a63792538ca711e0211cc75f4a7188ee11ac75e48e581ae29c44724ec782c2050a543c0cb150d23ae23588e50be21f64706845491cb11aca1748e3859e3f0246fc0d7087612c484c806691b318d4a0a48d1868e0eda465c0ed27b5230637891bc9167450c2014879849e09c2423c879108e0e8c457c12b2251225e1ba903e90f30234043808911820464459946d10aa24042a185390d22232c046808b0c16238c43c8897054e1e5c7cf88af11bd232e044808d222a240436a80c3004e10848268450918322ac459c8b311a214fc46048b383aa211a457c8d924f22392455c087011206aa454c2ed0e41224e7cc8ffb1f29211e423808701123d540d54847908e2156465853d1181211e0e088e30186030404680270046022448091170a72150c0a886870d2a4b640ed857d075a211c1b7824f0851211e42388b31152224c42a88eb0272401a423c02302a20234043888724b222bc4238ec711553d5604380270046006c0128f550261238e96b88e2a5b31b540619390a5af009c96b80c3085219eca7286f50d6e4b64370906ea5b33fe436786e129ce44a296bd06d25ae1ad496c52d78d6a4b5ca6c54e7810e02240c081aea9b3539405d80870046006c04481e329b15396061802711c6432c97c8428a9c70c0c33354e18c26363aa6fc22b1bf94576046808b22b9537613d8720a243021c04591209a1b343430454db82ba3be2a6cc131035542d618c90b4a9af0a6c75a54d59d5e16bc75d54d381820eb2898c0c3018202340459130a8431a143449420a9a300b40158328a99f088c9a850798c2e41e2a66c3a104460ae297ed2fd076d532e36e858aa9931a6462b54c781d243e2991c6dd0dc619ba536c917028129ae9918a6b0bb629b2a62c3c510e1530e06b80d51c2d530687485d283db079c0f6832ca97f079c12054bd81ce52ee24684c6a95352a40ec94b0a9730b8c9e754b383b6161aa58c6dd229f453c06353e1886a10ec72a52eb858e1d22090c0f9024137a606b93e09bc7077c9754ae38dba1b8c33348c98d36100a45ec8c915c637a445e8de3252d38fe3d590ac8e6b1b74371866515ea1cd26f1c69b0bca143c61948bd9c7e232457194ab117a10e421f84331bc522f64648ae31bd252ac34d86dd0dc62ec445e85d729622ecca598587297a3eb271fc8c915c637a471f91f111922b8c6f48e3f291252ac08c869b0dca251c5d8816902d6175c5d994b90366458c67454b9a96252ce25c86dd0dc6520ca5d8fcea9631b74371858315ea162c337855d218138fe34d94b29bd352ac34d86dd0d321b8ca4494b1087210fc21994bf1c7e144425c84c10806340403e9163004237a4a5c94832976031aa5cc119291538fea5f94b91c7d52fe34d8e551a0e01342044e3fa912046433c86dd0dc619fca5f806f29825314a6185010316099c3338d711c7d53160c28e2aa98705f471554c18d361022a5fc6dd0dc634042478fbf018e52f631e94bb85f6199aa5cc69b00ea52162018d009bc7378c03a84c11a0d378ea4486dd0dc6378ca4481190d3612e42018d010dca1b7437181d50b0e06cc06384fd0e220bec0c5866704ca5212a58c699177152aea58869b0d3252aaa58c69b296252de2f294b58bce310aa59c5150bca255aa58c69b295f2ec42f08bb6a957311462b85e317712b8e4648ae308325224a5194ab295b1a6c34c949ca9571064a4494a30d3250d4956514f8aba453aa54c6dd294f3e942c554a58bb625c2a51c69b292250d4a50d49f0bae4bde97b8c32a93f30d42898958a93b311462b94998baa3132571c8c908322b8c34c9499189a524406094352499526e29f8bf2a9332b8ca4c807b15c6526c2ea949d293e33bc2e28d1105c633f2a4fc159085600d403587230f8a1462a4ec6dd0d321b8c17082d30cce315a94ec1d32539526e34d8699188952662eb80c10d365244a1a9497a59630caa48c69b292252562ed94938bc230faa48c69b291f310ca46c5d718952b8e57188c8a9130464a464ae3882a104408c86e5291a031c571948d00f65224224548d8dca44a2a44d48903a2522e37281b2a9131a6c029840a91931a644648c22a5530bec125827091931a6c60d85e10bca30845d588c9286a4aa460c54358dba1b8ca1a5487a6e61992a42c2dd0571520e31e93ce83bb1b7425e81dd0b151d3e06e874ea9031af41b74397863209ec1cb547f8c2651f62cf8606a45f0dfc7d944699f2a0ed413a922e87e30fc42968468a8f74d140174cff803e33faa3cc619045e460aa3bc22728eb18642dc53c5a78a00ba9b9c49f26e551ce135826d00f60e3aa38c49f092e)) (q (ReplayFast.packedGroup 6 0xc14161802b003a008c01490e51d8a40841648eb91d6a09fc365825504ba3afc7578e75087a00dc472840b1d7532361828c8d1d8a411616494f8991b127418282c3004600a406382971d660b1475a85cf0c8f0c3c32343059d620b1c75a80230586323475c80c705963acc01487ed060a422a646ceb100ee3afc1658eb3058e3ad475c82cf1d8a029c16180f70052345c68a849f1d860ec482283ad052e0d141938ead07660f0c2ff857526fa0d8c6468ea880ef0b3c762849300ed415e76090f102da3adc82b8eaca74f541482a454d8b8a0b3c3a487790fc21fe42a650d1890a122475f90d11d7946be215857b235e3b0c24194f4a35f10ac2bd94f5090a46bc76251ff80f2031a8d7c847235e211c75c80791ae146be0e084a105ce51b2883c49d05ae211c9b950a385ae428a6c9c0d3174b05b40334ba1859a4e9a107c20f07d63af41f18ebb07ba364c75f8a7109023afc217951722d23ab4760857b174212b43ed87c7235e3abc1318eb50cae2e9437b858a9b27083c01080ed00fa441c6c98ea8a20f083c1f18ebb1d8210cc076802100fa0fbc8b4813303160994a6a85bb1761083e24d91691d5a4e7421084e709fa3b04754820f1d62173c7628847220e13ec75f80ed285513ee24284faa20f0b0c164910689f706dc02f95170af6194421c93790961083e8ff820f1d7e126c8b48ead108e13ec16182c7220f4dcc75a44fba73a170424d842109ce13f475481b71d72545ca7691071d6613ec75551ff841e3afc8b48ead0936108427e8ea9036e139c9ce85c1016e12147628eb905c6434c6b0420f8936108427e820f1d8a47fc75c420fa2d23ab475481b7041d54968b495211d59548e21d8ec0aa43058c760551781ae036ca8b551f922e35fa471c2cf11c554762cf86010ba5546e8788e74aa33036406a95179d5a45a473a542f859250baa8ac43f1d81544ea778eb8aa23463c73a54f99d6a539e12d8eb6a85f194c17a4a0189da3b02319c847018e436c16182df05aa3acc7588eb503d628043a487790ff235d42f894e71d791536167847f0936123c24a86331d863afc75e843d01ae50bc2a684b0a9b3035c85854d7893a10a29bdc48126570f7c22a529385c212743235169a2d2463e12f8eb6a2d345a475f844526f545a69959293108e03a424e91691d66031c9498eb105ae3ad406e865729ca07ac1658ebb1d5e5354022829b29e6463c109537b9d624a4c8b48eb303d64cac07494f921f201f475794d5004200c48af85c11aa21dc439f8eb70426099ca6b5293a5264caea7c804d01d2423a949ceb11d8a3aec9498ec1086653948fd52938ca653da8fdceaf29aa510a6b0cd61028545a624e80e901164702500c8470b8a28047624145801e00440a250ed810607ac8b44c9b8caa326a7e5cec5018a02f4242848b09123afc7618ebd083a10647608fcb0b3e4ef4876855909953f2e20c8c110ab23f2c3c092930c4e4cac62950dd821e4dea86bd0dd0acd21c61e188709b7b05640b0814f1d51268e162829b134636f2854c483215137660b68d7e8e673e943998755890a3afa399c2c9085615ac7d28ebf0caa12c4a6c863089f7126c86d80c905b613ec75a80eb055239d475781610e663ac46ec83451b3e3ada399c3010f31180e75b82571d5d13ee297849b21b6345c68a87331d7a1df429891fb09f6271430187548e673b0402f81630e65083e27382cf01da123c10785c52a21083e3b88775210e1cfc7ef813f000a03fc86b8eb71d72022413290db1d5e031c75982d5041e3ad2a88d1652a1f5394757550d802a005c09f89e70e91542e0268404aa1304fc9d4c0130e914de63ed87d717364ea29b9c0eb018d01c60389507116f05ec75b45fb815202d42408483090a3af47618ec5011a51149b985fb1d6921be437824280ef0b1c1658eb5116e3aca038c14b1a2e34540388ebf1d720d7c1b18dff1f6901c60be814b0902121475e8ec5011a0faca22877d00ee1af42e7807126f1541e0c8950586ae3ae2a81c3eb1f6901de23f808d090612147618ec507d6108403b8d70aa033adc1ad8ea8a9ff00dca7d54fd890a3b12a7dc0d700d153e60c28eb6a9ef3ad41338eb6a9eb037432b84b0a9e70a6c17954f186b63adaa77c3551d6d53b60419190a80f0ea475951ff81da42364238d709cbb14c4608462f8ca6171442382c71aea18bc23f84850916122475f8ec31d7a47fc00381eb1d660b6c72e94071d5a39d4a76806904861c941a2870f211a0eba8ffc3eb1d86194c2e2861d058e08dc3a487790fee17b4a778e75088a3ed47dd93271d82167c99591fea9df1de43fb85ed204e21143df90850f1e0bd41db94ed8ef241dc3fb871d0bda35fc0b68838a9d7194c2e282c729d2020c0088eb319d61d2416d82990ef20a4c3fc85ef0c6153a61638061104235140f281eb05321fb475948e38b8a37e447154e7892a194c2e282c721b63acc6a887790ff218c42f7921ea9cb099475b54cd8ca6171405a82c7092a0fac7e18eb9299a436c7598d510ef21fe431885ef08c553663f787dea99b0fac24a82e7108e08dc68b8d15299a3aac0da81bb037a3ab47548ec309fa14b4a2294d902a2055400e938b0b3e0fcaa6cc0e902f609c2a66c5311d8606fc0dc8ea91d5a02f442381d1235a3adaa36c0f521ab35c475c4df9800600446fc45fb8b82) (q (ReplayFast.packedGroup 6 0xd8c0118eb88153463c7584023815239d423f81450056008c10780c721b60b8c7e58ec51f6a1d52107c07901da083c75f84831d850d8e0548e7522d23ab413b95211d5102a613b90f106c602a41f8d5151afd0d8e03180b508fe05041a282771d5203dc38e8e6320ee04fc27384df1d7e120424285fb1d7a3b141f88eb106c63ae475b887101e9137e015847f01ee02d413b8ea90e3a398c09f84e708423b042768ec309be12f42b344df8e3a41dc23f8023018e1ccc1b1c1450b82354475c90db1d65051613b8ea901ee00ac0a284290846139c26f8ebf088a39d48788363016a02a409f89170bf90d8e01581450846137c75f84451cea110475d803904ee43c4215842909ce3aa407b83631d8606fc09f8fdf0e4601aa1b1c4df1d7e008c1b18eb51b223ae21b1c02b028a108c26f8ebf088a39d413b8ea9004654641b181b71d5a3ae41a8840689bf00ac0a2842304ee3aa401184df1cea43c432380b5036e3ab475c91cd1d6a39d47609517085635fc32b87270fc215dc258464780560514214827709be39d48789517084610ac2738ea901ee13eea8f813e89bf00ac0a284291d82108c27382771d5209fc07b91692a4a3ab40db84fb027e3b143a991070fc246bc75a436380560514211842b0852139c13b8ea904fe03dc1b1813f206a3f7c00193f886c709dc878414584ee3aa413f80f708fe126c24a848f1d863af475f81bf010a545c0a29035048b3fa4754414584ee3aa424d8a011d85050613b8ea904fe03dc0a0847f093612542478ec31d7a3afc0df80852a2e280437f414184ee3aa413f802b003a0d8c210842309ce17040a28ebf028239d48b489a701da3ab403e81b7049a05646b08eb08283091475a951900560d8c21082771d8243c40a08fdf0e4633ca122c1451d7e00ac1b184230842008c4f580f30d96428c5988fca828b00ac1b184230b82108413b8ea904fe545c0a28ec31d8229b473a84df028243c421d8eb50ea23f7c32390650e463ac40338007048929b68b4820f02c63ab226fc02b06c61084760827702823f7c878843b0e4639720a2d51700560d8c21185c10842137c27382771d5209fc07b8d171a2a06fc24186ff010205147558eb102260c121b1c27708560d8c7ef872320aa39d45368eb10c8e3ad48788e5daa3235fa2fec44121e2342475d43f184ee00a468b8d15090a120c7628ec321ca17f41938e5d07e2045a323c0231a2e34544f582d321d21b2c86886471d7d29b682a8e7506c63f7c391875120ca10ac13f904514da3ad405489eaa0ab0d8c3a987e122d211147568ebf1d8246bc75a89eb220e53f2536c42b04fe29b40345045a7fa29b6003823c86c710ac13b8ea90056345c68a8eb9208a029405a81bf036e06ec7618ead1d5645a408981151cea29b4758814108524154708835106c5050613b8ea901ee139c8788140a0ab27ac75a827f0056345c68a84290b8238441218ec50ef219543f090d694db029416f8a6ca08b09dc75480f7027a3fa6a92951a93d71dbc13b8ea904fe03dc01180c70d964dcc06480ef1d7e39d47568161036e04f44f58fdf00061c8ca91806694db008c06382771d5203dc0158d171a2a06fc0db81bb1d863ab475591691cc2044c73a83050852108c273842b21e229b46bf4d05a9ce3ac2323c4811d8a3af42e785fd0c8d172e1298429068a139c8aa427784ee172ca0a8ec48b9709dc2e58c8d9d6a1dbe16a8eb88b9709dc2e587339d62174616f8eb88b9754642e5810d1d5602042e88ec309161ccc73a85c52a3245fca8747338b96545447145d1aa3209fc015801d005217442428489191a3afc75e85c109fa34b4a02950308563aec73a86531cb647ec38e872520ee1c3c3f5824305e617a41a282990b56055475b83850469174613b8eb9018a02f431945cb84ee031405e810d1d56008c05a81bd1d863ae4203cd7106c718cc76242778046172c758827706c63b142038ebd0ba23ab48608eb5299a008c13b80c70ba23ab41a883631d8a430475a8655090a032475c85cb1d62043475580811a0a53a22e8c4071d7a0d8c762802304ee031c064802b1a0a1dbc245848521a217447618ebf1d6a17bc27e8d2d0e664742682c3631d8a172c2e28eb08edf043475581b50b963ac41b18ec50b8a172c758810d1d56020413f802304ee031c064876f1d71101e75c8407029a0ec2203c3631d8a1224225802304ee031c0648eb90b963ac40868eab022209fc01584290b823fa46828ec286c73ae4088810f0056345c68a904506c61a5c1d8814d080d0d8e1b18eb8a08b09dc75c8111021e345c68a8e11273d3fa604081bd0edf434c40f44078b3e535a1b1c363076109de2e58eb1080e09dc75981eb08fe0434755808104fe126c24e8ec31d8a06f43b74407aa2e3fa213bceb904ee3adc1ab905484ef12540868eab0b963ac424e8eb900520a5c75e847f010209fc030873d04ee371470e85ef2042101c295849b1d85101e23f802b003a11641ef8ebb080e10ac2218e7520ae35fa7f4c48f1d7d3236087810d091612247618ebd1fd251122e8c02b08fe118a2e5d4f10222043c0148d171a2a094c182c5cb0ba21a5a13fcc8d060a345c68a827f1d7a17f48228ec48bfb00ac01490e50b9e17f41939374a08b4114182427f860a544c13f5375a6ea535a4d3c02301da269a13fc44b191a) (ReplayFast.packedGroup 6 0xd442a64245848a073e03881cf061607f603882b51d71079e760843b1bb1073e76080a91cea10fc0f384fd1d863b040548e751d6a07f4758831d0ec61f6c0e78ebf090615c4a7a41cf83ce13f47618ec1015239d403880c901e23ab40b681b90ae6073c75b83b31d720d5c86641fd804607f4a78814e83fb3ad40f38071019202f405d80a91cea008c68b8d15029613e427f84fd1d8207f4761825321ca1074762802f091600c432984df06a23ae45c6819083cf008c0ab815100e202a40f383512a0d079e011815702a201c405481e71d6a03bca83423d8a0a2d720f3c0a90942008c0a8807105ce22dc07a40718e6601c424d83f11d8501c639981e71d523ae4038840683cf1d3c2bb8ebf00e2079c1b18eb1058e02a473a802302ae05441a281590ea21c7483b8843047a090c75980070b82022ca228b8f018e3af475d82dd0b963b123a8c74f0aee3afc0548e7503ce54642e88d7f1d7610ac6da474f9d721ccc038874f1d52101e0dd81bf1d563b0c04484068e9f15dc75f807106c63ac40f380a91cea13f47608ec3087615c418e87db29e91cce3998eb30e9e436c75c474f815239d402e81e72a320d8c75882c7092a3af424d8ec3220a1e2c2bb8ebf093a3b1432a82f507661ccc759908b1d711cce2bb8ebf00e2079c1b18eb1058e02a473a951900ba020ca768dc50b8238742e88ebb07c61ccc8af84231d8a03143a783b3166e3ae2399c0a91cea079c1b18eb108560c722e8c039086253ea2bbc5770ba118ce0db8eac8ba33b1475c848f0c6601c60f383631d6202a473a951908fe01c48788eb921b63acc2e88ebf0e661d447628fbf1d7600e4032871d20ee17146a845d18ba23b0c75c848509023b1475e808d1ae11d463998ec509123af467d847f03ce0d8c7589519015239d40388eb921b63acc2e08fcb1aa21df483b871d0bf91cce2e88ec3211a3ae2038c0a91cea079c1b18eb10046345c68a8071029e05441a284f909fa3b0476184830916121c75f8ec51d7a211c1f58cfb087e0b74759884320ee1c749fe8e5b00623aec9b389131f7d01c6011807102ae13f476185d18906122c75f8ec50aef211c2bb43638ba20d8a37fc3e3005d0d8e1b18ebf0c5f123c2fdc847018d0fc63178eb686c7079c1738847018e0fc40548e7503ce546401185cf0936125420f8ec51d863af4127824902ae17ec1b14647858a53ca317d3a70bf706fc75441e783ce3ad22e5c4a1086229c447283df29f6187c38e87c108a915366de8eac89bf10ec2b88da729f5079e68284df1d8a211c0f3876f018d079e42380a91cea03143658ebf0ca215340f58eb30552079c75744df908e1e4a13fc2c91b8902a6a7b94e50b963b1442384df1d7e03b424780c71d5e02a4a8c81e719d60a6c13f45cb908e137c75f80ed0aef123ca0a80c689bf02a426f8ea900463ae475b817d2121137e26f8ec10aee45a475681b7058e018432b9519108e10e48548ec314da01e42e5848521aa3b122e5c2c700c22c822bbd1691d5a06dc16380612a32021405780111d7a0fac24a8ec10872058ca7a87db26f2421456844dfa2d23ab42bd8ec087e33ad432b9519093a12547628ebd07e207c40fc8eaf13e63aca1f8c4951d7a126c761849d1d8a5464011825307e254441b1c43d06c50fc60df950086c7017404282c908fe326c85890f500620f8c7ee4355a9ce3b0421d849b1a2e345475a8363085213f47fd8ea921e2397438e8e630ba2172c755808906aa031a1b1c3e31d7600e41f58ebd1d8210ec32b88e486ab008c75a8eb706aa05643b990f086ab3ae405e82571d5e03241aa8c0313463aca18ec2c72a32008c70e90851afe41140ac8ddb21e109de2cc85bc841f184c1604077908e110475d8e7500ba3ac403b820f1d7a09dc76281451d6a396c38e8eb9108e051475a9519091e0b8c9e780c71f4a3ab425f831d1d8635ec20c91d0863b06e48824277841e3af47588e75108e10ac24784a1091209dc06386cb01920d4413888e31d5a06e40db81b51d723b0c7548eab06ae4e4213bc489017a18cc75c420f9d6239d42208ebb041e3b1413b8c8d1d62171473a8e5b0e3a41dc6a8827f9d660b6c75c427788823aec01c88470856123c06386cb01923ad490f80690bde1c743e6862f1d71083e42384411d7639d424781451d6a396c38e9077282a031c25f921f0c023acc6a885c10c95051607990a2827f211c09f82d7063904fe7568e751d6a505423f80c7027e3ac40a28fad0b9e192a0a2d415026611fc68b8d150ace173c7fd82530c963b040c484bf247e144209fd41510160d1409f4141892e14c4230413f87623ae2011ceb9028a008c758824d21a60502011c20f1cea05142e08141068a09dc75480231d723adc05281b7026e3ab41e283a91d66354483b871d07e1008e0a08eb904fe05142e0802306c60d1475b813f1b3e3ad209fc2771d523adc75c820f1cea008c0a285c104fe03dc015951909be12742bb83c51d5a05849ef8fdf027e139c210842b1bf23f022bbc14504fe008c2e081411d720d8c57044dfaa32008c75c94eb1d890d8e16a82db1d6a3acca8c94ec841f3ae40548145004609dc75491691d5a06dc10789a71d7e545c2e08d171a2a3adc13382651d6a3abc8bf94eb01023b1475585cd0b923ff2107c5c105aa093416d8eb51d623acca8c90ec8047)))) (q (q (ReplayFast.packedGroup 6 0x4a7c8dc873724553586249839d1f663f9407889b69abb182c30282dd0c95346668c8509266134664a3850d1755345ea43866e9a2b03bc0f14d05846e3fb2679cf231e120584748470185be094a0f5c1eb0e0132ee19d86890d993296388818699371e841a54c8d8256413a13bc61104ed322618d881c98ff00fc1fb944d012524be8098839106215bc4974c3b8a26404a613cf2f2025079e0f385d286bb0bf437c813e81eb03d436e8c3b205a0e7c17183b106ee321207ac2e301ea0ec21a9cbb707ea2fda07acc3b05c6309c816839f0366041c84b8089093e14bc1ae85670df631fc37486bd01ea1a5c1a98c8586160f6a1aec2e3184e40b41cf81b3020e271461d90970112127c6428d7b1c86452c1ae8353083a3b5c024805504dd321617186f925e6238c37483530c9a03d48a54c7f893e35ec3a8939e81eb46d472180490cb6197407a4c5f836e072a61dc2e31ae20224613d45307592f5e0b48d1897ab05a486f4bd18d260c9c192913f22f52e3637894e2966f37fc2104b31825e049c8da4b218c424b42570cb01038e2baa568c48d08c129c624385730aad29b621a940120fe364a500c0fb0e8527ce24390e693d706bc02781ac8beb015402881b08217042c903431d8bea447c1c8422f9fb608bc18e44259bfe10923a8c6f711c5052e35d824f20524d4c0a586950d1e1a043498501056a126c20e80c727160b54037875104d1269e24c915893472dd465b407180e22f5c4d185e50bbe32ea4d1cbd7198e16ac5eb93149343185c6db4917870a4d42489cfdb0b75239630b82252405238e3699082916f4f5c9318fdb227e4a52438d237200a4802421c6f90c2e0c1c33747cd8c7236323b9c3a126d60d023b7c59725650dc61cd940d00aa0dc21bac31f06ea04b419f4755863e0dd481b4753874a06b23a8c055009606323a7c5b90dce372a399c31f06ea4d5a319c3a1044651a2283c5070c66144c60c4703811a125c06346ff8dbe1b9c1e946338a0e308a301c54518fd17f662f85491909172e64492d5194915de2bb895e8b7b3a6c2de8eeb02d63a1a2dec16502be39f22bbd1d712a9153637d839f201d13fe18383d289bf01fc162829d1a89101e30b84c685970b2ca7643f19e1e3a321ecc1930a72112c91a43a987420c8c0939066863b18642de41fd83fa2fec3448687063a0ea45f68c33161a0c6c13f895507b20fc4806883d203e1eac85290ad14a20cb40c9820523724a121f8c31b0d3e1a1c2a184ed0a6a0d340c98e3f0f450f668098839104e150c3d593f10a690ea635d8c18863b07f45fd86bb063a1e8c413883d075230621e0c0d91a890ea634f86c70d123e744aa90a514a20c5c1b1c34d09da403218ec1fd17f61aec18e43599f2a42b414083d9032d0d5607f8702863b407c60c831d184e30ec2688b0d0d3e1a2418d827f221a25542d690bf214a294218ecc190f561a1c586827f12aa0c7452893f303260d468f68534863b1a24852427f863604e42869118848b48ec1da41fd8d7a2aba0fcc01d024e27b20f3c6930d0a0d9a0e7c619044e460a0a1c0d904fd04fe1cf83d6827b0f8c9e940ab85ae197c18940a981b636e203bc39b06e101c65e890f717aa2f9a018c0531e59008e321864b0932182a007c00f1d62539c011400f9d6e003c75c82cf1d8a0b1c75a8871001e073c75480a91cea00c4756816100e2032403b8eaf1aba1c7483b8e631d7202cc05f8d171a2a0d141ac8353028652fc27385c1259101de00782c704c23ad2018c07101de008e75a800f1d720b1475982c91d8a0b1c75894ef1f51003e038800f0062008c1a884851d8a3adca628eb88047003c05480ab00e203d40118ebd1d5a073c7548e75027a3ac409f871d1cc641dc03b877d2102139c2e093a91019008e0e78ea9015212242438022827f3ab409e8eb1039e3aa40548e7502c202ac03880f500620324032831d0bfa001475d8fbf2366170427393df1fbe203209ec603039e3aa40548e7502c202ac75a803100e2032405e8d5d027a3acc4d18eb8827b1c9438780ab1d6a00c403880c91f523b14a1783b3219a3ae2055c031001e01c405e90d11d8a3adc4388eb88063003c1a295131d6202d40e78ea900e203240548e7521e22682011cec5027e3b0a007c245039e3aa4011863300463ae40fe8eb1001e0d740388351039e3aa40df8ec303763aac0548e751a2e34541aa8e610609003e0388eb903fa3ac400781e71d6a032405e80a91cea00c475989a30c0500c60eb83a880473ae40fe8eb1001e01c406480a91cea01747128031007200dc0118eba801f073c7548071019202f40548e751a2e345404180ab0006003c759806503f21c743f691d91cc6184c09e91f107822b820fec1cf015239d48788eb9039e3aa40548e7503fa0ecc1b18723080e1d9475681b71bc90d8e03880c9015239d403283f100060d8a203c3c51d6d0fc603881cf1d5206dc7568351019202a473a95231afd0d8e1b18eb5039e3aa403880c9017e02a473a805d0ff6371471291930e3a421400384e71afe1d2421585c1084d0d8e75c81cf1d5201c406480a91cea03bc75681b713423adc1a283c303ce020ca0341e7839e3aa403880ef1d5a06dc0798ebf019202a473a805d0ff61c740f340239d5e07c403880bb00461bfa18ec0a91cea00e403880c9015239d401185d100ca) (ReplayFast.packedGroup 6 0x3e847e8911b104e20c424587ab0f7e3e541c983b5058a20aa0e2c6f7275e50bc5a2856b063622ec45c8bb5128e16440e28b9f1fea058c92c4b9f84fe1bdc2b5831b0d4e150c2c381c1173e4bf480387a90a7a122c40c9440838b09fc18d86a71f3240ac7d08fd126e2209c2458629038a4e8496f542f8746075409581ad032642b43d888450f4e409aa0ac27b23c5504609c854f1fe943c68788d369057036441554098df6076c09f51358df644d2a03c5591ff94fe6a578bb8a7ef0c6c3508fa11f3243cc4138825106240ac0dc87ab0f361efc2458f9506960ed406c82caa74f3e541da93e905da2012893c83d21113dd61bf8fe91eea088c17f93a7025e09cc36f902900f9390e0ed91271c863ff29fac61d23554f965db8b4524fe26d231fc63f0c82031a9efc6571f114f7631f84951c9907fe0ff8294a5e703c497953d78712358253cc2f714f14f4e05e82e100fa09b29e2c7570c192c064e2945295fb2bf45804a45968614fc5a54a41948a14fc52053c382ae06329dfc26f04d603ac03e4dc585ae37124eecfd91f9e27740634279861609e29d7c69d0746238a9d4c35702a93bce34e831f166d2c167798b04a74f0dfc1cd82ff04464e9a5c6c61717194e9e7ba827302fe0f6a9d2cb9f0a7a2eb29cac4e1282200ba9c8c21b25de1694271538f871209f29b6c6130dd14c3e097936ca4671bdc919425184a24c3a874c0f321d14df60828150a1bb43740a8537b8df63fda206c6f9081934a637d839f1a514de62a18ffca6eb0c649d05371826e446a9b7c6130c0d4d5e83b871d27f94d3611f8adf08c14cf618b86ad240220f441f92fb203e1e941a3834ca66308ac8dc5315a77e3e5296dc61908d14ae61d2861924114ace0dc81caa54f07540c752a3845609a294ac05725714a4e302860b05ba514283fc2db20fd2bf629f8afc994b42f46524115822a27b2942d2a31ff21a142dd52658c2a1bc483847ff8ffe2732924c02b21723014a34480788de201a7b7c6510cae3dba5f2d1d905712f4e5e98cc317ca336291dc089018d48b636e8582a4571b7437283daa4471254a37877ca43b110c907c04d1a0514b6296849727492afe3528abe935b120423784ad135a0252903c617193d1abe35793c48aef141c2bb52038dbe162a271c6d50d2e138627184e0a3f707543a944e189c200ba8f6c4850caa12c21e4c0ef07920c4a8f3c59923af439c6ae51c39f36315a8e0d403267a452a2d3c6130b4e0a2c30344fb82ca13ea74ad4db1d293dd61d08f74a3671e6482c8366a35f12649fa51ab9fa64c9a8c9c08b238523ce04088f2a31f13b475b517fa4ca32b25e1c5470a8a2f0a7d0cf991f4248028bdc04928f545de3078666a03340641d551698b4a117c3064f91924e2aac2868ab89ed73e443298f6aa2bf335c66e85d5199545564ff8a090baa27da8a5c03501a6059c032513381e6132a88fc6df2635369e6dc8da68b7f18642df859d227d42e61b990b8a23348748cb51078d121a4c2e951058516080a64dcc9b076d1ea63d490ac9ddb1b842c1858b0a863bb287bc6e10f6e20f41db90d3204d3bb60e092589cff39fc0b28eec9cef058c73b50f58dc250fa2dfc5bf0b6d43c613a947e822f1a4c348814d022d43b65a485e516ed439e3208e4c8b7f3f6c11885bea1af0204295848725bd435610c8225005d434e0e087a6a1a32c4c2ed8b10940b409c50293f2a19b136c28050afa41e4fca7e8cfd1202542a630e90a385ce199a84bd0ad140a4032848cb87126e3322846cc0304a60b848d45083a7ee409a6dec559245a36f283fc6890d021a3c34a93e493cf42b41c88eb713ce3542834c10f02ad419e34986890d1e1a540ff91d928c2174a832c46f150d2afe35386a1157d415e5ba8ca69d7306d475c4937838e24da536c03914d93b1e0db8ec6a0ab1aac924504f819e513a822c0d51afd32862428ca0a06f183c9114ec180523b02814c39f23cd3afe3488ebea01f11ac9bd5005887a53fa212c67d08493ff637d94b29ff7173c94940ab81e602aa7f4c385299d3f2e369944a9f835244a564e8581963a12364c3070d913ea601994629e5f05e4a234f2d82be5022119c6c30465366e3088d9a9e33183ca334c118da6127436a8c1122e602e2787c6bf23553c161d1936e926b03e449a4eeba04e4d3276bc32726f93b1630793709d8718ec9ee4ec1803a4e3a75fc4e1254d068637081a0938700744e14e8f82be3a3a68cc69d27292f1e36a914a84671a8411949b99a3226e25e2c61924552ef65de8bc70a922f1275ec6050c1612748e04ebb9e0a09c275cc0cd03953ade0dd94569d6b060c4654eb3874a4eba758c1f30fd90f2e223931f044e100a1dfc3bf07961ba2757c2dd0c023ee24fdc16313f53ab606790690121109634286930d1610926eac3e31ba924de1db893718753aae3d2834a9d5304e478c4d61a7ce35844214e9b8d3644ca746c38d0fa53a1e5c784489cfb0e9483c4e758de61b32730c31b2249397635583b522d61bba721c6fb073e42bc2a64e3f82324b6a712c80f106937e641a82c09bcb0e343684ddb8d3645da6ecc6171fc5372e9f488051f293716170827089ff0e7437c84fe9b7b517426385829b7336e4669862519b136e63108623199d369e66b8cdd0c3e336a22ed3c308ba031a6cfc59f0b460a5a6c6c617044e)) (q (ReplayFast.packedGroup 6 0x390461841ed8fca1a940f68543107107b608e806f049e107c993867d0d2226f420e86bd108e14040a681c903da0d5c7cb901104d507b608e884700de093c20f83310392404c41887bf104e407c3c285c1068a253c7a68f6910723e8c80583b700c20b3c0f6824101b2122c0dc8ceb210a0b2c40f9157237e23ea4a7d01310621efc413901f0f0a3d347b488391f460edc03082cf03da090406c848b037233ac84282cb103e455c8df884e8fcb18747d186a589e2050a2a4c059253113c620c806e8663093c1bd92a526a61f947f39106856b288c2f28a288237093c35e82b480df253c08e854900de4ca408e8549129e01bc5a8811b049e0cc41ddc5430e36187424d8a448663404c41283310d7a0eec2e984f10d221df429990ec8777047437b88470c7618f403acfab1fb101be4a786c3077626e408e85490236253c362824f0d7a211c1bd938702861a9442287bf076a0b9c43c806f00ea46d48f485d308361e9e31e80c68d4b1bdc37686ef0c3a150c2e985830b4234b21ddc11d0a92046c37b87a70c7612e4334849b05ce16240e083bb0d421a9461247a7823a152408d894f0dee211c522861d0c7a3f3c3d3894f02851e9e3d3871a948b093c35e89bd220e174c33e8b36848b1efc1224a2b8606481a4b2cc250a1a25824a7c11d0a92046c42388cf89764a1c20b88019f9e41322a4c24f0d7a211c1bb830d1ac21f9c43c804b0a921f9451594c7262608d23f2c377061a21e43f3804b049e1af44239387251201d48da83a7285915260258377049e1af4209807b248e28ac11a42b5863e0dcc15a44f594861794529411b823613d49248a5089eb046c27a9249149913d653b811b24922972198cb710bca2d1a08dc11b16ba0cc408d8a7716c10cc608d935e848714fc5ad411b8236090c19884f518ca17945df44f597fa17945d5433194ee30cc2f28bae8487046c0a1cbbb0bca311a08dca450d8615dc1218a45023a093c4a786a1202620c43df811b06ae3e8c1db83b50c3a07041738669088a09b410283311d124b8c4aa411b8286046c60c893712a1046e80988250fca3e7c35084f5119a2c344aa88cf023513d612790550a9218748839481026613d20a1c14318ca24dc4b241438b820474327842b0bd220048399013104a3e7c53b8b1f215e3f449fd81432805253e5228c3d184a465441887bf201614fc4a74783840a1e0a121ca450d8615dc2098a450656090c08e4a459e4a38d45b185e514892d465a885e517153c9608e86c327d6140c7924a2b80520c949d142b586ce0ad45159316a5130dec12786bd108e247c883849d0c7a031c0e4807510f13c96792837b049e1af49c388471f2e01bc8da85d31fcf18f41d64f2586f63dca71ad3eb0239090e12786bd0b82193c1a288471c6a3d1c71992891f2e01cc9b3836b21ba3cbc2d18f2514563d9413580d9058e08d412182991fcd4d0e3c782f29f2f093c43c826f05ce08147cb5289849e1af49a19288a7d70dec03d92a910f20c3c4239379882e031a08ed3f10b5a04749f5414b86f6052a08ec4190239409661c853f17ed047608e93f10b5b1784a4641438a9e409a08ec11d06ee390c9fc411da7e204742f08c20823b4de408e93f12492178452c411d823a4fc208dc50d02363f4208ec5e1266a17845b485e1023a3f4462c411d8bc2237446d895d18b22c4c08dc1c3232a20c43df88251f3e209c80f86a5204a42fc81383b50b5a047408d82070aa61bb40a184d30e094de69fc937927d74fc42f294ae8b5b42fc2d693eaa7f34fc49fc85e1184229dc61c54418c3a3e8a9fcd3f10bc231629f8cc4327f2179ca57841927e12e3e1bd8847270e37fc0174b4b908e077c5a58fa51fe216146e0840f171d2d2e1d382f9169550fe2868956a85f1a442e941e78d7a0b5416b81e6a70f0c9c9c34d259a4a42fa9f8d3f118864fe62ed8c3ea7e3310ca4b938f16c6525c2f393f112ae311c60d850d26e14fc61bd8bb11c864de29c7c3771c854de61bd81d5049e1af4423841300f60644094936726f2247a924c6bd228e0e8c18f8847217249241b99469049e30141b5841d02a1301e29f8c0697fb14fc5fe4f979f2e0ed29bcc07b145621e29b8d01310621efc7d1928d8ca60ed292fd1b509c5491e18f8077242204141b5522f9dae4e8a1bac22906e92f265e485e7195548962a485050e354846977940c8217042c92f4c8589ba491a0f0c1e119092f2e9088bcaa19b0e247215083871244d2815c15b10c1401e102887091770c8c45d4e3d838a2ee242dc30d10b619a2714c63520bd2e7e1cd922e9697077c9c74b498ab243324d0c6f70b0d0bf611b861d264d071694b81c527f223b454e8bbb15fe50dc35381db0df22d244dc8ffd0b16150c2ae84c10dde0d7417e883d1ae2199c3d593f113412d269bc902a917707540d9918d0e2238f21c9cbbd0a8e153c5df41c5953a1a9c5dd8aff038a0e4c9468b4b20561b1c53b85430a8e209c5a38b490f564fc484d4393975e24dc53b8393175622ec2bc9258917304ac45c48bb8a8615cc2a387a9244a2eb245cc3850315071657f93f907562a745dd8bb1038a2d12415c55916bd07160e286f70ad60c6c521882b02b207542c385431fea45bc92c908325a6036410688609057290c1c789471c4e38a48c689b50416490443381630e250e4e18d8f992056) (q (ReplayFast.packedGroup 6 0x18741f18c6526ce47a49c58e151dae138c221811106ee08cc7408fa3038243ec5b6423382b214349818c1682f3051c0ac81290bb62ebc0bc823310021b1c4128f9f18924224627418f84f60e5c78b85f682f3051c0ac81290bce0cac5d78af500de1a6c36186bd0b2e093c93a8315182243148f489b9093a437401083e3241645cc03e85b7241a3a0426386df03c6160c1dd8bba828f04a42f385db175e01bc42381790b3218440c7895917660dec03d8bf30a7e30d40a3827104963e94561418fa37208b430892630b32366c369869b108e1af412783e326ce2e3c271858c82f304a42f385db175e01bc0bc8233189225646278bb3031e089c5fe82e705fe2d941e3d16d2111063e09485db02f225642f38bb300f60dec6278c490c422ebc57a864300de27441e3840117e614fc61a8b4b16ca0bb47b381470b6a0ac41378f331dbe133414f8f56828f01ec1bd8847116e051c0c7905b208d0f1e2ed89590bce2ecc03d837b00de16ac7be8e9d007201ac38f8a070ed60f741fd41798bce2ebc57a806f108e49d418a90c5128e1274063917305ae05e494b4315a4ea1af4127849d22e63044423927d123e2d42094cbaf15ea01bc09491b9040a0c5462c8c210a1a309c589431580de04a43088af5108e0c54625895d0bbe0dec5db88b700f6051c9539024862b01bc6cd91b9045a184493186d315ea1a6c42386bd049e0f8c9b38b8f12b904a657a831502522ebc62c8c5123e630842868fa2862b04a40ac8baf15ea01bc34d88470b2e093c93a8c11093a19241e3831524fa152461087831f3904a657a8fe70c8601bc4238e3518963164628895d23e6177c1bd8bb700f62fdc0ea8b5b032222dc09486df0c32447c2c3809f0a863b7c23a86eaa0171b9c45b4ff38df63eba7f3caf500de211c93a90c5093a031c8b982d71fce25740bcd2750d7a093c24e8597108e0dec48f938704d60d9443c927d19d605e41f185b7098e480a7f3c06f24ea18745d78af5187231649128c209f5b0dcc18f94de9d8708aca344d298c86296462c8c5123e60dcc18f863313a646cc589827b1ead2efe17f8d28975f3eb42ed8ec300de2efc57a8baf1fc73c949284fd18c323f8a7d6cec300de2efc57a8f9797ee14f46168f25a43e3902772ce4118593b0e57a806f175e38d4744c5db249938d657a90249ac330e4289895c977f1afc34d88470da6166430891b91b362efca3b926319d6502c1f39292975f1a6c4238597049e49d420c841d1822107c9ad8baf18ca33ac30885490c9133ae116821d005d152616b92a10a924f4a632c84717a3460c931822d005d2ebe127841f24ea211c1bd9353286245cc11691b896a3165c35e869b0ba6105c1e3c6bd22e64374a4043bd877a0f1a57ac06f0c2a2ebc5a88c9f061e12ec91988470dee2bd463287cd16731bdc5e88b3898cb0c3c9bc4c3d874641425e8c49f0b052ebe5a8806f0c2a211c45b802b175e47745e84bfd80f60dec1394baf97fa2ebc0378c3d237251149cc4c3d80de2d444238615183322dc0158bd097fb01bc5a88615108e22dc0158bbf17a33b045f64bbf8d361b4c2cc935a975f2d440378615108e22dc00e926317a21a6c35e859709c62fb2561c8471d0e02fc56146378c6e4562585cb0b0a0a2c325adc12326d108f611e8b6096a31b6c03743c38df20f0c9348fa289ff45e442393e7108652e427f440d861a10325a3d4b903111f9603c8e868d4b1bdc181918d0c2e0e9436986d50cde37c49a5411da02620c43df88270f56309c8f583b480df04745a3806f16a21f9499c86a5166e311c08e8b4700de211c61f8b5b1882183c64f9233061e1f325adc6251f452cdea1f8c1a8fcb04745a38b5109761bdc03785d726721a943f28c4f10023f4481e88389003307428689588fcb01bc2eb87e516c91a9699c84bb14561bdc423904d286a160c2ac855d1a2e20040e486d90dce183c1258669166e4e7c4e28b5b0d4a0dcc9cb4b5ba576450c4f64b5196a22d6c2ef8bb096b701bc61f8b518bca01bc2eb8bb2968f2d1c6198b4700de175c61a4b47a59601bc2eb949a966f3fcc9ad4ac3a88a3af24a7c01d1b9101d625d85830aba01d23f2c11d00de1f944a7830d074e1be4561866f0c1e115a561c84706ee0c3437c94b9073e0f6a4a7c11d06ee0e7c7d947e5823a0ddc4a783a7061a1f943344a4583a60f6a514d17f1905253e1bb894e937b27ac6e49452929f0474186881f8df21bfc33347e58df2211c365848f0cce031c37392f28f4f046c1b546a59916206c22444f1908e1e9c9f34331a5ea30ca120c6e71dc9046e18f835702a2041419e40758dee211c7d680c721b219a2037c6bd023a211c127806f083a0cc403a8377061a491c6b0826b10f2012c9b3836706d60e9c27c8419083e031ca63902f24562b0a03ac06f023a13c408d807509e9046e198811a80eb0474037833109e2090435e824f11b2107420f84631c8201d42c685152749163699b8952859741ac1db424180ea13c408e806f066246f203ac4f100ea07b65a285e516c501d60f680750482047403784f12026209c35e824f0d42107c993858d083a236441c84631c820b2c2f28aff26ea2eb2165cb0f26ea30a2120c11d00de093c20f841d0d7a2364231824080eb04740f6806f083a187431d863d05961c6c2a186f7108e01d2165cec30483) (ReplayFast.packedGroup 6 0x31a3c1c22b122d1d3e0d98ca5035917de64b854518e516364d58b8523322bca284ca91158e2b5c49b892a89eb1a9c36388250f364a3c11b921716b2081408c826d0e2237b2096c6a10dd9047608e81cf025a01bc3a78a9d176a26d45db84f5168a0bb4a6e8afe89eb1d3c2fb812d0e9e01bc54e8a4309ea081491b901f0f6e4f943a78a4300de2a7427a8205246e1e5c7299217073e142437d81db1c863fdc1c48e2489eb1d3c0378a9d025a2edc3538bb5023a4a848c186df09ea2eec2c693e489eb3fac94b8e4309ea0e24645474f823a04b42f3874f045601bc55b8c5113a6245c4ae85150f051d3e09685e718a2274c0378ab711ba236c52c874f16d240942b588bb040a48dc90b901f0a2a1edc62c8d2b25a621c41db82eb05d206e43138ce49177047409685e700de2adc62890252542460c45d851512ba04f428748bb93a61e0e3758b128e9f04b42f38a5900de2adc353811d0e9e081491b879f106222ec3c192169177418c61c474f94b22adc18b86a72542460c36f90250e9e1e0e28a8e43071225723a7d023023213d22fbd2970b6f0dfc721458da2d64222287c6e703aa4c8488f45098d863bec4da9199160913d67fb931f1bd9050e3cb879b1fd904b636d811d80de1b0c08e94b71c790476037812d023a0ad42f28509183504762c6811d0c2e04b40378ab10286306c1818fa114ee18744fa8c32823b16342e0811d0e9e1e0c27a43c3870a1a7485283a302561a3c45d411d823a01bc4cc811d00de17dc5cf413f87563dca08ec58d027e01bc08e83c309eb33142db89f8878701bc09f858d023a170427a411d823a2b5a09fc58d025a50dc0a1806f1562255c60d827f161d04b609f83a5078604b403786c30b1a38f42f3855f0a1e310a096c3c3027e0e940968a37044616345ec85e71992185c5194a3780de1b0c71e858d078604fc03785e7146e2b4c1118f99104a1e6c0378ad30d421704595831b1f460d2c30e8237220e30349fb8b86946f04b41e1813f074a185c1118a33860640fc160916323b209b24fac6f70ccd04b609f83a50786211c111838506860cec096841d26d516d67cc88310f7e3e8424590f3076a06e41e0450f8d3a088c1c2903f20ce0cea1e1c143078616d41e1813f00de1b0c2c689f50e9e404c413901f104a1e6c4ab8a530a1e07b4800939b02b643ca287d44127cd0f0e0a1813f00de1b0c1e1858d0a1e27d6a5a8e3c8a1f163430b83031762211c2878c330dee199c337863b0c7a3eaa43dc84727ad0f0e0ac813f0532139c03786c30b1a0f0c3a79013104e2094418901f1f3e1e6c3df89f51c7a179c43d8b8693eb163409f874f202620c43df88250f363e7c413901f02b20a64273864f13ea21ee8068fa1091643cc1da81b901b20b24179878f173628cc43e887b1a8928ce8008f07273527d609f858d07862d8a3a7c06f15610f0e1d2806f0d860e2417f83c3226a38f45e485e7180d0f0e30b884727ce210c27f83070df218f41e193cf07ad04fe09f81428b6f1bac597413f8b6e16d42db813f0b1a1704037874f0f0626661bf8b9f061a247e1d88897817a093498b478380de13d4558474f80de1b0c0e285e717a62b4c4fa8b2b0dd709ec44945b780de1b0c09f81c50bce17941c285b70866310c2fb84031ee116de03786c3027e07142f385e50b6e310c2fbc3ab07364c4c6f183b1018a18f442d45b7870a3dca27ac06f0d8607142f28b0f27ee07b209fc143027e13d42dac58d0abe2ec227ac4f500de163480988250f3620e42a18fa30c3a1aec558928f062e08dc88d85d302663f4a09fc13f00de1b0c2db85b51c7916de03783aa8b6b179c2c694371885163603786c30bca071209fc06f0d8604fc71e42b58d86071209fc2b50b8217942af813f09ea01bc2738ab1062e404c412879b104e407c0378fa31072446c2fb834721e607b22afc51512ad04fe2f285e718861be41869409027e5104334885b091a157c5f642b580de1b0c15a8e3d0d761794219843f0a1e30cc2018bf11ee23a7c0be853d169230a215ac06f0d8638f427385e502b217040379013104e209480f87ab0f3616dc2c68fa3107204742fb85b5056917de90b928f062e48548b2911b0eea06fc7ef8f06823b2a145488a19023a26622c6c3890b1916de2f385e500de1b0c5e98ad313ea466459545b5a7ee28e22c6c84728760c3487a82410a93520c13e417982f2027c0d94401946e14fc51943fb9666177c58143dd98c60dba1ddc3a51bb50dd638881b2862b02fc1894233936a177c4e8417980a201540d9414783a206ca094c59707c649ba088ce89204901be57a806f175e04440948147237208ac52c8a5d149a176c2868a5500de510493a414782222ebc57a806f028e176c2f38fad14aa0c54521414782222bd40378a5906e60c7c1159423284234a2094c11100de04a48dc822b028e176c52a892106f6366c30885990da61a6c35e824f1dae0f8c632414780de04a48dc822b15ea044452c412982222bd4037812902f2176c52a814712b105e652c895d028f0dd41bd88470456225c3a781251fb504a60888baf15ea01bc35e9275062a304424e8ef314b2179c5214111975e2bd403781290bb6051c0ac8179237208140888801189e309c868411180de05e48dc822d040a184493185991b361b4c0a38baf0d36211c35e824f24ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x106450f416f82de01bc423811d143e13c432181710d860e3c6288c5923e60eac7bb41718d361bec1cf81db1ffa3fdc7218559097a3e9417c9409032a0ef46ed8db7138a0074083809f1bd905be03784f1264a16ac08e842b108e0e8c115899b257a0d0408c812712263f6c89f9477145a170412485e90832080c3fb882b04ea1c9c3638827105e1e1438b8ab712ba30844e9813902e205bc0698fa900d200dc1524a2d89e2287c6288bf71896316491a853d08963b9250fc06f09e24c9441586c7104a1e6c55b895d18423984589499b8d260c84191913f2581248e09c939a855f0abc85b48cf98de175c63a48bb8b2e211c1c2876f2582508c1ff936a90f71bec4cd476f845a1dba33bc3170c420f1c900887105ce20fc102826d0f4a3412274c87b09da13a433b487ba21a13ac7fa482ba66a308240fcaaf0a26249a3cfc06f15a6175c56c439d873a0bfc8414737862e2a22364ca7b12462984516827f143d1a8e0378ab70bc22ac22b6c5af288513c603a86a3108615b427883a50c2e047403783031456088c2fe903f0cd2091439b82750c3a4a2c363882710621eac40487bf1f46207c36485d725a23342364cb2f08d22e2a2b6c075023a15b425b863b242515b603a86a309e20e9430b811d108e0c0c111928723fe15b2351c4f100ea0e9408e86170606088c222856c89e301d41d2811d00de1b0c2fe86a309e212fc03c92e50b1a456a351c3030c2e073c11391df178a233c6018843088e09b2278c0750bfa04745158303074a185c03786c309e2210c334861d0d92233c10287371f461a8c53a85d714dd1cdea5094291fe11b2603a830309e219a44239287117513c603a811d145601bc25b879f27ce21ec27894a125161cdc36386c9104e081480f935514a2309c17244f18f3e047425b84f100e91e7e03a85fd023a28ac18183a50c2e01bc36188471056233c1028219243e1e7c9268bed146648dc2eb84e10f2e4b2c2998f9f262232b23cfca550bae294a351c06f152623943cf88310d8e1a9c3518ace91cb42fc91b8a84919f51cc60182b89057047420c811d00ea28ac25b8847018e159c31e824d0dd62fb2362c52b238117f61d2809d11c916362248413081515b65f2826c87731fac2f44245908e15b203ac2450c2a01d408e83b909762ce4919456d84563c122a3c5fd0a8e319a1dcc2450c2a04744238c18848b01d42b68075023a28dc36284bb0dee233c1228583209a07042a1806f0d863bac41e88450f561efc1dc882b0bae0edc2c6482b876e2d921dccf91076e20aa122c6c5023a12ec46786f7048a404c7d18839104e20c430e85430f561efc334858905ce07041dc8232848b01d403790131f4620c430e82451529233e37b8ff68d8b28dc03780752516528446786c520263e8c412879b154230fc2e2862527d22ca2550c0751527175c92646c580de142436285d7125e2a4a467c075146e5284037864f023a0c34467837f173e0b7c82c83b10e220b0c1718669088e3b4476e8f651ef600fc75646c580de1b12528d24d0bae2c3a51bc11d267201d4495d24d0bae525a467c06f2516404c7d1882514664934172879b2451207e0378ad70bae2b72362cac90bae2b1a322d15b25c915b662785d7188d0b7e186827304e2191417082df103d141e30a869b23090b969578a5080eb047442388cf00ea047403786c305ca10642bb807b214a0e14095832327850b9608e80750ada1b140378bfb14661064361823d0a0e0b943ff456d8d8624aa172c56d161630dc4308a5080eb047403782e509764a1c03a8abf146e1b1c41387ab15332aec548c9d718aa466458b494595322dcc57d8e61128928de172811d09764a1c37b88471072150c20b8fd880eb1bdc423904d00ea18ec7e742e597f601bc17283ab023a211c3508bed202620947cf90270a861bb430e86eb049a40747b9825b0cd128ce9788aae926f2664114821b126d0b9608e806f073e23745fd944108320b92375d21f0dd527c61c28c8c93330e8c6fe8343025e4daa49bc3a3261e4dac19e43c588264c3a172c37f286e0c341cf88470cd240742098fb5049a09b49d6880f05ca0f1441a492ba86e245e20c857691bb0c347d983b1049a509c94346eb8a661a1ca17435d817a02fc0eb83b106b908ce11989a88a2b3b647a9423395da46645b341c5a03a19a208ec11d038a237448b41c58a2a08cc03786c3108e1bac0e245158466211c28a86eb8c2a08ac7828f310d264af228ac11d11b50fee1d08617207e088c1818c03058209b4135838522c508ce08e806f0d8608cc49b85151c7a0fec113892b05ce0bfc37585db17c62d3c5f491f524891bae08e83fb0d4e2f745ed86eb169924ae1d286191255145628a8937823a179c2ef8c4b046604741d286170bbe179461f8303044e24ae160809d0b351bae1e38be08a2b01bc3618514846708cc08e891700de1b0c11985158db607121fdc06f153e176c5504233823a01bc2f385df07f61b1428a8a5504662c445598c4b18922564430943716c90fee2ef85e7023a24ac49b83fb13fa1bac666493792561b6c2ef85e5023a27c465c86eb164d24ae2ef811d00de2aca430c27b062e3e5439087ad0f560bac18887a50f6e0a9ca07834d076e15e443049179766176c5db48dd823a236c2ef85e7023a1b6c62548db8bbe179461f48bb8c76) (ReplayFast.packedGroup 6 0xdfc4dc806d20820e6c34e8e430db638f451b86f91b32123c32d885b07b5061e0e9812b030d2bd61d886fe819f06ec06747a7849e1e9a579c97f0bc625ca56ec6ff07b6069c83f82b695b33d1c0b28f0895af536485880cb1db5116e126845b018e294437f445b8c7e0934726845b018d2b26263849319f6030c9e244ab8956315a011c0230c0d2b1e3038609011a1d5a1c1c39b07061bd41ed4ac382fe0d0a1eacf8f087a3a921c0c38125ae19a21c0d4b914a2216a0c3c3810736061c1ea4abf9e523b3c14f8f38955f123c89947a787360c7c35e8367063e1af43d3439387262ef45e18bce830f0cf44208186954b17742f18c3e954312442c34a37946e10f42178e968c0731c464a854f1995078637d81e08b97180c2e54a99984604e455c4a9587061f3a548cb0f04f6273a544c27b13a92a1636585888b9731a465a854f0b95180e96a86030b9529c62b38a51818a0ec2264c0f10991245e6d38916946f3a6421b8f788d9b1ad41c386cc945b1b546ed4a1f927e144c5b04a05840a0a92500c08b010e0afa4f8c53f160d04ee09d834c92cb02ec0608312926b2d4c5b0491f868e4e6a48bc6431f01244e208936a91d74fb49cd48dda272186446e85b885a70b4c12948dd8d264af478248bb8d3a30f21d4d139075216fa3ffc0cb0ffd0f0e8a383c283cf0b4c0f348b781ba47b244bc68120cd073606d81cc84a3168c12843c985aa0f22430c0f11b6121560158ec090830d7c834461f8c3e21021b1c6ab06c520be080943c905b1204475480180563c3a26fc3a51b19033e06784de89e71acc27947ff807e36b23b9c1bd28351dbe01a89348e8706e4538471782d62802054c1b9015107e61d181f88cef2004626459d908e528a0e6c1b9039914ee0b58742844308844cc450fa872054c191903a852f0b0415f82f7052d141607380c689eb104c3b944f1a346174a274d3cd10a90ffe2228896878f3ecc18688dd123d0cfe18f86bd06e6093c1b5869d029a4ba497742b18452015c1a1411b863e1af41b9824f06ce0dac1d1811a847b162c2bb42339ede3daa117c1db1bda041ca2941158db21a5c9a28114831f0c5c892416fa68e4222092c9671cc22c7a08ec06f02de176c0928ab3023a08cc0c7822f083201bc45d81d5024a211c0e7882f024622dc36f911f0b0e12f42a18db703262aec5098a0514fd063e0b785db024a01bc559816f024a08bc08e806f056208f420c81cf15562ad45098aa5132a465429e8827104a2ab43d588091f3e2aec31092790a86063c53f423d823a0494037823c856301bc092816f0bb62acc423806f023a05bc092822f047a51e42cb822b13361064960918320660ffc3738341261e09241018abf157609d43638827105a202438a8ab5154a2654546862120620bb4a0c423d8d8610647c8423380de0494519422f824a13c435141958a76499a092c12502de1784a4b8195024a1a9c0b785e1023a294c620822f00f6433411e422f824a05bc2f085db187e08cc117423d96c619dc6234195832a04940b785e1292d06560ca811d045e0cfc092816f0bc208ce08e8419166d08be0b781250bc231042f0859d188d0656092949502dd049608e822f032a1a9c03786c3039e049417282b1122e056403d84190ffe2c2c1e3823d10c208ca1e3c38903a6361a158c125023a08bc0ca82e5039e1dbc35386c72316485c4138119040a1eac8c186e713da064c158839797ea30da158c2b10a7e27041cb8b06856327341cb8b0c8467307c2828c36824b047411781cf032a211c36181250456266c60684190aee08ca117c4f10222065608e819509d210640e7816f00de211c15881d5105e048c45b86df223e161c25e85431b6e064c1e3822f0f2e3e7c729900d15210f1e52b8a5d24f220f43d590ad14490ac608e819509d210643b781cf0d361a9c0b788470d860ac499784f50a7a305c4b2850f26660bb41e3932c8a1f1b5437d839f03b63fcc7fb94a7097a027c17c824d1b6e37b441a826d0332206a27ac94d0a1a2faa158c11d09d2143c3b781cf242e08148c18233231604646f682b109e916763108fa08a1f04740ca84e9083229344908a5d04fe2892274c16f0bb613a47f1816f0bb6065408e8a55062e01bc0ea8847105e0464091832f116e1e5c36f8f9f0b0e150c6249279189d13a60ca816f0bb629549288f2512b20c5c35388010d8e20943cd9125183908be18b8597065e48dc08c82052542460ca3a850e832b0474115884713360e8c1a08127257a244c12286df032a40cc092816f0d8608bc20c823326664cbc176896522de150c774858284671a9c0b7806f0d8e209c3d5823326e22a62117c6a702de176c5b28c4f18924c044e841958b3a0ea489f822e82df0654278806f156e05bc2788f96867f07544f8416f80de13c419f8717264a04740b78a59062e31446108c430b22287c2748c58943f07549928b59248204644e991db217a47ea38bc16f023a01bc278833f264a211c52c8317105e04648c5832f0f2e3e7c3cd8716905f01ec0ea91db032242f496686e70dc222dc2c5801d22111c5e610836318b10cfe08e816f00de04ac0ea83a3035a42f489e41258456266c1c2833f0676049480541719992175c66a416f82de13c408e8c430bae05c462543bd89164b7a0b7c4f102de40920cac4f1204905be08e816f02e3)) (q (ReplayFast.packedGroup 6 0x25fa1bfc37f15e50f1e572813918f90efe2b48586874f3e1421b8ea08737252471e43839b4e3dda1bfc5e70bca25c21bac6f319750dc626380c5051e2b221b5c0bd04a50ac69de859f1e3218d47a842218a2240647b942018c1e3b1430241d399961884661417182e2176c2f08cbe829b0ac42e5407580ea01b41bf81d3191901d61bf8e4300e901de24a860c80eb0e6c036837f00ea01dc476814d061a3f947d981d714a20f1c4db82df088a19a20a6c06d06fe0e6c03a833d0d1208041918221044601dc476822926d6086c0a683710fda29442098701143a0dac2bb827904e21114119811d18ad0dc61bf8075029a0e6c19e8689040215dc7b9414d87360dfc03a833d044201dc476822902990dae8b4824b938a27b2067d2cb155d01d6110822304360e6c036837f0d3a0dac1bc824b0c9e1be41868fe51f66069c1d387ed033a0dc409388e3099615dc0a8884700ea4074063866908fe126424f853707023d7c78d8f211dc63db402f80ce86e312fc03c885b10f21912125c12706d60de411082290456088c10d837f0d3a132c3d38577108e01bc908824b0fda0e0c8aa837109c2143c1a886431b4e186c0d18f61077e3b4a1b8c5770ac60dc2125c37f0f4e049c1bc83370446086c1258375122d092e125939686eb0a3c1ba450fa2d235ec9ca437586ea1a14011883b04aa1bfa265c12700da0dac4238411242112a689886ae88a301bc95643838da602c66d380b086eb2c1c0b9836886d7114411088ed04364c3c1ba836b066e08a41bf869d17da1b542708351033a09f41c18a710d824544299445b8b4a1832228c22111da086c987841100d90f6e6048c9486eb0884476837518090dc61c08f7e86d723b41108c0500da0c2c17c840f018d0ac6158836b0baa2ffc2fb436b8a8e32742a28c7885630ac42ea8a288563151c659422186fe0e6ca0688f7064208841868b9f04d60f1c380422186e21a741bf839b068623dc34786890d260c84a0688ed056245ec0368079044209ac1b582b923b2116c601438196ea268c82b854519010dae36f8adc84430dc434e837f07360d0c47b868f0d121a4c190940d11da0ac48bd806d0d2a0884135836b0826094c38080c504fa159c0ce853486d70dfc1b8826b0f3201b447b868904020884a0682b100e623b44cd832106460e04129870106d60b8437f8ac687030dfc34e839b068623dc34786890d260c84a0688ed22f60dd6209806c86e301b41bf88f705621a741cd83430d1e1a243498321281a23b48bd841304020dc41108577023a245a1b5c5770c86158c1b5437180da0dfc47b82b10d3a0e6c1a1868f0d121a4c190940d11da45ec20982f905fe0a3c0398201029a15dca22860d1f8a29447b9436b823a369c8af8b751f250ac61bf827300da0dfca0682f911da26642098b0284430dfca06839b00da0d0c47b88ed025e244a0a6c91300db01b40a64187a1f201f4024834280db1a3c36b806d07360dfc606833d04c605fca2d414d86fe01b40c3839b0d3a0884a068371063e1afc12c873306d601f40a680bb1bfe4c32110c06d073608840e9812b1fd20dd2110c8ed126e0084036839b095201f405e830b076209f2036c37f1c8608848a382b106f201b2158c37f044201dc1588127030e1afc1b88381004a009c5829160870308841bf831f030e1afc34e82b100ee24dc98984dd22a6067429c8bec85630884a09822106e20ac405d80c309962c7c94b42b184420c7c0c386bf06fe1a746ff893684430dfc721818706fe088434792c3221601b2110cf7511da0dfc1588221005a0e6c0c3838103a62b0c20e83db045640cc82e8269283e0674846849b243e11421edc18706fe0ac4476839b03a62b0c0eb82f92066031c24d941e870323b41bf82b10442061c1c0827d005a107438092a2870323b41bf82b104420dfc0c3841d05f208ac58142b191da0dfc1cd82b10a1e1be41e9838107b52c7e20489488a1f0ac41bf839b0a1e074c095935104fa0f6c7a7805126160ec2287c37f030e442c1eac5110a1d0ac618688ed05620e6c1bf833d025e049c0c3869d126e32148858070856323b415883d496233a547864aaf963e32a44f790b319590ac619b868906fe0e6c11482010562074c15781b287ab0c341bf8dfd0d120e6c476935104020ac671e8511155e0ac41ea4add8c262b72585c9f70bc62822582c31f2626093c5824b0786ce095413e4b05a7de0d9a581c8f704de0c8412942b185624e1257dcfa90e4a1c3c17a904f1e752b0e3ae93d1029d1ddea04877725ae424a036c51100d92a561a08f25219d25261ea843f086610e475145b78da6167c2db450f8986100c287485b8c1e19ba2dbcfc7190a00ba287c3d51c7912a6a638ac2830f12a41bf8187073601dc1a1833d04c60c8c28783db1e9e055c0c591628a1f074ca6344a986fe061c095812f02fe01f405f830b04fa12a43d384268953061c40b807c830f2a540c3839b06fe0ac468141878736061c76181871b3616dc4dc885b06fe390c28784c307aa04744a48bc1154612a47544187830e1bec2818afa8b6f04ac94e41878b6e061c4dc8afb90b6130c1ea8a37977201bc15a43d587aa10bc21b8ea689532f9c5d384a91799216e36d84030df2061c54a837f137201b442d8a37061a1e9c87f8668946f517c24786bd1de5216e37c8187152a) (q (ReplayFast.packedGroup 6 0xd0a1b8c48f07460dc404f83d103650dc649c805a860b009c369869d06720cd41ba83711a5a0fb420d830524f609b21b8c127025e0cd419c859f0da601d434e86bb0d2e13741bf8249261e02ec1b8437f84da02ac9934375804e0e1c1cd436b988a178c62b434393720e9a19ecefd1d3e059c79341d383a6331a19dc3c712fd0cde4be897f0c42260a169c027070a0e1c03a83371c7a14443ce840305a60dfc2f385e5212232aa19bc027070e0e141ea42d38956172c7c74269a1fe517c3324211a1f2098c108422191b6172a108c4c10cdd0806874858a83ff0474506811d19b62d048cc8ae8830f4ec4189413f823a03040618200819f167c87390fd0c15009e1d181870456088c0678027078607fc287869d0ea24eb411480750756047437b82210da212ec09f821104d20cf44f68323138a257c58882630b0614c4538941d0a2a3d8a134c0270442061c114813f03fe033c36886c100ea1a7410d83ab024e0cdc1348263193e1b6412542af87022c22134c19b049737fc7ee92c88443033c34e80270ea2061c1158223078607fc9d6807510ca0eac08e822083ff033c01381ff09761bdc2c18559221e1a743a8840e83ff01d4067910f030e08ac71e869d004e1d4408e83ab0806172c7b8418780ea0eac067869d004e1d4408e83c30dee0d0c19d86950d1e1a248c68e9b202e07fc0c3822104d2103c826819d07d614e2110c4031c7a26e42fb4187819e009c19d8689202e1a743a8811d0d2a08845f7402780ea009c08e80cf0da20eac09f8382825706dc6724027819e1b44095833d027e061c13481270d8237f411582290d3a009c9c8845a830f09a4095833d024e37f4114822b043604fc0678027030e2fbca4a948e830f15649ca412b827e033c3499131126e00840c38fe902564d440ea82110365061e06786d1027e1a4c89889370042061c125845f06420c8c9ca822b066e0dac0a9807507563be415785470a6e057c78642af827e1a4c89889370042088c19b822b019e08440d9857d0e0d08461578dc90e2208420c3c0cf06ea0dac09f8693226201d41d58187133610720c3c343027e1a4c898893700420c8c1908695019e061c169845b272a117c29c855b033a357436f84a5888a162a22dc29517dd0dae09f8693226224dc0108695019e08841259351027e1a4c898893700420c84489818684970cdc11183230495061e16993bf06d6061a20ec9b91ee50fee4be893b12e6260ca0a891c852b45342f0924e827f033c14a813f1fd204ac0ea874e827f09a414a80cf07f601d420989b9027d103e08e8bee87f71bcc36642018c92080214ac41d04d3211c49b4221a79a2b2472040cf80ea033c110420181160eac485886d114a243c859890c819f033c14a820104d201d41d583fb202e1ad47bb8bfb249a18941cb43fb8402033c14a826914390e0655389c72332303a134d2e5004200ac01680750c1e16943028ac708be09a411183030512104c129826a852b033c100845b052a428481f889707f50a56067820108b600b414a8075023a0eac4328381094a107420744a58a060d4c7ac445b8c1e16941f58604881f314c626862518b50e061a98f5a84d33724134435398a62a2458a4315933247cc8fb40cf840201d41d58add07de0e041a98411081e0c5406782230d9e132a067c02d07c60fbc9608353082201d41008add081e0c541d58295019e0e0413b435387020fbc1f192c100ea0eac94b8353154a310a1a9c4c30bc617646058353195e12947c1438187de0f8c9608add040201d41d58413083a106c2618315023a1f4c71e850309563e2218ac0210056009c016860508b6184c14780bd1b9209a42b3939484ef409410bc5d52499084605e8eba800f08440038216819f033c6214269938a4d649dd81ae840301d41008221926e22bc837420195ba00b41f790e5044208044328a1c84030804111830304d5088601690e500ea0eac56e80b9044209a43e9864284d30fbc56e849d04d2104c6ae86df1f9909a61f7802115ba127403a869d0fa62abc7e28d5d084e1b7c30991230d6e37240c381e31bfe28a4134422187da2b7403a83ab044204743218413083a2b0c1c0422187c608841158276844301d41108fe90fda01ec20983148fdb088409580211fd227b40388027093a107432090bd03a222e2110c02d21ca0fbc0108add093a088411186130fda4efa110c02d21ca0fb4010802b00ea0eac56e80b9093a1a74110841108261b045618aaf1f8a37fc6e48af304d5088601690e507da008403a83ab15ba02e434e93bf00e2088419b8e1095e70cdc9ac4add811a2b261f58936958714cc24fc49f0acd1b3e19d86890d9d2abe05e80bf0c9529c61d58a711ed23b8414e8f588e0f3e1c7c487071dc12a4616b831294e30eac7c38f891dc211bc4e04a29866e06ca18acdc50c960c5475d4a1d823a4ab24e1c6010529268e35686ed1d5620fa4cccc5923ca315247bcc570c42316a41dcee11f123e1c8328ea08fdb104c6ae43818a06158c1c08f8a8b97172c62247a79e6a16bc7c247018c1e0ac436bc63524651abe6638ccb232e32f2322d48f18ad0b4e13982d304dd186e08e8da719ae480456d45f79f0a3d646298a910b970fd45fc45479056178459b453792fe25e42ea89728a1f270c0a944cb823a0e0e321838282e305c48af44bf8baa) (ReplayFast.packedGroup 6 0x15dc20c94a080b7009c03a838500b62a4c05540cf81fe1dca055d28b0d8e20c43df88250f3614245b183b7076a0364055812513de259c47c88fb195a300417481c310723e8c29e83bc8157495c4ba405b8746009c03a8007070a4ef478c863505621e64a8e84190d3e07f4363882510621e6c3df805b076e0ed40e082e70cd21114136833902f1016e4a28a770a7e2d52018cb7d128630ec5c94007804e0e141c38075000e08ac018811d00b633644bf8b9915ca337459e80ab1b4e480441e88450f561efc8cc83a325b62822055cb3d15ca1ab42cb81cf141246643d687b10f4a211473093e90dda0bf463e405b80ea00c40038027070e042c06783a900b602aa067c075006204740138387000e042c0e780ab019e10640818abd25fe2752085c075004e0e1c01880070456042c46e80aa821701d4003822b004e0e1c018811511ba016e08e80cf00b6465c42287bf02160ed208ac00700ea009c1c38031023a073c05580cf0206314c4ea82ed076a1edc3dd87b50f561c547cf82af0cb24adc2538aa28207188462940cf823a2e5c54b81530c421ab48e9405b823a186c96e89fe80634cc4003c027070e00c4067811d1b4e001c66c8cd315ca337459e8593246a1aa4880883d0f56322485684cf0a460f646514007804e0e1c0188171006201d4067811d004e0e1c6d383ab0c860e1402d82231e6e0a641958115000e175408e8da712f22b6c59a861b0d5a4bf441e883f038e1eac3d28cb1215a39840c98c7727822fba003c11d1b4e1abc6618cbd24322cb44b98ad5000e20f42c9923525fa1da43d58c89038642b411f85230206065a08ac38700ea04fa02dc11d1b4e016c055811503a627fc667827b15b6333c35691e283a7175459a413f972217545c440cf806201d40138387027e088c0678c4d18b6184c1d08c57232e20f442287ab0f7e2dac58a8469157104fe0138387006201d40678c5b189a315c08ad197108a1efc2ea89f724fe2e22085c2ed13a9033e01383870062033c2eb85db1885033ea49864480e7009c1c38bee8063009c1c38031023a316c018810b108e01cc06783210646225c2098417005e027453c9136819f042c01383870062211c039822307420d0459881d3023a04fc2098417243e4c3c124820304ea0a1c08a8fcf019e14e4a538a7903461b7c16041d3804e0e1c0188a1c822b1a4434391d909e1033e1ed8abd18a6478c3108c5680e701d4018811d0216009c1c3838500e60eac09f811500ea0e1c1c2842b0b820ce4132826104ae4eb40674153823a2e5c54b89b123322be2067c0cf066904fe20c810a819f507499982d305da033c77b40ab823a28345a08cdd173a2ba49bb88a880e70e8c03a8027070e00c408e813f0756042c1c280730492096c12f84cd078a0d04191841902a60454055941d26660b4c73f82ed019f05ac749407380ea009c1c28387074600c408e813f0756016c08580730682049c20c8153022a074c13680cf283a4ccc16982ed15323c2a0e9c3a306822cc49da82030789045619b83fb157a260a039c075220e43142098a9126d601cc13640cf8f4e3c447b4870b27be0cea055d37f133e3c4202dc11d03a6331c4fb8ad519962e2496e92008063009c1c283a3051a00c411183410646042c20c8153225201d41d584f5074644a4111834101561904309868927ba0a642158385070e0274039805b041e0afc12d951d1dd20cf42bb8fcf036502ae19183210d12088c2cf85d30826096c017809d041d00c601882290216009c132858d101e1a7410d8333051a0e8c89485b7070a0554130859f00ea0e1c209841725de4ee423080cf022a1734055854717dd02ae1d58f8d1ed23c4414a8653067500c61d1828d22520e8c1468341021600c403980aa8063042c1d1828d068200c4055c41326d500c6013838507460d0420c832306420e1c03a80310c8202ac11985cf04d908ce0298fc9036502ae22490e5015609b2018c6890b3e174c12d824d0f32105c303860d0dbe0d0c94a8031088219b44ee85771d9a08cc4e943438892141402d433da69220ea19acf4d1dfe3da47508f59006a4d5c6a8428d82160a34a708027066a0ce41b583c4851b009c19a833902160cf403c825f0826105c423859f261e080c14680c6867b04bc2c6833d0492104c872915d261d0cf603a826d015603cc209915d261e167c1248203051a4b3a182c24d1f490b4e4158c568217009c1c3807105a6009c1c283870216458c133826504be0e8c182811d067a06cc0d8834103b21a24349807d00422a54937433d80923ad403e80bb218a2cc499389b90466315a182c3a322c60c140d983412252076431f9106860b0e8c8b1869d02fe0cd475a8127035e16142c586df0da619b47268e1107da3afc27b84e4841f0e84107410b88060e8c1698027070a0e1c03a83050446042c1a083ab1c7a0c8c1b8811d0b96257c1a18efd1d3e0cf40ae841f087a1d7c1e88f1486e30e8c1a0868f0d3a184c9ee89490b0247c4263410b860a088c0138385070e01d434e8335025e0dc41d58e3d108e066c59883431292123c08582490406468c9934371866a088c34e86d30b3e184ca70836b261e37fc1f585cd0c090dae2cf824922090c16182811d004e0e1c1b58e3c860b0e8c0138385070e01d434e8e3d060a44a41d5894906e2086c11483330b6e)))) (q (q (ReplayFast.packedGroup 6 0xc9a1cac6d30c223fca1c3d01d07090c2618485ff13864e0a1c2c60f0f9a199203bc59f0c7e01dc0634327864e4f2a1c1c6910d2a48ba1c0d2b525590dfe172820b00b50dd65578a9086e7015411a4371a3de295a191c6d306450d76145827e86871b4c9b6414b849e4d4ca69814a864b00a4192824727450c8600e8199024627b215fd01f0f560d0a095c007025509fe99f827e82570474423835d057e04ac1ae811d057e4cec2f285ab056a0e74190859d0832151a190c35d057e16ac2f282b50bc20e74992839f03b616b420c86c90d8e209c80f87ab06862c4a15fc35d057e16ac2f2835d219a0ad41908ffd26f612f410185590a8d0c862d5835d0bca0ad40ed86fb023a211c1cf83210832167c2c3937b092212f410d856906e218fc86d91ba86bb0474423837306ea4f9c1ae87cc86e704742eb85e5108e0dd437c94370c1e0c3482f831f10b618e4a4f901d06e50dd62f09024864316ac190437393762a7c9208a4686e309e41eb436b820a4b1a1b2c39f071229121a1c2a71c7e4fca1a0c4bd04050cfe3c491ad03590c1e263937a825750dc3698617060e1be41cf81db2812463433e9037025640a404d8834825704ac063405b80b6273219ec3190e6d0cee307923c866f1c7c03543359f3e1e6c1b143338c3a51fa191c59f27150b6e307912c8257183c16d812a8643175c2f08a6b0f3e49044fe407380de01ca18fc60f1c510bf618687e683bf077c1c4807b1b0d0afe37d830d023a216c25c860f20be18e44238faa84b3184412c42b18636279a157c00728e50a5602f882e828f44a40a3428d837a435a143c3df105909fe480939484b303148f34253871201ec16f40f781ee27ea067c48b019d080e101821a84970e7ca354245874a28b2121c09d1e5508ce7ed85b8845f03444d6422b9542162a114c5990c22182c31b91a88447410c1ee4203938a253c101421b83b60e7c4de420f88ce02e2101c1db045e2c020fcd1dd023904fe02684470809049e37b946a824b183c36b411b89763bb208ad1a920420a3c06291588207026c8fe40ab938a17d44f64075833207e202dc53f1381009e6cd811c800f001c1b9831f004e093c02d86bb06ce01d4a698027063e01d435d8373049e0d9c346833f0229016e0039147004e046c003402780b6009c95a80ab020604949568f2517dd049608192ad0d3a01d408180ab00b6009c319831f07463b0c8a390b928d2086c9d68125024e1bdc25d904d0b0605cc097825904c60d948168668825f126c743412796d6245ca0e8c570cee0bb45fc8c5318b6187c8cb4125824a2fbc09f92ac824b100c0e989b906a63d72085c0bb00f902ae1d1805b00ea1a74369810b0156009c092831f217251a40978127043612a483787568157042c1d1805b0206443c0138125217251a435f812f024e02ac5f7410b8746016c081869d0216009c18f90b928d204bc093821b0da64ab435c824a82170e8c02d810300ea1a743a880271d86451c85c9469025e049c10d810b126e1d5c0ff8bef09c24e5422f937d0ab642ec29c8d5d033a1b7c25283f10a6d07fe35c8e7483a7172c5dc41c3803e094a0cdc6070c121694230417993c23bc4745815d1e05054e8dc811c827f2f1c2d48e4082571f34303412580ea1d548048732822b0c7c6fe410ba9a644c40a88eee820701bc00340ab863e01d434e939129a6445c0a893c880e72b4c2ed8ace80b70dcc00340318636446a003c007006208ac79886930c2a4af41224031806201d41d58007004e016c30b810a80b7016c00380310dee009c1c2838700e62d044c18ccb15d228349d7937703fe336c60a87ad0f5e1e943d98e611ce2113c640844b1c82329a039c02700b601cc1c38ab880e7001c0138031070e016c08180ab0ad6045418d8125038201cc4d085430ab23fd409c8c22824b0c6c35683b70f52496497e87b90a42122c3d28e61069a04d43b94115804e0e1c02d8b1482171a741d187510dee22eca3580b9033637c4133866e820702ac02d80310ad6001c0138385070e1a7449d891d10a624b4428831b0d5a0e8c3a8897d07f6466413d86290c4e1eb43d587210f4a1edc175834d02560eda055c027070e01d45b5805b8062001c08e86d30c1e22ea018c027070e2874003805b207e09d414c8027070e01d43278385015600c465b8b23159623f45bf896b11fe1ab47ca831b0e421eb43d887ab0f4a21143db93e9069a403490083b7059e04dc24583c0806302ac003805b207e09d40138075070a00c40818b2512da2b3435381151125040e03a8027070a001c02d903f04ea02ac01882990c9e1a840818b0d0216207c08acf9506361eb43d587a50f6e0d340b183b682171a844b389291f2a0c6c3d687b10f4a21142eb93e9069a409c900836312d208dc09985430c3a46ac4b1410390723e8c809848b104e20c43d587bf076e0ed406c82c905e61e2c0818893072a222447941039506226444d85b480632dec5c08af1151e2504350827f06363e545b787ad0f6220a43d288450bae0d341a590270dda00c409982370a864fd2055c027070e4ab402d8007207e0a2c13a83a1004e01d41c280ab0a26040c4b09257103d040e013838500ea287a055c303224202ac4978aa921e6224c0e3893c8157090c41c854316ae17f499f939480b7009c1c392ad004e0e1c1c2805b0a22) (ReplayFast.packedGroup 6 0x3cf407280ef01d63b3c7918e9100660c266c98f46822309ec1188f451bba377c16482c51e7e3d2c79c83091d9e11bc8ce8f2903e634bc7a080591f523a44074831d02223c8a18ec0bf01760f8c221802f08463f842e4934486133ce41188f4501c23a448028f29055a3ac2172c27b04623d1406484ad08de3b3c07294f51e79000e1188f451e92120c13d822f1d9e038407280e31e7a53d47488f2304623d1413d80c9033201743ed87d71c3a02a40018066852f09ec11894f51e8909fe2768f46845f08c47a28f49090609ec06480bf017a02ec1178f2301d243047488f3d006601a439387e129e908be03f82311e8a3d24241827b017a09fc27382970f8202a402e8001001a3a440758f3d05ca3d0c237822f08aa0a64150829d0bde3ca47dc8f3885cb017474880790ef90a5e13d82311e8a032438e87d7095a11dc2378f411e861df47a384431d2200cc5d2427f9e9206e403f82311e8a120c13d80c904fe1fec96f87d70a3a12b4145c46f04ed09fe0e0827b0462017474880790b0a22fa13dc2311e8a10e47a342779f863d0a121d1af1e7108c607680f304e108b669d91a0833305b47a341138cda3d0a088d1a11de903de10291b880b7044c519800705ca016c088893501ee525c91c87971ca6407c3db879b1f3e0a641bf831717f60664695900d10e23fb41db9341238a0ba417581b9091617148c840f7908e001c1728111126a044c519831700b608b417682eb204a18549318231255a04740a98d9b040a2fec36d913f242e219c96980f70e2508c602d8111126a08b4176902524ca016c0888935022628cc11682ed204a185417386f10cce187400382e5040a21c45fd422d800e0b940888935022628cc02d8d2b076a08143db91b90f560e5c8cc8198844b1ac43119270822701bc1c04111822601bc112902517da044c095949702a60874116811d0bce0444308827f252e51c420c8566844b044c5f686d50a0e525c10bc06f0255044e184819902264ab418c8bed0daa141c1cf805b213a18448128bfb072e07ee13d81c48227044ca4b41c58c420e4418e87b10ce22114844411397da1b541cf8113213a4ab2089c39f0dbe1b8c956837914660c5c0fd902511c606641cb805b041609ec699405b8226016c5f686d5038a39f4812839f0dea376ca4b81fba0da085a0e2d2ad00de04ac0fd41138226071402d4219800e294a0e2d2ad038a07ee0fc9496838b047442385d70bc217949269025252e18d49de830305120712089c11300b5074641e81c1057d044e5f684a9022506664f88b0c822740940898199249a215496c81d1252e16fc2ea949683a306642ee924c83331ad40898007033247640e886910b4616846cf80bd018a0bdc0fd85671d1a3fe40f186df0736027495f41fb846214ca0e8c5d3093a468a0ccc113256a001c0cc933f03a21a54a6883290a6607ec11841d1a56a044c0cc933f25b21ad434c821903a2089492f41d184324ad4089819925b2073c35a80070daa1a641cb9497204a28cc1728bfb0b221ab418b81d10d2e133c40e883d256d074699f86b5074a1a442d091b50a6602741188297056e096c93b419983a2066410cc21924b9066696c86b50d32090c2d083f3033200bc86a809d056e126c53c4243874a1b5434b84e30a5e027411292951f4e27ac15b82431a29074696c800703a2215419441d18d261ad400f821903f6174c24d90c514f2159c13684191d1a01f2089d2b5000e0e9436a86990c26477496c82770d6a167c9ee835d03a2181c30586410aca14b434b81130052086450190c11d1a4b1a0e8c613000e0e9436a82890516044c27182250955044e194811322ce4d140e8928089570e9400e809d06520b0434b90c10a5e06ba1aed2d9095629e41ae44ab844a086413f435d8c260e941608a03013a0d7213bc277292d12a602d8e7d0daa2fb2253c2ed1a550db69b3836c845308a46cd43958d360e5224cc377215511b60698ce488cf1c2c0c58053010e1c2c223931f0246100c7ed947688b70f7c23989f325ce024a228c6c300de04ac1c7444f8106365a07ad1b701e9107624d911304f1106e6c7863e87f7211c13c43dd8a3a158a1edc0fb0a561dca03ac0751e610f6637c917687ab400c15342cb827244947fa87a50a861ee416543c78d5a0d2c9a3900c878b0e2c27f43858cb211b42f94321840a054a0b7c6ad02de0d2a085c01b021508c623184990dd5087e118821f005d07de34b81f70226502a154c1b3035e041c40d41fd90b64d8a055c4b7070901d61e386f100ea07cc14786f7018a0f440558567083224ac95640ab878e01d41e28055003a1b8405585f507a2008402c804b275a0aa437881930dee081413a81fd1f7a0c2600382e483fb1e6495681fd083224aa0fed4452a3a27c40fe42a99e32391450340758552203c1e8808b03e64eb46cd913f00b20f1c9cc86e10df23edc13f80750642218441a42a983e60aa4184866887a30f4437b83c687a307cc9d6828f017a03142628df4878f07cc14782a9275a18e48bb43c583e6001c11a42599ad2096487e40b9875602e21e1c20b063216c21e0c48108d6205206ec0dd0e5635121dec7c123610ea67408ee707523a3c0b48e8287533b9c73b8e78874f1dc40dd80ff28b10e8e249864a87430ddc721837908a10e0e343838287370e946fc43278d7e)) (q (ReplayFast.packedGroup 6 0x377c08480471e8e069c77a815f1e12067c78f80fb01ba3cbc368810f02aa05441c1806f0056308c0888dc109360c8c9c6856882233d2429a8c2f0a9e316a087c56b1e3e139c27e909b1e92120c3b9852b04ed0376014803d1e46000c0ac810922c6069c77a8f4702be3c240cf8f1f0102021c0ed87cf0aee105427e80c704f23d241618f3d090606f42b88657119a0372084c029007a3c8c05d81a71de9025e8e68270805300a478480971e8200f47918f4715b2057c7488ef5088605fa014c109007a3c8c08781731dea02ec0ac803d1e4605440148155289205cc1318f47256a06c41d28eb3157e5072087c0971e820564001810f029e1e4400e8ef51e8e05ac8478e90821f042401e8f2302b2211c037810f239a38b4887855d0942127420a8f471e96481421c865117cd043e42380971e82043c77a83e306da3d1c026816b1d2102ee05d8e90821f025c7a08327021200f479181591bbe211c08783e707d23464645410f80ae416c1b64109812e3d04138800302b2110c98b40e59ac2315a071ce91015310ec7a34097885e3b3c0548e910ba2025c38f40a981523b3c1318f290b5e11dc01f8d2f0e5a1f1c1fe40a99d9e02a479e40c98cda3d22054c657108e11dc0688003015232842578f4b08fe02ce4db8f3e81531f6404bd0491a5d00f601e8454812b11dc63f403d807a3bd40b48f46807b06647488159020a001c40d4005800e04c2001c0e5000a3d240018f2304623d142ba848304f6032403f835d095a1f643eb87dd20921d940e68093000200f401980a91e523a441318f3d05d2025a001c003017e02f473380ef1d9e3cf41cb80950e5a02f405f8e671d9e03a474880b304623d1471c88071e8245647a14095812a3bd405e80bf1cce3b3c0748e9104f6387474280bb82d63d1a04ac0051e92067478f81bd000602540fa80bd017e399c767807f01d23a4401980ef1e7a08c47a280051e92120c13d8fa915ae1c7c16482c520923cfc7a58f3920fe0a3c3008299100e3d0a04ac0bd017e399c767807f01d23a4401980ef1e7a08c47a280051e92120c13d80c91e523ea456b82a10e3e0b2416290491e963ce4403809502223d0a059c51d04623d140028f4905ca02ec767800501c602cc11740e384623d1413d80051e92120c05d8ecf021e3c8c0748e9103ae000c2ab84e701c604220ebc3090fe5043e1188f45000a3d242418003019215d40dc8f3f021e3c2407185570fea1d9c0e581631e8d038e002827f1e9102ee1188f45000a3d2424180030192038c791857501763cfc087c10f037221041af84e7029e155c0ac87f50ece072a05dc2311e8a00147a480e31e4615d407080c91e1233cc62f87631c3a0a5a002c0051e8208c47a280bb1d220e046d780e4817700147a081d704f608c47a280eb01c23cf476784771a5e1cc43f08ca11e9603d479f40059e8e0c74748800507c602ea002c2311e8a12cc0eb8f230006001425c857b063a3a440708ecf01d63cf42558d80897306dc084cf3f10823c2205dc0e11d9e000c3448695017637746ef803d00763ca477a8109202112ce0eb8f23000a000c34986891bba377c0ac816321ba3c2218ec1d71e4608c47a28063070212cc78481b7063a3d1a259c003000a210479f41d7800a000c34986891bba377c0748e9103ae02ec05f80bd21823cf47338ecf01d23a4413d88110957000c05e839785320a8414e8f291e7207d414743819d22001400186930d1237746ef81d782b2437456c400584623d140eb8f41072e0e047488de90e3a398c27e8f471e12001479f44a9833a3c8a1c0c39703ae3d041188f45019203840748ecf1e4613f47a38f090af60e04397876518bd0e5e1cb80e91e4613f422acf4702c63c221cbce9109fa2b6218ec57b063a0a5e748827b1b11075e7a38f3f00060a5c74881d702da2b640b58f2306be1d7477a4297800602ec02683e326ce205a0ebcf3f00063a440eb8f0906be205a0ebc1d71e4609ec0028fdf0e463622002c1d71e4606dc273827b04623d140648ec7101a0d1400283ab07660a5a0ebc0bd03ae0eb21bfcd93063b1c8c3b29094852f15ec0b690e31b25000e00180e581ca3b3a001c35d017602fc05e831d1e46430479e837f1d223d1c13d82311e8a000c7428a870e4e0a64150829d0fc23ca479c889f1f723d2c300829709023d0a001c00306fe3a447a3815915b205ac7038ef486bb08c423c8f44863b0dfc74880331e8e000c13d82311e8a15ec6c9816d0e3e1c8c82487651d723c7c1cb8f4106ba11bc18e439786fe3a447a3803304f6364c38f9049070308c46978f4486ff038476782311e8a0dfc7a084771e8e03a4791857b01d63cf413d80c91a5e1cc43f0865709650dfe0758f3d000609ec1188f45017e37746ef83e308864e7421084f71c22195c3348bb686bb032404943299e3e0c768c48f42800708c47a28f4900060b962b88f46852f09ec1188f4501923ea432b90e084873c7c28e90431e11044623b91af07ca3d02072c0e501c209c2001cf49000604447a183eb052e3b3c0728242852f3d2400181111e860fac14b8e9101d6090e79e82c9058a090c7a5429784623d1424182971e7a03bc172429784f60a5c3ed83099c3a3ea2172cf2305ca1c8c3b294011e8d0b96791803304f60c22088c2311e8a120c13d82e50fb61f6470e90490222) (q (ReplayFast.packedGroup 6 0x3a4422382631e7a02547a582c90ca63ab406e8bb6812b211c00a8493000602ca031c847002a00cc77a803b003a018c74288110e3e0a6442f909f1e7a025478f80fb023e0cac39d81450261025679e8059012a3754098c5b308820f8c24793b31f7d0256001849305ae48ea00ac0151e8a00cc77a803b003a0254071813102ea3a42098c015012a0134068c44320e9025600a801d00663bd401d8f451e8e3d0c2378095243a3a4204ac43b026100567a28f41085e3d147a0801d00663bd4697872d0e8a034486f801501290506046801d1d0a3f0c0a0851d02863c7a0bac479026104f6001805307ca102c0468e3102ea04f430c933f043e08ca0bac0031c62014c1f2840b23ba4aaa09ed1dd198104564d3811481c7038c0ba8f471d2204f421c8f4481c710ac0bf842b07ca12547f09081000637746ef921f2446167c0fb80e31e8a52ec94f840281c71284215950b01c505fe7aa877c82eb10ac3be80031e8e10ec7a28fb70a624f049b2414380663bd407d871d0e3e08fc8248197000606f47a48f3f092e436c8e6814282e700cc77a93e30e96412423a91a0822700cc77a80fb003a3d1c08990df1d2204f47a0414f80663bd407d81b50eb6065c28e8fc2827f0b8c79f413d87ca04fa089c0331dea06d45eb8f450226034ca0087171e9250147a04113836a00cc77a80fb1e12044c74880d30ede1c5c3ad8f41032e14747db4113838200cc0c58f091dea03ec00e870b1e82437c3a08e631d6e139ca8140ffa78214d421486870ba502a6237840500a63b3a049c847000612c4a7a86511e7a1e4c7a540579bd242641e0404f9e8210cc7a340498072364a019cf4700b600cc767801d00923d040278f45034e3c8c0d18f1f036a15ac06d81cb0ec638746f48e910ece1f8421685850126015c7e184ad08d63d0a049c01d00923d040278f4500663b3c0d38f2303463c7c0da805b0ad6036c0e587631c3a37a4748876120e61474a2a811280af12147a591b71e7d013e0248f4100663b3c0d38f2303463c7c0da805b0ad600740278e9101a6072c3b18e1d1a11013e0198ecf009e016c0018ddd1bbe123c2228dc9231a131a024c0331d9e013c001813d00663b3c0d3804f010e016c00183e300923a44221858b0b0a01f436f939d02462f44204404980663b3c0d38f2303463c7c0da805b0ad600747a280db03961d8c70e8d8901523d12019c05b0ad6024c7a080ff1d2200cc79180571e8a02a4065801d1d0a01243918f490eca4aca02bc0931e82015c001813c82873ce44198f3c827b11042478dd50db6131a019c0ff1d2200cc0498f4100b600740ce8f1f027a3c240b984e72782050c7a280e3051604c2071c0e31e89050e0ea80cb00ba15ac00e857d1f6e3d247a1828d0a560b0c426848f1f9d04f600e81bb027a15f47a48f47231e1d2c83994550a3a14ac7db8f42827b3a442b58f45037600cc065801d087a04c4742846f0e3a1c9c7a1823f0fc2515428e9159134e11fc7a58651096103fe04980ff1e81044e0028f0881ff110c09e40b59e960b2479e40938126034406580cd1e8a3a4483d8f2281273d1c07f8f09012602d478f805b0ad6007421a87ff1d0a3d0c39187651d723c8c0b993c11f8502d60028e90812706747918089007e016c2b5801d0006044c04987290e5e1f043b281cb016a06e47a48f3f093619b486d8d711e8644ec995411388ee11cc7a2814f1e8503fe01f805b0ad600740a184ed1e9203fc0ce8f2318be1d84824809308e6044a07fcf1f01fe06ec01f847b01261ca411f81970a3a3f0c2938f42828700fc00e81430e5e34bc0498f4508e63d0c7e1851d029e3c7c0a8c1bb06a9053e90f848f00b6000c6ee866d033a06947a48f230ea229b401484c68287016c2b5801d1fbe1d9475b8c5f09523c7a098ce85019636aa088c2c3018d012606d801d1d0a1c7c39190490eca43ac75c8328800b041402481750009043e18b81432001042627384ed0842126c7a440bb8ae23d2424d8560807b00f4a528972807b175c25f4029888a3a4200ec00302b200f4791801d1d223d1c56c816b1dea1d74084802903c60de42884029800e00f479180291e8a00747488ad91e8e05ac77a817302b204140ce93c10afa3d2478f80bb1d9e00cc065920b19163d0422d8ad11e85042601e8f23003a3a447a3816b1dea06740878f3d007a3c8c00e8e9115b200a47a28109096a000c79f90db1e720b142be8f490ad63d1c0b58ef502e6139c3ae80bb1d9e032c02e81591bba377c78f93c1051a3d0c4008ad08213377c6ee800302b200f479180291e8a02ec767801d1d22043c79e81090856032c32784bb096e078c8b883b30df21ba41e9865b21b62bea087c03d1e4600a47a28159000637746ef810f097619843318faf03c5043e01e8f2300523d140ac810f096a3cfc8e683c9000e0e94984410f807a3c8c0148f450213123c26440dd85320a741508f3907a23ca200ec03d1e4600a47a280dd1e8e056400181091dea057c784810f021601f400e8021029e3eec2478fcf03ce4c5a087c029088a3d12084c0291e8a056408440dd80523d140ac80dd1dea042622288ca81bb00a47a28159023200f47918f4702be3c2400191711e5e02ec0d893ab06f2111428840bb807a3c8c0d38ef5017600a47a28159088a458a014c029010e00f479181591bba) (ReplayFast.packedGroup 6 0x3bd404393e317361d8c00e805d014e317c2b58063085600ec7a1800302e63b3c98f84c3098a0c0c24980b480bb02940268f09010e00cc77a80f900763d0c24381b90382021400e9035019a034c76784671d2101360268e91011e3c7c0448f4700ba00ec7a180a5090e06e4042801d000615cc247811108d9023e74880331dea00ec7a186c50149013601d8f43014a121c0198ef51e8e15cc043804d07b63c7a026c04d00c610ac044810d07c64a6c017408789ce3ba2031cf47014a06e40198ef5003a15cc0598e9100c6072c06680871d9d018e3b0904900c600cc77a80a5037215cc0598e91010f4c7c1e5808704d6123c53c4063838200cc76781ab0112018c0198ef505763ca40478ed5028a3cf2059c03506fd02960e0803b1e8600cc77a8f491e8e02942408f4501a2032474880351b261c7473180b31e8211046ad83e31e1204249f140b383823d2401d8f43014a12047a284891e9603447a380331dea032474880351b261c7c3b5847f00060f7c1fb84731d9e021c05940c983823d2401d8f43014a12047a280d1006611140648f41019613f46b68d2d0fa600ac5dc806f02ad032e0198ef5038200ec7a1801d1e12062c07c916301963b3a068cf47006610ac21f8e91019210cc7a040c981921c2a052c0a51e7d032e2398d648093017421a80d31c120122052cf471e9200ec7a180331dea000c052849121b63ce40658f4100860f7c0688e9100ba10d406980490e3a1c7c70e87c10ed60fdc2398ecf010e35c47a5844f102606d40db824281a300cc77a80cb1e823d2401d8f43003a000c0688f4b236e35c4767808908e6359406ec0fb1e3d034601980cb1e92000c052849121b6070406888ab1b21034679e8f3900763d0c2f8861d1e8e3d042198653088a2edc8958bb481973d2405281c10066032c748870b280a062a065cf47087e034c0198ef5006a3d2400180a50922436c7a38d930e3e41240658ecf0122018c55f40cb8e3e217c38e8d211c3a034c0198ef5006a0174001849121b63ce401d8f43003a021c98f8d711142364414c8f4b22760b0c79e8ba1089e0a0c8618013036a33c2052cf471e9200ec7a180331dea00740018f45002a15ec76780871ae23d2c0528e91006a015c21d8d9311be3d0438e865500a6348479e8dc92206365414c8f391e5207a45d040a59e8e3d147a480151d9e070406580db0af6000c0438d711e9600ec7a1849b014a031c86d82c305aa3ce479e88b70caa1f7c14387ef1e8218c41f184431b09032e7a38033085610b48b18f410193356c0c540a58076000c8db90db2275019670683dd2361014642380030cae194479e8fd71e95011e8c68710807700ec7678065008e01440688f4080a30fac24a80c91e3e01447a481bd00663bd407d801d21be4d343a0406580a23d2401d8ecf0896019408980e280a3125c0198ef501923c7c07d803b1d9e3d1c00e800301963d040288dc90e22008474890df0e2e11843a080a50a3a352a028c0331dea032c7a0804300763b3c7a3801d00060a6406e8021008e01449558e911e5217bc21a870305860a2479c81e905021dfc70e8de900ce038e07f8f4481bb032c7a0852d092e00cc77a80c91e3e03ec7a3801d1bba377c86f8741047e038c79180dd20fa21541f9851d032e02940dd853b1e123cfc7488d790d05038e0198ef501923c7c07d801d21be1d140a740dd8c260e942968497011a00cc0018ddd0ea60d0c381857f05123cfc6b883cd0c0e2b1c0cd8351022e0eaa065c03b027a3b3a064c0c901c63d1401d8ecf1e8e112c0198ef5003a15c4089819f1e4606e41f580db03961d8c5cd8f2d1e12043406e808d0006031c065846282273a4406b806481c7000c67d8fc300763b3c3368f49091a0234225819f267e3c8c1f5846301963a4406980648197011c388802f027e169a01dc0331dea00ec0658f23019a04c47a480e31e3e044c784902b0ad61592089c5312085038e0658f2300663bd400a8f4701f606d40a7874517aa044c7a087611f6e41cc56f40cb8896047c0938f491d223d1c0658f1f002a15f42b240cb87d6032c0198ef50e2e05040718f408263112c093811f8006377400a8445023d049e74880cb00c9047e1f584950efa3f0c26384c522fa068409340ff81fe3c8c0018ddd1bbe047c2228e9101aa388479e411f87d61254a5e84c50dee45f40d440ff87d6125406980cd1d223b3c2228fbb243e52f47f088d880cb01947a140dd892a3d0a032c0651d223d1c7a2843b00663bd400e803500ce1c9c3f085710906024a032c065091a3d1c019801d01ba3c8c0c8857312a903760468095812e3cfa032c56b091a150c7a3808d00663bd47488035003a000c032871d0e46398c3e28f2d1e1202547a084350a2e146c273921f1f860faca22859f00de42f431f80fe812b12341f28e7b012a12ec8be88b30b32100a04ac003088252ea047c0951e520a8479e808f157e0054019800301ba047c330826f009a166c201411f85a20a646f6831281bb04c400a409580663bd401d80631e523d2c04a8f3d002a023c08f80dd0263111c13740dd957e130c16882991bba377c06e411f80663bd401d80631e523d2c04a8f3d023e005400e88111d22111c261411f861a0bec1d68f3e81bb0a4c8dc8d9919fe3aca04ac2a10592194c7564063802a00cc77a803b00c6))))) (q (q (q (ReplayFast.packedGroup 6 0x50e3d58895238a21da0a0c08101060e6209fc3a1115902f605e815282631d1c91b411f800e220205ec2051f79012e470804b00b502ee1768224811b35d42e28d8a809f1bcc232924a8097001c43b8de521961bcc42588c7112a47143d687a51cc2452444240318a1a04e4018402d8bc2049a012cd531a8619546ac401b82b2006c02d938f06760c7c307830d0df2216c1ec82df0176130431c807d038609aa00dc15909fe013c046811f005a009400d88ed046a0bf2016c159009e023408f84ff061a02f417e804b026218ec31e802c823f10343859260805b012c12786bd005a08d408f93670b460db49218419018e40bc27c94c724561a5a098d27504a208d205ec04f011a0c3437c8159017a199c33483ff15e902f6027830d011a1be40ac863d15ea19bc07680bd088a4c5a05ec131011b013c18686f904e221e412688ed15ea417c337854921de52e41f8404f861a013c13882df255202341b0824704e613fc05e93ff06e616f205ec04f05be4aa422b408d861a3ecc13e884721ea4f3c120404f811a0c3437c84450cde19a437f804f00f226dc1d08a50811b0c3437c8159011a43e405e80bf01da07f2046c30d026209aa045c08b011a03040618d0c827b351c6a486e88263097c098413b9cd60ada098ce4300b504a62ea85d9176d049e0038a58823f08d41bb832480e701cc2f0811f0f3d01ce0938073027231b2093c5d70bb601cc08fc139119d045e3229495293900f601e897712de044e2f08c4c82231bc430b9220821b0e941a141099456016a081cc9f09761b4497c8267025e481207fc007071d038e12c815281bb0c44190923681b715ac02d40878b2e021a00cc621256e0c5c356883d203e202440e90010be60f8407e801881a31a9c82540cb874a040a064c1bb28a902ee37b8210816b445462240b38d6604ea054c3b70f423982053c4db0de636f2052c785235209d4151409f864234aa04bca9d012b4ad40378bb8812739845d5408f8f5643c2044c84327ce124c26f40878d6a04a42dd408599d6054a035c06f2939019e2ed85df176d0196865805a80c7432402d405780b6014636d904d0c2a1bdc028857d108e345a028c6f700a2160a029c6a924e1014625d86da809f0304061864c809b001c4924049a2c60aa2023c69b1fa1010e6db81af01ce162201dd2f900b500b60168021046900ce06a90c3006e24ca014d3c722890076730911d2331005605e82d72981000e00a8f23008e00a47a0800308823d1401d8f4308de3b3c00e80431d2210ac0198ef5006a035c033871f10be067c68e8f1e808f00740218e91000610ac0198ef5006a00a47a084411e8a035c03387270fc200ec7a184811e8e12b4257857100a23d22014c003085600cc77a80431d2200d400e833700663bd400e80431d2200ec7a183df000600d421580151e461dac42f83f708e63b3c0cf80dd21bd000e0218e9100923d0402680491e820054791803b1e8600740018947005207542358d131e8900a600e803300923bd47a0804300763d0c0238f4907be3a4401a80151e460fdc3e187cb0f821c9c4f98e8500523c7a023c04700923d040218e910066007427e818d00c63d1a023c0151e46014c7a2804f008e3d242be91d0809f0124027404d886a3d1a023c0331dea010c7488035003a01ac5d5803b1e86121c02380491e820f7c00a8f23003a1c743e084530a3a153c1c981d51295011e0298f45009a108401080491e8200ec7a180031bba377c23980471d9d014e01d8f4300923d040218e91003a10c46f480570e3a1c7c2b587c100ca46c45e18f48809b01247a080431d2200ec7a1801d091e126c7a28f49086237a402b8bab0e3a15141de404980663bd40218e91006a00ec7a1801d07c601242738ee908423d1423f849b01ae3d247a3843b0ae2019c39387e1015212b2024c0491e8a3cfc24788470086005404b8f22809300cc77a80431d2200d401d8f43003a120406b843d00ce1c9c3f080491e12356c04982e51e91012600e80431d2210f40198ef5006a035c033871d1cc6211c00a8f231e0e06fc7a4849b0129010e90e8f4700923d1401d8f4300663bd400e8f4100860f7c216846b07ee1f443e187c90a3a1f043e2900f0bde047428d85190ad6139c05d4049888a483c22280151e46000c02481d51a2501267a0844500763d0c00e91631d9e11cc4a64029833e3b3a00ac029002a3b3c0268f4100a60124681404d805202947a2857500763d0c24381b9003a11ac21780db095a33dc3ee4049814a00a47a2857501b600ec7a1848700663bd421580491e82010c1ef846b095a1f6c3e383f6809310ac01480a51e8a15d40dc80331dea110c7a380b31d21011e2478047234a344a023c407013d00a67a3804d1e8200ec7a180331dea02940448f1f0052021424381b9010e012474880cb008e1474821402980763d0c042804d1e82029424381b9010e0124014404780763d0c042804d1e82029424381b9010e3d1c0248e91088a3d1c0198ef500763d0c052804d1e82022478f8085090e06e404380491d220f7c0018ddd1bbe032c04787430fe23834229848f08e6011a047c543007637746ef84e7217a123c696842707da431c2998c62808f344c26380471d9d022607d852b17aa467ca0140878586000c3174063886a251a02ec56b039501360268f090066) (ReplayFast.packedGroup 6 0x24c28e80c906b21d6c2c9914102ea0f846444093812626ca0f3c01b136a025c0f38bb70c46170457e8093874a004403386990de60434049920883cf019c34c88c1078a2e344a38aeb0c3a4bec3528ae083bf0e9415f40938c863942013c6230d52009a00dc01b012d007600e8a108037024c0ef8bb1003617545db401b800e0d1414c80671182251c00d81e71461024e0ef8bb1000e019c2ea8bb71182251c0f69201107a20fc80f87a52472016c8658093144507b6003806703be2ec42ea8bb70de21aa4008861d0b8a199c17383b50f6e1ee480f87a524724fa451141df8d52015c5db862325fe015c5db81df0e3221148cb41df80ce075c0ef8947031e01945d541df819a019a0ebc067000e429c518401d80ce0df40ff8a408023007430c8011000e1b9c03386d920f22ec45db85d5148e4be4520401d83be004403380071446262452481d70c1e48fc52b8a11219637945d5801d128d075e0eb8011000e28c40338bb705da0ed43da8f9f232e4be452341df800e2904008c1d703561b9c36c801117621b7c6ed89b517761b9c36c80111762019c9398bb70c220bb404b822525c22f2c97c8bda802300445dd4027804e465a008c01100ce077c5db923f1182251c0f3c067136a016c54e820b2196219c09c8baa83bf077c36f8067229200444da82ed041634ac54e41df83ae2d12008c01100b5029e09c81b48023004498e806680231b9c03386d920f22edc30981d7014e2a6c5d48ba3116a2d0c18b86210b224adc43881b5107a21141068207203e1efc4688010836b4adc9a3939a814f077c0538bbb0dce019c36c9079176e2a740ea81d115fd029e5dd89470dce019c36c9079153a075c03381b5062e019c0f3853d1756029c5d641e78dbe0b2a0efc6131769075e85380679772019c08e40958efa3af42cf842480cf28dc04a86db00ce2edc0eb82ed1772001c54e8153040a34ac52141d79772001c0338a9d176e054c1028227131226fc0d7c8710ca634aa033cbb900ce016c1ca81af1699074635682bf224d07368e58373001d070e20e836480eb01d4114401b8716006a0dad2b500c506ae03181b5035506f613a921a836b01bc03141aba56a2daa031c063168a06ac5b481af0bba2d920d7c03b16d606ac5b480630bce2d12031cb6d035e06d45b581bd28ee1a1403141bd800e26a40de8b6703562da45468a35062e07ec57641bd83562da40038a35035e06d45b58a8d2372081491b879700b63e7c97c919716c906d60d78a8d03562da40a98205000e28d418b921701ba48dc2ed883f0f2e2d943cd8b6d08320d8c5ae41af96c606bc5b581b1835617845b441af835e00ec5b241af83562da42ea8b628357016c0d58b6b00a206ba0d5c6990d4a01445b189a9000e28d40d78b6b03562d9491f8a8d2196379418b92390d622d7449f8797027244420d7cb630356175c5b241ab8f022dac02d81ab024a04720d5c78116d6016c02881ec8353097c04341a5a62a48da0a5c37b0295006600389928023004400c41a3802233920d0c01124b5067e00892de833b004414a419b80222cea0ccc0112561065e00891a6832300443f4418d802240d20c5c0110e7905fe008873882eb00443824173802220820a7c0111a8902d605a8e3282872abc32183a3092652ec8eb4141a8fa313209fc6190da6083a098ca4307ea292a08fcda3251d03960a98bee819b379402d40bd817a0a7c1508df2817b36fc14e8dc2816b22f46a340af8dba1b941eb8a3c815b203c69840a1906e0ce4643408d82ce03340dc914b0e3e1c8c82487650459020e01e80e52942526405a40818cea128a02ec05d00b501fe35691d480974224013c1d125f90046025806f00fe229c08f8083004e22447ca87ad0622012c39081730d4e1e8c9f480a1002202b404085d70bc248e467340818106012c4488f950f5a0374483407f912a02340408083004e012c350934f0c3a05cc41e9027104e1edc03f9013076a0edc17386530ae6223c445860f13e902360408083004e012c350934f02e61e8c03f85ef002202bc05693e9011a1c8203fc11d0095009e013804b115a04c40958907115a01fc01380bd000e050c41e8131009604ac478811d0c1e0c7c46a85df1762417c19d861d230223ea098c06f009501fe098804b115a009c10b8904804f04c4013800710fe012c0378153111e0814113807f10d5009e456804b081a0474013831f1f7d04c602588ad00de04ac09f88d280ff01fc0418130827f012c2f385db11aa001c43b811d00fe020c8dc8205039e04fc04b818d10b904fe02585db11aa106405e813f11ce14f4461413f82ea012c03788ad1f3a212c0ef805a817b012c456813f025605fc00380bd10fa21cc43a88810096296403f808302821ebc3d8870d108a465c46a81cf02a6281442b40bd809622b409f812b02fe001c0ba804b0102020c0a788d50bb6241405e88a2829f012c0c590130322053c44e888d120a1eb43d8831b0bce1e944228363056a106447441918096020403f8083039e054c1028fbd110621640c6c0dd0f0e0a920c5c04b0102020c48380bd114d05fe025806f115a05fc02588ad0256062c5d8811d0bbe183c71488d4831722b41d08175115a012c095817f111a047419d831f11f6094c7d8884e82ff1be434d8615049505d64138173800e050a0a7d1c910f9)) (q (ReplayFast.packedGroup 6 0x15dc169944902aa15f429a80c31aae175430140d788323f02069c06f0b3a10640aa403d8d361a6434e803d12be10642288b36818b03143c78e1d208a396c0b28d76818b035442386790d021a6417882f30766194c07f806f06de257c0b2816d1b0652e46af40c38006350c1a2835b004634fa05bc0b70022030621b84331a1502de0088d01087e395a010c0211c5601ae02c869b1ba9008e163886f27f9008601080030d361b9436e86e30d3a382c67c8e3b059200e413881f10ca610dc8ba829923960dcc693813d053a123c6fb8e3305b205ac0a3895c8043000c13882e10b9e0e8a001c06b0006004401180b701860b5c24e8db5004234043658096804301ac061800324da008424e80eb00fa030432f93d48183099c717800300d6030c133849d1b6a030400840c38186000c035869b0dba1a64371826900e1030e33e86790ba61b8c33e806b00061df430280b70d361a6412e811d0806074c68040b78d36000c2018011087e10dc72b40ab807200dc6e64097886e01de2178d0680e7100c72a40238cfe13a2001c847000500561988c44800703cc011800304ce0054035807719d201cca24809680e7000c1338077004633a4079801500d65194039809799c6058c685407781e6008c001801500d601dc04b80731abe05946d940978dca34e40d6815d2892357a03bc0f30046000c00a806b0dca05840b38077035a512469a407781e6008c001801502da05840358d7d00e71b9434e944906d5005634c895f04b61a6c33e86790dc601bc08e8a3d061a0c2c01e841b0ba5000e34c80f3004601ac04b80b700ce03ac12e800300e6313403b801480e701ac0798023012e02dc033869b0cfa1b74371806f023a05549d88d6f26e602ac03940b781e61a6c36e869912be00f408e82fb061e0e1a04bc0230d3203cc6d4842b00d6025c67c806701a6257c6bf806f0e4605543b28d6f01b6317a04bc0c3082e4dca033cda90dca1b743718cf9012e059c9be813c804703bc033811d002a105c077802301e61a64033811d002a11fc062842b189a01dc001825504ba371c67c8fc1061a40740f18e2f0ad6401406b909901f501de2e2849d1c75005633e86790392031c00a812880cf19f437193b10d3203bc34d86dd018e02ac9ee8116804703bc079867d0dba1a6437183cf01fe345403393b10045019e03380c3082e3f3a033c69900ce3134079825b0ad60f3c07f834504ce0984215814502e2053405b8cef0b8a01dc68881c91f8905366dd85c5029a374a05bc0d7200a1c7439390770fc202da0b8cde70b8a39a40a6c2d708ad051634d8699096a12ec0a28a7902ea05c205bc0fb08fe02dc24281c91f8a466c6f740fb8962193c7e0406781e61a641e7806f01fd008e7e780ab27ba0c4c011908b00cd02ae05f80aa81e701ac03d80f300b602fc06284b526f204bc91640f381e619f4371805b03ba50d407d8a79030e047207dc05b286a07740798a790cfa19e434c86e3062638045488187002a03ea079c27905f203cc7d2887a81e70e24186806b082e1a6c33f9445093614cc0a68e36812f065c6b7406b80d6025c20f83fa818310bc715406b812e01ac17d830f083e17ea035c06b012e25940618fc9018206ca061c67d0cf206ea060c9650cfa19e4079814527120c4a035c06b01820bdc1d7406b9c4e025c130806b083e29e2060c0970cfa19e406180c10377031400a40c38186025c34086e50d3a093c20f92a526120722061c0970d021b9434e80c301de093c9529309083e031a061c0970832030c0d9d4cb00b5030e07986cb0186131a094c67d0d321b8c16a93b105ae03ee6d38e4e812f025c09482f9108e03ea0cbccf902c236a2094c05b0252025c423869b0d3201c40b8819706ea05d20cbc30105ee52c20bac69b0d3201c433e86e302ea0b549d88db91c9d05d636e8fc9294d04a6423811d0cfa1b8c9d8809701f71a6c34c80712952016a059c5e500b652a40084097908e0c3c17d86cb0e6901de24e8d1080d71b943718a0112c9019e1818613011619f49d8806700d601dc04b8301049e02ca04bc6810cfa184c9d886790dca1a741b78105258e0c0404b4077811619f49d8869b0cf21a0436e869903b23f3c9ee80b300ee0dba059c69b0cf21a0436e869904b60da403bd37d229e01c2035c3030c26022c33e93b10d361a6403b8fcf27ba01aa04bc6790d020dbc111845d289101de1818613011619f49d886e5036647c415580770045019e18186130116075433c86810dba0dec1b3822b040100ee3558ffe8023004401d8066802300445d9401d8f6e00741db4093a1a60eda032cd25215247e200ec7a30f6e20f47f6912501660ed48069201059e03642a981a2803713bc0cb4011977600440498007003900460498011000e288a008c093003600440328057176e465c41e8845000e1eac3df898903ae089c1d2846880cb0c6c049801b0d52019c5d8812900ca2eac00388c11312251c5c681390c3a0d349a3910080cb019403340938036019c04b81e70126015c3788bb11182251c07d867b175503ee2c783170d523984a0881390f461c647fa901f0f5632244228555246e34dc26a9101040e0b3431283588127025c0f3831700361aa42e08bb70c46465c03f883d107e407c3d588090f4a48dc1538d37069e0d2c1a6804101f607a411d81bb00b6) (q (ReplayFast.packedGroup 6 0x16bc011403984ca003a01bc00f0e22003c00a80350306007ca454035806a007e0158015001e000c33e86e50d321b8c074818504ca01f40859163003e0b044ea803f05ba0a443008ebc80570054007802b030a00dca208039002a003c0158185001e1a6c34e806f08a228f497b855f20a611140084039802a003c015818501d21874001869b0dba1a64371854300721c6c02d811d0afa19bc20d859d00e100e600a800f0056061401bc69b0d3a1144623402b8056004434d85e7023a17942ef8c430c6a30fa01ac00f0dca1a74024402b802a003c015817d0306476a015c03d001e03d400a800300de02ba00ac05b002a211c00786dd0b16160c0748d711c4d005600784450926003c07684c70d361a6401a84bb0022100c71582210b9618d408e400f801e00ac00a8036805700ac008843f002223240608d00806f003c01ac003264500ae685869b007210dc00840218d32140c27388bc802b12ec02d400f80060054136800f0042004434d844900b250a2010c69b08560084a42800f00ee0086007802b00424f84732402b887610c421580239192395a010c69b004100567e080230006005412b8e0a8047008c001801519ea003c70b843d0b82370c802872504e61fac0344023800600540078e170ca2173c7114015801e005432986570b9e39a200ac0150b82003c011842b00560b2401a825700d2000ca6187f70e4e38642e78dd2806b00ac16485cf1c7500ae2e08015001e008c2158249049e093434e8a590006530c34d802b006e015413980670ffa1fdc3c7872705e653ec7d48299006a0732033c42b108e170400786dd0d321b8c2f485ed023a02cc02d93dd1f9e4c6c7ec8067047a150c41c898080ab10ac00194c30d320154034c5ed0bd21b7434e805b2636114202ac7fd0fee1e3c39382f5208a0ecc0ac80fe806f373c12b8e2e805700dc9fe91750e4a082c1dc40238d36004404b843d00e50056007869b002a004404b9484802b003c68386571a16211c34c8419082e0b4c8e181dd2855003e001869b001e023400a8cf500aa09b47e085cf1a22194c621401580d6023400780030046386c6e18e130b5e09b47e088470d361a6420c824d1f4a0052011c00f000609b4015806b0856003c046802301aa01a439287eb108e1a6c33e86dd0d321b8c7e085c10b9e106404886531ba639642d785eb002a047459b860705b20754a5340918832170421588470bda0c147cd40338baa044a015c06b0856003c046802301aa01a439287eb0e1e374472b85af0122397c01580a10156194c7378ffb17be17bc0198e0281571a6c34c8cc70c8e01bc6018e02814310ac2e085cf0bd2194c7374091801e37440468e570b5e01ac215802301aa01a438f876b07be11c41fc408d888201ae00780030d321a6c1368071002219f437286e3091e173c26380e7058201ac3cc860680d71b8c00186e505821a6c34c811d099a00fc585405599da16bc680404593f21784505403f800602f46918d1b0536347a015c00f005500e62018e56805f23dc629402b800609b2011c0ab1a020114676400f80d6003a010c42b0805003e0108257001e008c42380b7004200bc0bd803f00720dec01584e7082213f40a488bd21aa39b46d9808d015900ae503802b02ad00e6372841906f600e201fc6e519fa342c1ab88bd09ce00e685e92cc805f003c011802f0232211c01c8de0805f003c08c8023108e19f433c803f005e35ca01fc00f0046056442380b70856000c01f8e0f19fa411438e8e6320ee3f0408c867d0cf217042e98d511bf6391c0c482dd1e5a03c47ea8e4a807f003c08c8023108e00e633e8679005f3f045a385d2801f3f040118847016e0084001869b0cfa19e436e86990826106412b85d3001e05dc0c0802f1c3635ac6d28e0f0072161c01f8e1e805f008c01080b70826095c007818102ee19f433c85d30832211c34d86dd0d3200bc6858ce319d233f401c85871a1e00fe8e180150ae613b42f08c6a80731b7417194a7093d00be0118021016e10ac2098257001e06040bb80550cfa19e42e985c102b2211c822871d0e4641dc3b28039007e02440f98123005d00f636e803c8123035400186e50dc60af47018dd71ace368407392eb036e004c6fd84fb1ae213b4702403f908e000c37286dd0dc609d46a882bd01ce37846b8803d8b0e016a01cc0d5030205dc02a81590d361a7411a81e525d637ac6b18d9d0af2317a007c67d0cf2174c2e0815900061a6c34e8ce11aaa350c6a68d3f1cb60b1c38e871f20ee41246a887491a82079400781cd1d5e1ffc6a7400f8006350c14c82ad001e39248d78d4e804700f405b802100061a6c34c8d0b1c36395c06a80391cb61c7c39290490e1e008c6aa8257106e02846f5810505320b1c6be82f101220ecc69880ff034e0d144058db28047000c70d8e5b0e3e217c01c842b0d361a6408b85c10832008c6be815d0241008e0018e1b04ae05546f58345004500f605b8021091e00f40618d01007e338445e815f09ce338c9d48cfc807f000c67a869b0cf21a0437286990dc6095c41b80a119de04140838299058e338c065816319d2069c66f82bd007e208c86d83b306de03fa061c03d0856000c34d81650186095c41b80a1020a0a646b58d63058e0312061c03d02da05ac0b2842b0d361a6433f8d4d1a6a34e401c80d301ae) (ReplayFast.packedGroup 6 0x56c800400f8022003c02a812b188e04ac4ab812b0abe01b4095924e80db04ac0338827104a1e6c7cf87ab0a3a016c2b58ab1062e00ec5874067a0263c02032c00326750156866805a801f04ac0368a52800b0014853800f16bd013e18d81fa801f001c527800f019a0012011c5dd0021003e027800f00ae30a2007c00f00ce016a007c023001e30c46168c2b01762ab2027c00f1862001402d86f300ca019c02a92b5009d019e97c800480cb30c400780050de6015491f9252809f16ac3a6403d862e1c4a007c05b186200f40078997062e001437989530cf60b2c4ec403d80ca003c027800514561bcc33d806721921a7c97c803d096a126c2c14067800a1bcc6188953158a019c630403d800a1bcc01e81c1077d00f600180050de604341d280731862009c01e92fc80e700143798c3112a62a0458c8067862e0b2a027c003009e0014379810d074a0ecc0339079017237c408840678022019c03985e3158901ce00286f31862254c18b85e305963182035d2f91839019e8658004809f000c00286f3021a30c44a98c911582013c30b8c93014e432c62e404f80060014379810d074a0ecc904804f01710196002805b0de6272c1dd868b28ed00fe06c819e807b188464c4023a56a0012007d31d000b30c4035803f17de01dc08e8065001e0a640338b77158200f464785df0022001c5328023000a320c015c2e7005500f65f7806500ee0474007829900d6019c5608b1d0636183c9de86351c9a167c13a8799072200f49db402380d62fbc01f8077023a003c14c806700ca2ddc92b8ac0801f01940078b1d00ea008a007c02300ca01e4007807500e501e60328bef007e07e45bb402380ca2fbc08e806b00ce278a007c07700ca2fbc00781f91581003e01f8077004601e45f785df00220c64032811d00d6193c8ee88ef001d01e60328bef13ca07e46474023863201945f78077023a01ac2e093bd04ea0e449a087b10f56081442287b702a6409c09683b5076e278c560848b037206840114065800601ac5f7811d0da6016c8c680650bae1c044f24065800601ac5f7811d0da6183c02d88bb00ca463438085d714cd019603c8bef007e0474035805b0dee183c350820b0bae17940328011024a2de203ccbef007e01dc08e806b00b61b4c30788bb0dee2a045778a2700ab015491c407780de2fba03ac1f917dd01ce0038a6480e3116423e406b97de04748a68bef00d6001c01f806f0bc2176c5bb8ac114ca30c464786a7062e167c03889e305da49fc08f92710f721ed411b861d10521e947cf93270d8e0d8c62e407197de01bc03585e11582001c532803f18620c5c14c8015163901ae01f8b5f185a03941028bef00d601c403982ed00de3494540407397de07e4037899680e3001c0378a1680d730c45f781f9000e01ac47a8a6913d2037404f87b9107e0bac1db9201201a06e424581990eca0c84433921702c615cc62f406b97de1a9c0fc800700d6027c4c7927f24e2054c3db861d040a0292035cbef03f2001c176898f01ba20fc3299200807f01ac038819517de0474001807100d60e7c3a88c93007e4e3c560403f83b601ac0388b1d000e29945f78c310d420e7c15f87a3104e20f42ed928f01a21b1c8069201191e08dc099803f0a8618748d58c5c80e32fbc1cf812b06ee016c5df81e1040501ae207839500b501a60a980e31b36087408a403b8d5a403401d90ad0dda033c1a640678b3201d202cc61d0c46050202ac797203e3e7c3db80932019014e06c814e807f1aac27686ee807b0c6c3d687b110521e94422901306c6106462e403781b200da01cc6f700b500de31880358ff21fbc0c5819100c20d22015c60f193d0096692865323f100562f380110bb61a842f780151706008c40284191a6e2dc43d687b110521e9442283630d8d008e94789a30f46187404740158bb60054402928f134600863d286532035005669b87210f62194c422812c801f003c002c053076a1714002400f8d421b0c173800f058a00544d18c9b078e122c00fc0d90372053a00ac2370b8a0abc10291f8801f1b0c69b93410f5a08143d29291055d00163dc87a5251d000e0078021088a0084007807b00461b9436e86990d3a4c240018419082e007c11e8fcf0aed000e010800f002a000c36e86e30cd601ec01580230d361a640028e231cb239a471d86570b3a099466385af1ba50016010800f002a000c36e86e30cd601ec011869b0d32020c33c800f004a001433f80350a02005400186dd0dc619ac33e85591f86181418a403580460084007802500f61a7490586990aee37049164025801e008403d801500061a6436e86e30cd6008c01a84e705a60094a448577245a01e434d849b018e007c08b4035801e0084015842b0046005400188bd016a35646a6802504ca097c69e856d1a7d00ae007844300430084a554023802a000c37186dd0cce0054007869b0cfa19e434c8e3304be174c08b4021802a000c571401f802a19f433c93d8802b003c00a8265003e00ac00784450886008c00186dd0dc619bc34c802118ae370c32b8dce8047000c36e86e30cde00ac7098e550cae5322010c69b0d3216bc622401f802a003c00880350306007c6aa84331192353200fc015001e00e437180030dca00dc16082b901c2007c01586dd004600848c9858680471a6434d8c451ba2)))) (q (q (ReplayFast.packedGroup 6 0xc41e18d25008e0b9c30782db193e023a015c063000e012402a804300561b6c034405580ba016c29e808300ed00ae018829900ae01d410593411a4a016c0158066809b001c024403b862e1ab464d4035a30601b2016c6212112418498c400f9ffa429c00380810a86390c1bb800f2812205c03f8193006a00b4026909700a900d604b90390f2e00ec92a8034812f00bc197408181020be42a683a1076102061e785f905f21bec13c849b150901be0408ff4801f3ff41d086fb038604640ed839f035a003c6f693ab214e01bc38883a8812713cc41f4091800e28ea047c06d002a01d2008c50b002102362f18010800b117c00240898ab20012042c4db0009020e36a800480ff003c10d4079a5fe19cc0fd402f86320c5c01a4009801200ba03ac00918890166004805880df00244af406d80123132034c00903a5019e004835280cb0024611406380122daa02ec00917f101560048a2e809b002451040498012296a023c00918a501160048ab8808700244ea403b80122d0201bc00918b500d60048a8a8063002458a402d801229f2012c00918ad00562ec8010802714d40024009802607e400440138026311c02d802500120a640168013161e0c640378055023a2ac451580151885009602d800f0011006606c82c900d9002602d806f004a00240288c59157604740348395003206aa012c009004a06ac1ca811c804b047400486a100a200b40188153040a01bc55b802514fd00c6016805101ba1eb441f92010c3a46a413a8f9502a608140d78b12801300b400989cf188e00c45b1806f00aa2ac408e831700b600d462182ed24fe176c8b780090f7100d608d80748063016c9c7805b00262c3c623802d0062404c413839f03b60afa018c0550026016c8668b3726f6501c1a0402d80b60474003802d14b200c41ca81ab00de284c00c8a4e8063001c0098a52805b004c02d80510431004e016806f0026047402d86d300ee04ac2d580630bc21a8c0188c58805b004c08e805b0da601dc2f08b12802f14cc0024013842e01bc00b8013005a082c2f085d7067a4c9419687970f36394c01a8ae718262cfc7ca93e9069a42b429e83a71aa100d60d880130bc216ac3518031162500b6009802c802f26a403780130b56178402289a500622672009c06f0b56015408e805b0c1e049437b84bb0bae235ca1940098d4e20a480987a5062200c492b811d0bde3fb41a681bf09da004c1db87b70f6a1ef43c28f9f025a122c01a815f02ca04d48008009002e461c28f84d90fe6155a004c48b059e05cc3a487710eea1de484390490e7e1f8c3fc82850aae18c46ba853d0a3e1784328880301be16540048099042a0a8a01ac48b059e13b40df8036802720a480986a70f4a0d340df8fed02c600d493880d900264bac3ba876500b9004e00989fa806b20a480986a70f4a0d340b184ed037e3fb492b811d0bde0b3c2458035076a1ed401bc0370aae1fcc5cd90852a1100de24582cf09da06fc28f8803230e4f6c2f0950d0e9216543bc403589160b3c06c80351ae900c608e85ef0d4e0c6c02380430f4a4fa41a68819007600c403f90ad0f520b3c3d887ab108a1edc81383b5091600da01dc6a700861e949f488290636404c023925700761e941a685210a4a45bc92c880301b2058c0f78c5f1ce64baa021c7ad107e010c85690270a420012023c047000a01243d6883f26c242b2024c047000a0c6c35387a527d2170c2e288030a4a01fa023c31b0d4e147402188290f4a404c9f4834d0b86171440192fd00fe13ac0b18150808704743d687b9107e42b47ca83b7204e04b40c982750382150c30e853500b61a449b786070dbe1b9c021403b86364fa41a6803b076a0edc06c82c702c6317c3b18761210a41cc3a48d510192004c4fd935c80770c6c3db87b50f563e7c19a803b0561006602d811d0bde00642ed80470062064c9e0804d204e150c29a86910bde012430e806504ea181c36f91a90bb60134813854300b64fdc2f091cf166d01963298720809b1a9c41e883f108a1eac3d287bf274d012618d85db0d4e1bb497f89a3107a20148f04047823a006435380470dda49c42f0883f05da2c3c00381f901ba261a023c61d0ca645bc2a18901267e17845879393010900c603f90ad0f561edc94640198bc2311c58b805b02a607e41028019215a064c9e08c250062275c1768d2b009a1e0c52e40198f5a1eac06e87b724fe0062007c6fb001e091402380890c32019485380492306054c058813e8093089c007cbbf073e0e740ed82ff28120e2c37d8499000e0ecc041800f080601240e9877b00f2019c09d809b060e076c37d822a8107019408e81db0df612641cf839d000e0bfc041877700ce502409d8065177e0cfc1c5895f011a215496283a8811b2efc1c58bee810711149bd407d9b46449203dc621076a49c43db87bb0ce2202438a838480cf0e9403388348007000c08640798006376203bc003231901d6001875080e7000c9c5406780060aca02ac0110bca0152007c00f03550156007801100aa001c5b18a530006019c08e805b1562311c4e78b0f03aa01cc3db90f724fe1d446214073a03e1eac15f88e51f2a1b8414d94250b0d01b624581a280cf0474369800300b64634a5a4055801e00442af8219188e255c03388310f7e20943cd8827203e06ac558939b076e) (ReplayFast.packedGroup 6 0x2e01c9233097648c40538040800300043128025156a18740058013004a00043118ab6801700040128623156e0094000862500162ad2000c0070036000431286230c3a295c027860f003e48cc04d401f80360004311804f0c4a295c005c60f0072170430e800b0cc9006e01e8001000e00c4490801b0c46007c530805b0272004403784f30a861ee41db81c10141007e00080070036189452b85c10072183c134401b800218940038a570c46187452c80138c1e48cc02d400d80563c42000c065001a018400980010b1e0c5c31586230c5a1aa400f939b0166014c3db881d09de00f4055400d80020c5c31680651fda00ec3d187a5203e1ee491b800d0769004e000831724721e5c3cd85c51fd9002e247908108460fbc30240018016000430e862300ba1894034860f00c6004c00d8067007b00bc02d401b8b82139c04a401380ba183c91980db00a9002e00086230c4a015c025861d235209d400587971ca63e54021400b81ee48da000c5c10016004c18b879706221e6c0008fec8027015c91b820523720c52000c6a90c5a18ac00080610b8e08e4009939b0f7220fc1db83b5201a0bac0dc83170ade006c80087970e1213bc28f819e8037056c0d14013862e1e8c38c87a5203e207442287b9246e400407e900d076e0ed410481b905d606640cd87e309a6135c2b785568017000418b86250c4618740098fed0f4a002c3dc8b2b16520ed401c860f2145004e18b862b0c5a1aa42e380130f5a1eac18887a50f6e4e6c1db83470035004e354862d0c56000403085c7007a00c402289311f2a004c14d916e808b1aa4316862b000201842e3803d062e1894311861d00f640340098b2b1652011401c860f214601f2009c543062e42b498a81930f6e20749d084cf00250116595807f163500f618b832d007a219c9698d2b0f2e06e41758e530e120404277818d038e067c29490ad161d006e18b87ad0f621eac1888803108a1edc80080fd201a0edc00d83b480171e8c3d2901f0f561ee40d240018c4a188c30e80010016017404480468017015c02591dd0089000618b86230c5a1aa4036805f0002002c051834f10ce1e9410987b90eda4d0c1da406d8c3a188c31280af015a01b418b862b0c5a1aa400f8fed2736171c09980b30a86014c3db881d099e1402029c3b700a60ed2057c3170c4a18ac311862d0d52187405780b081674964029916e815f015c01880891232218c05740b1806202c405991dd123621a405740b38062240c0578970816300c44bd8909015f007c89240ad815a31ec4ef91dd18dd02b602b808913b502ae35480ab0c46187461080891391014e0db8052803f1c643d288450f721bbc1db801f076902ae18b92390f2e1714913407b862e20f441f8845203e1e943df88eb065d00d601a807a806700cc03d40a7a38e01ea038c26500f500c6018807a801b163c0538207041a0364055820b062e1ab40568061001a0d3c4d187a30c4618943ea881d05e63ab43c687950e1e16bc00a8e0d0fc215bc28f85410eb201c2056c0d9014e06e418b814f02fe465c3b2856f107a20fc0e5901f0f4a247a055c1b9062e1ab4245854b240220f441f901f103a1e94800939b02b606743b18c5e814f163c18b86ad25a640341e38ff5221a4964103820b041a20f411d81b701b2407c8008347033a1e3c2ea82f2803300f4969886710e234ac0dc805f0031025621380bf0129029662c85d5188d028603a858680f701ec02d409f80d601dc048c07500b500260048090800b41c4002409d8206001204dc0090801026673e8004812f4ae4002408fa50a0012045c67b000902265c68004810f3f2c0024085a1920012040d2f9000901fe80a800480f71b4400240779ff2001203ac6f3000901ce35c800480db1adc002406b8d6a0012034c0091709019e0048b5c80cb00240d54063801222c202ec009170d01560048b7a80a3002451d404f801228fa026c0091471012e0048b94809300245074047801226aa022c009135d010e0048af68083001433d812e806f0014865806a806b001413281a88067001412d8261010d00c61c68004805f432c002402b80120eaa013c00525f202fc25e87e4804b4ad4002401780ae049a007c13114a500160028009801e016a002c037000e00bc0218031005600cc02380030dfa184c0458049074a01740318025001214f4013806d002e001441e814b0069001602480170f6e20f400240178c260e943d582bf1a6e076413a841b28fd00162cf86130da60ed41db82e7038200d41cd8089010a027400b800500e500d603294170d5644ba019c03500ea00943108063005e01240188043074a0234019841900ca1aac025403580c600bc0128049006201740218319074a186403d82e7037a0712017c063004a0bb40268031063234940fd82050416011c8dc8074804b00ac0124009809a00ac0178031004a00dc0d580450d5a016c2b58035074a014402782e705de010413a8055008e00240e8805983824bf2020c39126821eb43d580410f4a1edc9cd902b076d01563098a0300b2401a027d2e10e420894922804704ea0ccc03640358086129c02782ed24d600d2028c6ad074a0a6415390b50f2e07047cf879b1ca607448cb8dca806b01d41028225008e184401a402b80b600ac02a80428057001c024805100ea1bdc031802b0416)) (q (ReplayFast.packedGroup 5 0x94002800d00ca002400991b912b6245498289268027003402d94770d16025a006c009000a001c490802500ca016c017896112ae25342b589271092254418b86ad00320074935820d203e202448a9001010e256c0da85d502de00b4590844d01f207aa004c95d000b001c0128009001a00f400b805b00ea004c03a8abb062e1e8c80f832d040a2024612813918b205646278023014a009c8dc8005011e055462a8643062a186471892831d920a7c4eb4017801a2aec01e801f184900360068ab70012019403d92010002027c625400d8012005c032800d00b6006c0e0815b005201ec9008021273500a6017806515561aac53f80292112188403c883d03be2652014c02f155601d40328ab5010e26541768e5d1a4a150c10580290b11006e004806500b600bc1db91190f721e9404f801a80532ad40148ab080372acc4918c1c801b016c004801700ca01d40178081004e003418b807b232e0b2c60e400d80ca05644438ab3000244640aa81c102b605a40508f111ae23c72004c017003600240e0803d00b6021434f800d14ba0194019861d25f900ce52e815f02b20d140aa809f14aa00040158f12801b006c1a2802b00b60564004801b068a00f40aa81c11e2204e401d8a6314c2446401b4009807a016c00d8345002e04640ac800902aa0ea2004c00900ea1292004c00900b600bc0ac801b068a055409c8011068a0032004c05b005e0044004815900360d1400b811914c2008c0aa8c1d00ce023452f8035039e00cc0bc82ed131900460088a4c8013016c017801b013e0104004802314e9002600d805b005e027c020804300020dc40048087007d010e04f81c100464bec004404194f629cc53080010272024c880401b804a284a00bc01b004a001c509805b005e001c012801b002e295c52e8a1514b22934844883f0f4a3984512401780b6021c00d8127000e005c00d804300b617540204043809a264453782ed00b602140208073044a2862020c085010201cc53a8051007e286a01dc007004a012409c8066802f001c032801b004a284c01d801b002e016c040803f807e0bb44c5403f844a295201dc01b14b900a630885990052050c9c04017802e006e032803d0076006c0128ab715561aac53f83d5054e09d43cb901f1f3e1edc3769089232e49fc30e8ab5156651fc4ca403b8036009455d401b8036019200fce61162d006e80087970f36016c017818f00b615ac800901f0f6e1e5c3cd8f9f184a3084462939b021e1ab480692011fde465c00d81370aa2147c167918702e5006e800901f0f6e1e5c3cd8f9f2736043c8069201026e122c16783b5007e0eda009c06b00ed) (q (ReplayFast.packedGroup 3 0x6410584d10012245200cc00125da4c1a00bc039011600c44a8400f800a00e404580130016004418b8065001e309489287a3203e48e408489d68027004400680310016255c032800f188d0046012800d156200140128abb0d52000400a80251576019402d80592099003e000933c8017016c00280570016003c2018031124200bc008802500563e12005c05b000a01fc0188921004a01940138081097628ac005809d240a4b5c32e9203025e464c0e080710e223b2c4c2898701522632006c057000900260418098800b00c400289610012016c2b58065000a001c4908013004a0034102801912220bb46928930801b) (ReplayFast.packedGroup 2 0x1c006809f0002000c0188958800700046278c3f00ca002c0128ab3267a1874001808913a2082c433805b027200bc60e400380ca00045598c3f0016312c18a926b13a20244001400180260054009858f00220014018800b001e005c4b0800110e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35650 : (runProg 6 (evenMask 217) (s35650,get4 s35650 0) p35650).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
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
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h42 h46 h52 h64 h78 h79 h84 h93 h99 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s35650 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3794,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z856 65),(R Z5306 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1754,(R Z5732 u102 102),Z1754,Z1754⟩,⟨Z2761,Z6476,Z2761,Z2761⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4311 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,(R Z5423 u93 93),Z1046,Z1046⟩,⟨(R u7 Z1981 7),(R Z5816 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2953 121),(R Z6744 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4672 u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1220 84),(R Z5525 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2238 u108 108),Z5998,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3319,Z7158,Z3319,Z3319⟩⟩,⟨⟨Z584,(R Z4902 u127 127),Z584,Z584⟩,⟨Z1432,(R Z5637 u127 127),Z1432,Z1432⟩,⟨Z2500,Z6224,Z2500,Z2500⟩,⟨Z3522,(R (R Z7765 u28 28) u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3841,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z899,Z5325,Z899,Z899⟩,⟨(R u99 (R Z1813 u67 67) 99),(R (R Z5758 u42 42) u106 106),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2827,Z6524,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z302 7),(R Z4407 u93 93),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1088,Z5451,Z1088,Z1088⟩,⟨Z2030,(R Z5834 u127 127),Z2030,Z2030⟩,⟨(R u57 Z3019 57),(R (R Z6852 u31 31) u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4789 u42 42) u106 106),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u121 Z1270 121),(R Z5568 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2299 46),Z6056,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3353,(R Z7392 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z681 78),(R Z5227 u93 93),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u126 Z1544 126),(R Z5656 u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2547 121),Z6302,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3884,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z941 u20 20),(R Z5352 u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u99 Z1845 99),(R (R Z5775 u42 42) u106 106),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2864,(R Z6572 u31 31),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4516 u42 42) u102 102) u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1128,Z5482,Z1128,Z1128⟩,⟨Z2076,Z5857,Z2076,Z2076⟩,⟨(R Z3069 u127 127),(R Z6897 u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z517,Z4831,Z517,Z517⟩,⟨Z1339,(R (R Z5586 u93 93) u127 127),Z1339,Z1339⟩,⟨(R u46 (R (R Z2370 u14 14) u42 42) 46),Z6122,(R u46 (R (R Z2370 u14 14) u42 42) 46),(R u46 (R (R Z2370 u14 14) u42 42) 46)⟩,⟨Z3412,(R Z7589 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z758,(R (R (R Z5258 u42 42) u102 102) u106 106),Z758,Z758⟩,⟨Z1635,Z5678,Z1635,Z1635⟩,⟨Z2613,Z6356,Z2613,Z2613⟩,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4224,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1007 84),Z5387,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1919 u102 102),Z5793,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2920,Z6664,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4583 u42 42) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),Z5504,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2126 121),Z5958,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3203 126),(R (R Z7005 u31 31) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z551,(R (R (R Z4867 u42 42) u106 106) u127 127),Z551,Z551⟩,⟨Z1384,(R (R Z5610 u42 42) u106 106),Z1384,Z1384⟩,⟨(R Z2449 u79 79),Z6176,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3470,(R Z7684 u108 108),Z3470,Z3470⟩⟩,⟨⟨Z804,Z5283,Z804,Z804⟩,⟨(R u1 Z1677 1),(R Z5701 u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u52 Z2677 52),(R Z6414 u31 31),(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3803,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z881,Z5310,Z881,Z881⟩,⟨(R Z1762 u106 106),(R Z5741 u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2769,Z6492,Z2769,Z2769⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4341,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1053,(R Z5428 u93 93),Z1053,Z1053⟩,⟨(R u7 Z1993 7),Z5820,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2957 121),(R Z6760 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4709,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1224,(R (R Z5540 u93 93) u102 102),Z1224,Z1224⟩,⟨Z2250,Z6012,Z2250,Z2250⟩,⟨Z3323,(R Z7217 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z594 u108 108),Z5196,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u84 Z1437 84),Z5641,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2504 u110 110),Z6240,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3531,(R (R Z7787 u31 31) u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z904 84),(R Z5334 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R (R Z5762 u42 42) u106 106),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2840,(R (R Z6536 u28 28) u31 31),Z2840,Z2840⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4420 u93 93) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1103,(R (R Z5463 u102 102) u127 127),Z1103,Z1103⟩,⟨Z2044,Z5839,Z2044,Z2044⟩,⟨(R u57 Z3029 57),Z6884,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u78 Z477 78),Z4806,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R Z1282 u93 93),(R Z5573 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2308,(R Z6064 u28 28),Z2308,Z2308⟩,⟨Z3372,(R Z7491 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z5237 u42 42) u106 106),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1600 u79 79) u93 93),(R (R Z5662 u102 102) u127 127),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2556,(R Z6310 u28 28),Z2556,Z2556⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4009 u42 42) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z947 84),(R Z5362 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1870 u108 108) u116 116),(R (R Z5779 u42 42) u106 106),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R Z2875 u127 127),(R (R Z6588 u31 31) u108 108),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z334,(R (R Z4556 u42 42) u106 106),Z334,Z334⟩,⟨(R u7 Z1139 7),Z5489,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2080 u102 102),(R Z5861 u127 127),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6916,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z523,Z4847,Z523,Z523⟩,⟨(R (R Z1362 u28 28) u31 31),Z5590,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2407,(R Z6132 u28 28),Z2407,Z2407⟩,⟨Z3422,(R Z7594 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z5268 u42 42) u106 106),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1640,Z5687,Z1640,Z1640⟩,⟨(R u99 Z2651 99),(R Z6364 u28 28),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3637⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4241,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1017 84),Z5394,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1923,Z5799,Z1923,Z1923⟩,⟨(R Z2927 u116 116),Z6686,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u71 Z365 71),Z4599,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1184,(R Z5508 u127 127),Z1184,Z1184⟩,⟨Z2190,Z5970,Z2190,Z2190⟩,⟨(R u126 (R Z3210 u110 110) 126),Z7042,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z559,Z4884,Z559,Z559⟩,⟨Z1390,(R (R Z5614 u42 42) u106 106),Z1390,Z1390⟩,⟨(R (R Z2453 u79 79) u127 127),Z6188,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3488,(R (R Z7701 u31 31) u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z817 1),Z5289,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),(R Z5706 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 (R Z2689 u20 20) 52),Z6432,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3823,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z886 u20 20),Z5315,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u99 Z1793 99),(R Z5750 u102 102),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u126 Z2803 126),(R Z6500 u31 31),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4367 u127 127),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1072,Z5437,Z1072,Z1072⟩,⟨(R u71 Z2012 71),Z5824,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2961 121),(R Z6808 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4769,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1228,(R (R (R Z5546 u42 42) u93 93) u106 106),Z1228,Z1228⟩,⟨Z2260,Z6026,Z2260,Z2260⟩,⟨Z3331,(R (R Z7261 u31 31) u108 108),Z3331,Z3331⟩⟩,⟨⟨(R Z598 u108 108),Z5202,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5645,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u57 Z2512 57),(R Z6256 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3548,(R Z7845 u108 108),Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z35,Z3864,Z35,Z35⟩,⟨Z909,Z5340,Z909,Z909⟩,⟨Z1831,(R (R (R Z5767 u42 42) u106 106) u127 127),Z1831,Z1831⟩,⟨Z2848,(R Z6552 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z311 7),Z4448,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1118,(R (R Z5467 u42 42) u106 106),Z1118,Z1118⟩,⟨Z2055,Z5845,Z2055,Z2055⟩,⟨(R u57 Z3033 57),Z6888,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4816 u42 42) u93 93) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5577 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2336,(R Z6086 u108 108),Z2336,Z2336⟩,⟨Z3380,(R Z7518 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5245,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R Z5666 u42 42) u106 106),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6332,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4041,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z958,(R (R Z5375 u42 42) u106 106),Z958,Z958⟩,⟨Z1883,(R (R Z5783 u42 42) u106 106),Z1883,Z1883⟩,⟨(R u52 Z2884 52),(R Z6600 u31 31),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4564 u42 42) u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1158 71),Z5495,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),(R Z5865 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6973 u31 31),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R (R Z4859 u42 42) u106 106),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5597 u127 127),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2415,Z6148,Z2415,Z2415⟩,⟨Z3428,(R Z7639 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u78 Z795 78),(R (R Z5272 u42 42) u106 106),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1653,Z5693,Z1653,Z1653⟩,⟨(R u99 Z2659 99),(R Z6386 u108 108),(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3665⟩⟩,⟨⟨⟨Z182,(R Z4252 u127 127),Z182,Z182⟩,⟨(R (R u84 Z1021 84) u116 116),Z5408,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u46 Z1929 46),Z5805,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u57 Z2939 57),(R Z6700 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4627,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1203 u20 20),(R Z5514 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2212,Z5980,Z2212,Z2212⟩,⟨(R u126 Z3301 126),Z7071,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z570 u28 28),Z4891,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1421,Z5619,Z1421,Z1421⟩,⟨Z2459,(R Z6196 u28 28),Z2459,Z2459⟩,⟨Z3500,(R (R Z7733 u28 28) u31 31),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z840 65),Z5298,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),(R (R (R Z5711 u42 42) u102 102) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2735,Z6448,Z2735,Z2735⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z891 84),Z5321,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u99 Z1799 99),(R (R Z5754 u42 42) u106 106),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u126 Z2816 126),Z6516,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4393 u93 93),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1076,(R Z5442 u127 127),Z1076,Z1076⟩,⟨(R u71 Z2019 71),Z5828,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6843 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z440,Z4778,Z440,Z440⟩,⟨(R u57 Z1242 57),(R Z5551 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2266 u42 42),Z6044,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3339,(R Z7283 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z632 78),Z5216,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1473 u31 31) u61 61),Z5650,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u121 Z2538 121),Z6284,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z932,Z5346,Z932,Z932⟩,⟨(R u52 Z1835 52),(R (R Z5771 u42 42) u106 106),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2855,(R Z6560 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4473 u42 42) u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1124,(R (R Z5471 u42 42) u106 106),Z1124,Z1124⟩,⟨Z2064,Z5853,Z2064,Z2064⟩,⟨(R u121 Z3048 121),(R Z6892 u31 31),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z503,(R Z4823 u93 93),Z503,Z503⟩,⟨Z1328,(R Z5582 u93 93),Z1328,Z1328⟩,⟨(R Z2346 u110 110),Z6110,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3386,(R Z7568 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z714 7),Z5250,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R Z5670 u42 42) u106 106),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R Z2608 u116 116),Z6348,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4199 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z999 84),(R (R Z5379 u42 42) u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1897,(R (R (R Z5787 u42 42) u106 106) u127 127),Z1897,Z1897⟩,⟨(R (R Z2902 u54 54) u64 64),Z6626,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4576 u42 42) u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),Z5500,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2105 u42 42),Z5869,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u126 Z3197 126),(R (R Z6992 u28 28) u31 31),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z546,(R (R Z4863 u42 42) u106 106),Z546,Z546⟩,⟨Z1374,(R Z5601 u102 102),Z1374,Z1374⟩,⟨Z2428,Z6166,Z2428,Z2428⟩,⟨Z3443,(R (R Z7656 u31 31) u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u78 Z799 78),Z5277,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1657,(R Z5697 u127 127),Z1657,Z1657⟩,⟨(R u52 Z2669 52),Z6404,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3690⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4276 u42 42) u106 106),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1027,(R Z5414 u127 127),Z1027,Z1027⟩,⟨(R u46 Z1939 46),(R Z5810 u127 127),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u121 Z2949 121),Z6733,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4649,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1213 84),(R Z5519 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u99 Z2230 99),(R Z5990 u28 28),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u126 Z3305 126),(R (R Z7128 u28 28) u31 31),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z577,Z4896,Z577,Z577⟩,⟨Z1427,Z5627,Z1427,Z1427⟩,⟨(R u46 Z2467 46),Z6212,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3506,(R Z7743 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z849 65),(R Z5302 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1735,(R (R (R Z5715 u42 42) u102 102) u106 106),Z1735,Z1735⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6456 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3795,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z859,Z5307,Z859,Z859⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5736 u102 102),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2764,(R Z6478 u108 108),Z2764,Z2764⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4315 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1047,(R Z5424 u93 93),Z1047,Z1047⟩,⟨(R u7 Z1986 7),Z5817,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2954 121),Z6749,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4681,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u84 Z1221 84),(R Z5529 u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2247,Z6000,Z2247,Z2247⟩,⟨Z3320,Z7191,Z3320,Z3320⟩⟩,⟨⟨Z586,(R Z4903 u127 127),Z586,Z586⟩,⟨Z1433,Z5638,Z1433,Z1433⟩,⟨(R (R Z2501 u108 108) u110 110),Z6230,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3527,(R Z7771 u31 31),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z901 84),(R Z5328 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R Z5759 u42 42) u106 106),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2830,Z6530,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z303 7),(R Z4411 u93 93),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5452,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2036,Z5835,Z2036,Z2036⟩,⟨(R u57 Z3020 57),Z6858,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z467 78),Z4796,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u121 Z1271 121),(R Z5570 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2300 46),Z6058,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3355,(R Z7413 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z683 78),(R Z5231 u93 93),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5659 u102 102),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u121 Z2548 121),Z6304,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z942 u20 20),(R (R Z5353 u42 42) u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u99 Z1848 99),(R (R Z5776 u42 42) u106 106),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R Z2872 u127 127),(R Z6580 u31 31),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4519 u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1129,Z5483,Z1129,Z1129⟩,⟨(R Z2077 u102 102),Z5858,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z3071,Z6898,Z3071,Z3071⟩⟩,⟨⟨Z518,Z4833,Z518,Z518⟩,⟨Z1340,(R Z5587 u102 102),Z1340,Z1340⟩,⟨Z2401,Z6126,Z2401,Z2401⟩,⟨Z3413,(R Z7591 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z764,(R Z5262 u102 102),Z764,Z764⟩,⟨Z1637,(R Z5679 u127 127),Z1637,Z1637⟩,⟨(R u52 Z2617 52),Z6358,(R u52 Z2617 52),(R u52 Z2617 52)⟩,Z3632⟩⟩,⟨⟨⟨Z141,Z4229,Z141,Z141⟩,⟨(R u84 Z1008 84),(R Z5389 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1920 u102 102),Z5794,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2924,Z6672,Z2924,Z2924⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4584 u42 42) u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),(R Z5505 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2128 121),Z5962,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3204 126),(R Z7031 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z553,Z4869,Z553,Z553⟩,⟨Z1386,(R (R Z5611 u42 42) u106 106),Z1386,Z1386⟩,⟨(R (R Z2450 u79 79) u127 127),Z6182,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3471,(R (R Z7688 u28 28) u31 31),Z3471,Z3471⟩⟩,⟨⟨(R Z809 u79 79),Z5286,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5702,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u52 Z2678 52),(R Z6416 u31 31),(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3806,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z882,(R Z5311 u127 127),Z882,Z882⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5744 u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2770,(R Z6494 u28 28),Z2770,Z2770⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4343,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1056,(R Z5429 u93 93),Z1056,Z1056⟩,⟨(R u7 Z1997 7),Z5821,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2958 121),Z6782,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4716,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1225 84),(R (R (R Z5542 u42 42) u93 93) u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2251,(R Z6014 u108 108),Z2251,Z2251⟩,⟨Z3324,(R Z7239 u31 31),Z3324,Z3324⟩⟩,⟨⟨(R Z595 u108 108),(R (R Z5198 u42 42) u106 106),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u84 Z1438 84),(R Z5642 u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2506 u108 108) u110 110),Z6244,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3545,(R (R Z7791 u31 31) u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z905 84),(R Z5336 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1818,(R (R Z5763 u42 42) u106 106),Z1818,Z1818⟩,⟨Z2842,(R Z6538 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z308 7),(R Z4428 u102 102),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1105,(R (R Z5464 u42 42) u106 106),Z1105,Z1105⟩,⟨Z2047,Z5840,Z2047,Z2047⟩,⟨(R u57 Z3030 57),Z6885,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4807,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1288,(R Z5574 u93 93),Z1288,Z1288⟩,⟨Z2310,(R Z6068 u31 31),Z2310,Z2310⟩,⟨Z3373,(R Z7503 u31 31),Z3373,Z3373⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5241,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R Z5663 u42 42) u106 106),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2560,(R Z6312 u28 28),Z2560,Z2560⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4011 u42 42) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z948 84),(R (R (R Z5363 u42 42) u102 102) u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1871,(R (R Z5780 u42 42) u106 106),Z1871,Z1871⟩,⟨(R Z2876 u127 127),(R Z6590 u31 31),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4560 u42 42) u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),Z5492,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2081,(R Z5862 u127 127),Z2081,Z2081⟩,⟨(R Z3119 u116 116),(R Z6950 u31 31),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z529,(R Z4848 u127 127),Z529,Z529⟩,⟨(R (R Z1363 u28 28) u31 31),Z5591,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2409,(R Z6136 u31 31),Z2409,Z2409⟩,⟨Z3424,(R Z7596 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z5269 u42 42) u106 106),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1641,Z5689,Z1641,Z1641⟩,⟨(R u99 Z2655 99),(R Z6368 u31 31),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3641⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4243,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5403,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1925,Z5800,Z1925,Z1925⟩,⟨Z2928,Z6688,Z2928,Z2928⟩⟩,⟨⟨(R u71 Z366 71),(R Z4620 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1196,(R Z5509 u93 93),Z1196,Z1196⟩,⟨Z2193,Z5972,Z2193,Z2193⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7043 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z561,Z4887,Z561,Z561⟩,⟨Z1391,(R (R Z5615 u42 42) u106 106),Z1391,Z1391⟩,⟨Z2454,Z6190,Z2454,Z2454⟩,⟨Z3489,(R Z7723 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z823 1),Z5290,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R (R Z5708 u42 42) u102 102) u106 106),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u52 (R Z2690 u20 20) 52),(R Z6434 u108 108),(R u52 (R Z2690 u20 20) 52),(R u52 (R Z2690 u20 20) 52)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3824,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z887 u20 20),(R (R Z5317 u42 42) u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u99 Z1794 99),(R (R Z5751 u102 102) u127 127),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u126 Z2807 126),Z6502,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4368 u127 127),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1073 u93 93),Z5438,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u71 Z2013 71),Z5825,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2962 121),(R Z6830 u31 31),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4770 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1232,(R (R (R Z5548 u42 42) u93 93) u106 106),Z1232,Z1232⟩,⟨Z2261,Z6028,Z2261,Z2261⟩,⟨Z3333,(R Z7264 u31 31),Z3333,Z3333⟩⟩,⟨⟨Z599,(R Z5207 u127 127),Z599,Z599⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5646 u127 127),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u57 Z2518 57),(R Z6260 u31 31),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3550,(R Z7850 u108 108),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z910,(R Z5341 u102 102),Z910,Z910⟩,⟨(R u52 Z1832 52),(R (R Z5768 u42 42) u106 106),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2850,(R (R Z6554 u28 28) u108 108),Z2850,Z2850⟩⟩,⟨⟨(R u7 Z314 7),(R Z4468 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1119,(R (R Z5468 u42 42) u106 106),Z1119,Z1119⟩,⟨Z2056,(R Z5846 u127 127),Z2056,Z2056⟩,⟨(R u57 Z3034 57),Z6889,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z493,(R Z4818 u93 93),Z493,Z493⟩,⟨Z1316,(R Z5578 u93 93),Z1316,Z1316⟩,⟨(R Z2342 u110 110),Z6100,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3382,(R Z7530 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z5247 u102 102),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1606,(R (R Z5667 u42 42) u106 106),Z1606,Z1606⟩,⟨Z2596,(R Z6334 u108 108),Z2596,Z2596⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4043,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z969 u67 67),(R (R Z5376 u42 42) u106 106),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1893,(R (R Z5784 u42 42) u106 106),Z1893,Z1893⟩,⟨(R u52 Z2885 52),Z6608,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4567 u42 42) u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1161 71),Z5496,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2097 57),Z5866,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6978 u108 108),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z543 u67 67),(R (R Z4860 u42 42) u106 106),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1368,(R (R (R Z5598 u42 42) u102 102) u106 106),Z1368,Z1368⟩,⟨Z2418,Z6150,Z2418,Z2418⟩,⟨Z3430,(R (R Z7643 u28 28) u31 31),Z3430,Z3430⟩⟩,⟨⟨(R u78 Z796 78),(R (R Z5274 u42 42) u106 106),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1654,Z5694,Z1654,Z1654⟩,⟨(R Z2661 u116 116),Z6398,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3670⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4255,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5409,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1931,(R Z5806 u127 127),Z1931,Z1931⟩,⟨(R u57 Z2941 57),Z6708,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4636,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1205 u20 20),(R Z5515 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2213 u35 35),Z5984,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u126 Z3302 126),(R Z7078 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z573,Z4892,Z573,Z573⟩,⟨(R u84 Z1422 84),(R Z5624 u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2461,(R Z6198 u31 31),Z2461,Z2461⟩,⟨Z3501,(R (R (R Z7737 u28 28) u31 31) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z843 65),Z5299,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1704 65),(R (R (R Z5712 u42 42) u102 102) u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6450,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3833,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z892 84),Z5322,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u99 Z1803 99),(R (R Z5755 u42 42) u106 106),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R Z2821 u102 102),(R Z6518 u108 108),(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4395 u93 93),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1077,(R Z5443 u102 102),Z1077,Z1077⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5829,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6844 u28 28) u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z443,Z4781,Z443,Z443⟩,⟨(R u57 Z1248 57),(R Z5553 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2268 u42 42),Z6046,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3341,(R Z7287 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z5218,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u126 Z1539 126),(R Z5651 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2541 121),Z6292,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z935,Z5347,Z935,Z935⟩,⟨Z1836,(R (R Z5772 u42 42) u106 106),Z1836,Z1836⟩,⟨Z2857,(R Z6566 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4475 u42 42) u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1125,(R (R (R Z5472 u42 42) u106 106) u127 127),Z1125,Z1125⟩,⟨Z2073,Z5854,Z2073,Z2073⟩,⟨(R u121 Z3058 121),Z6893,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z512,(R Z4824 u93 93),Z512,Z512⟩,⟨Z1336,(R (R Z5583 u93 93) u127 127),Z1336,Z1336⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6112,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3388,Z7577,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z716 7),Z5253,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5671 u42 42) u106 106) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2610 u116 116),Z6350,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3617⟩⟩,⟨⟨⟨Z87,(R Z4200 u93 93),Z87,Z87⟩,⟨(R u84 Z1001 84),(R (R Z5380 u42 42) u106 106),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1909,(R (R (R Z5788 u42 42) u106 106) u127 127),Z1909,Z1909⟩,⟨Z2907,Z6628,Z2907,Z2907⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4577 u42 42) u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1169 71),Z5501,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2121 121),(R Z5871 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3199 126),(R Z6996 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z547,(R (R Z4864 u42 42) u106 106),Z547,Z547⟩,⟨Z1375,(R (R Z5607 u102 102) u127 127),Z1375,Z1375⟩,⟨Z2429,Z6168,Z2429,Z2429⟩,⟨Z3445,(R Z7659 u31 31),Z3445,Z3445⟩⟩,⟨⟨(R u78 Z800 78),Z5279,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1658,Z5698,Z1658,Z1658⟩,⟨(R u52 Z2671 52),Z6408,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3691⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4289,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1032,(R Z5416 u127 127),Z1032,Z1032⟩,⟨(R u46 Z1942 46),Z5811,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u121 Z2950 121),Z6737,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4651,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1215 84),(R (R Z5520 u93 93) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u99 Z2232 99),(R Z5992 u28 28),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u126 Z3306 126),(R (R Z7133 u28 28) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z578,Z4898,Z578,Z578⟩,⟨(R u84 Z1428 84),Z5632,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2472,Z6216,Z2472,Z2472⟩,⟨Z3517,(R (R Z7744 u28 28) u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z851 65),Z5303,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1736 u42 42),(R (R (R (R Z5716 u42 42) u102 102) u106 106) u127 127),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2748,(R Z6458 u31 31),Z2748,Z2748⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3799,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,Z5308,Z864,Z864⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5738 u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2766,Z6482,Z2766,Z2766⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4331 u42 42) u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1049,(R Z5425 u93 93),Z1049,Z1049⟩,⟨(R u7 Z1987 7),Z5818,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2955 121),Z6753,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4683,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1222,(R Z5530 u93 93),Z1222,Z1222⟩,⟨Z2248,Z6008,Z2248,Z2248⟩,⟨Z3321,(R Z7192 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z589,Z5193,Z589,Z589⟩,⟨(R u84 Z1434 84),Z5639,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2502 u108 108) u110 110),Z6232,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3528,(R (R Z7772 u31 31) u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3858,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z902 84),(R (R (R Z5330 u42 42) u93 93) u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R (R (R Z5760 u42 42) u106 106) u127 127),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2836,Z6532,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z304 7),(R Z4416 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5454 u42 42) u102 102) u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2041,(R Z5836 u127 127),Z2041,Z2041⟩,⟨(R u57 Z3021 57),(R Z6859 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z469,(R Z4798 u127 127),Z469,Z469⟩,⟨(R u121 Z1276 121),(R (R Z5571 u93 93) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2302 46),Z6060,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3357,(R (R Z7449 u28 28) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z684 78),(R Z5232 u93 93),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5660 u102 102),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u121 Z2550 121),Z6306,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z943,Z5356,Z943,Z943⟩,⟨(R u99 Z1851 99),(R (R Z5777 u42 42) u106 106),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R Z2873 u127 127),(R Z6584 u31 31),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4553 u42 42) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),Z5485,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2078 u102 102),(R Z5859 u127 127),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u52 Z3079 52),Z6900,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨Z519,(R Z4837 u127 127),Z519,Z519⟩,⟨Z1341,(R (R Z5588 u42 42) u106 106),Z1341,Z1341⟩,⟨Z2402,Z6128,Z2402,Z2402⟩,⟨Z3415,(R Z7592 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z775,(R Z5265 u102 102),Z775,Z775⟩,⟨Z1638,Z5680,Z1638,Z1638⟩,⟨(R u52 Z2620 52),Z6360,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3633⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4236,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1010 84),Z5391,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1921 u102 102),Z5796,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R Z2925 u116 116),(R Z6674 u108 108),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4588 u42 42) u106 106) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1177,Z5506,Z1177,Z1177⟩,⟨(R Z2131 u106 106),Z5964,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u126 Z3206 126),(R Z7033 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z555,Z4870,Z555,Z555⟩,⟨Z1388,(R (R Z5612 u42 42) u106 106),Z1388,Z1388⟩,⟨(R (R Z2451 u79 79) u127 127),Z6184,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3472,(R (R Z7693 u28 28) u108 108),Z3472,Z3472⟩⟩,⟨⟨Z811,Z5287,Z811,Z811⟩,⟨(R u65 Z1692 65),Z5703,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2680 52),Z6428,(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3818,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z884,(R Z5312 u127 127),Z884,Z884⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5745 u102 102),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2771,(R Z6496 u28 28),Z2771,Z2771⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4347,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1062,(R (R Z5433 u42 42) u106 106),Z1062,Z1062⟩,⟨(R u71 Z2007 71),(R Z5822 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2959 121),(R Z6783 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4724,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1226 84),(R (R (R Z5544 u42 42) u93 93) u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2252,(R Z6016 u108 108),Z2252,Z2252⟩,⟨Z3325,(R (R Z7248 u28 28) u31 31),Z3325,Z3325⟩⟩,⟨⟨(R Z596 u108 108),Z5199,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u84 Z1440 84),Z5643,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2507,Z6248,Z2507,Z2507⟩,⟨Z3546,(R (R Z7793 u31 31) u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3862,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z906 84),(R Z5337 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1829,(R (R Z5765 u42 42) u106 106),Z1829,Z1829⟩,⟨Z2843,(R Z6548 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4431 u42 42) u106 106),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1108,(R (R Z5465 u42 42) u106 106),Z1108,Z1108⟩,⟨Z2052,(R Z5842 u127 127),Z2052,Z2052⟩,⟨(R u57 Z3031 57),Z6886,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z480,Z4811,Z480,Z480⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5575 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2332,Z6080,Z2332,Z2332⟩,⟨Z3375,(R Z7508 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z5243,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R Z5664 u42 42) u106 106),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u52 Z2564 52),(R Z6316 u31 31),(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4020,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z950 84),(R (R Z5373 u42 42) u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1877,(R (R Z5781 u42 42) u106 106),Z1877,Z1877⟩,⟨(R Z2877 u127 127),(R Z6592 u31 31),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4561 u42 42) u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),(R Z5493 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2082 u102 102),Z5863,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R Z3120 u108 108),(R Z6955 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z535,(R (R (R Z4849 u42 42) u102 102) u106 106),Z535,Z535⟩,⟨(R (R Z1364 u28 28) u31 31),Z5593,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2411,Z6138,Z2411,Z2411⟩,⟨Z3425,(R (R Z7601 u31 31) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R Z782 u14 14),(R (R Z5270 u42 42) u106 106),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1642,Z5691,Z1642,Z1642⟩,⟨(R u99 Z2656 99),Z6370,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3661⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4248,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5405,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u46 Z1926 46),Z5802,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R Z2929 u116 116),(R Z6690 u108 108),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u71 Z367 71),Z4624,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1197,(R (R (R Z5511 u42 42) u93 93) u106 106),Z1197,Z1197⟩,⟨Z2196,Z5974,Z2196,Z2196⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z7044 u31 31),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z564,(R Z4888 u127 127),Z564,Z564⟩,⟨Z1392,(R (R (R Z5616 u42 42) u106 106) u127 127),Z1392,Z1392⟩,⟨(R u46 Z2455 46),Z6192,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3491,(R Z7727 u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u1 Z825 1),(R Z5291 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R (R Z5709 u42 42) u102 102) u106 106),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u52 (R Z2691 u20 20) 52),Z6440,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3825,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z888 u20 20),Z5318,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u99 Z1796 99),(R (R Z5752 u102 102) u127 127),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u126 Z2809 126),Z6512,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z270,(R (R (R Z4383 u42 42) u93 93) u106 106),Z270,Z270⟩,⟨(R Z1074 u93 93),Z5439,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5826,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2963 121),(R (R Z6839 u28 28) u31 31),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4774 u42 42) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,(R (R (R Z5549 u42 42) u93 93) u106 106),Z1235,Z1235⟩,⟨Z2262,Z6030,Z2262,Z2262⟩,⟨Z3335,Z7267,Z3335,Z3335⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z5212 u42 42) u106 106),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5647,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2530,Z6272,Z2530,Z2530⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z915,(R (R Z5342 u42 42) u106 106),Z915,Z915⟩,⟨Z1833,(R (R Z5769 u42 42) u106 106),Z1833,Z1833⟩,⟨Z2852,(R (R Z6556 u28 28) u108 108),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z315 7),(R Z4469 u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1121,(R (R Z5469 u42 42) u106 106),Z1121,Z1121⟩,⟨Z2061,(R Z5851 u127 127),Z2061,Z2061⟩,⟨(R u121 Z3046 121),Z6890,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z496,(R Z4819 u93 93),Z496,Z496⟩,⟨Z1317,(R Z5579 u93 93),Z1317,Z1317⟩,⟨(R Z2344 u110 110),Z6102,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3384,(R (R Z7535 u31 31) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5248 u42 42) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R Z5668 u42 42) u106 106),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2605,(R Z6336 u108 108),Z2605,Z2605⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4048 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z997 84),(R (R Z5377 u42 42) u106 106),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1894,(R (R (R Z5785 u42 42) u106 106) u127 127),Z1894,Z1894⟩,⟨Z2888,Z6610,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4571 u42 42) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),Z5497,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2099 57),(R Z5867 u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6983 u31 31),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R (R Z4861 u42 42) u106 106),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1372,(R Z5599 u102 102),Z1372,Z1372⟩,⟨Z2420,(R Z6154 u108 108),Z2420,Z2420⟩,⟨Z3437,(R (R Z7648 u28 28) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z5275 u42 42) u106 106),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1655,Z5695,Z1655,Z1655⟩,⟨(R u52 Z2667 52),Z6400,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3672⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4259 u93 93),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1023,(R Z5411 u127 127),Z1023,Z1023⟩,⟨(R u46 Z1933 46),Z5808,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u57 Z2947 57),Z6713,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z386,Z4637,Z386,Z386⟩,⟨(R Z1207 u20 20),(R Z5517 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2214 u35 35),Z5986,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u126 Z3303 126),(R Z7097 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z574,(R Z4893 u127 127),Z574,Z574⟩,⟨Z1423,Z5625,Z1423,Z1423⟩,⟨Z2463,(R Z6200 u31 31),Z2463,Z2463⟩,⟨Z3503,(R (R Z7738 u28 28) u31 31),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z845 65),Z5300,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1724,(R (R (R Z5713 u42 42) u102 102) u106 106),Z1724,Z1724⟩,⟨(R (R Z2741 u54 54) u61 61),Z6452,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z894 84),Z5323,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u99 Z1805 99),(R (R Z5756 u42 42) u106 106),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2825,(R Z6520 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u78 Z290 78),(R Z4399 u93 93),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1079,(R (R Z5444 u42 42) u106 106),Z1079,Z1079⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5831 u127 127),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6847 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z454,Z4782,Z454,Z454⟩,⟨(R u57 Z1254 57),(R Z5560 u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2295,Z6048,Z2295,Z2295⟩,⟨Z3351,(R Z7289 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z679 78),Z5219,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u126 Z1541 126),(R Z5652 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2542 121),Z6298,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z938 u20 20),Z5348,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u52 Z1837 52),(R (R (R Z5773 u42 42) u106 106) u127 127),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2858,(R Z6568 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4476 u42 42) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1126,Z5479,Z1126,Z1126⟩,⟨Z2074,Z5855,Z2074,Z2074⟩,⟨(R u121 Z3059 121),Z6895,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z514,(R (R Z4825 u93 93) u127 127),Z514,Z514⟩,⟨Z1337,(R Z5584 u93 93),Z1337,Z1337⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6114,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3390,(R Z7578 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z720 7),Z5256,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1633,Z5672,Z1633,Z1633⟩,⟨Z2611,Z6352,Z2611,Z2611⟩,Z3618⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4207,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1002 84),(R (R (R Z5381 u42 42) u106 106) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1911,Z5790,Z1911,Z1911⟩,⟨Z2908,Z6656,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4579 u42 42) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1171 71),(R Z5502 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2123 121),(R Z5872 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3200 126),(R (R Z6997 u28 28) u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z548,(R (R Z4865 u42 42) u106 106),Z548,Z548⟩,⟨Z1378,(R (R Z5608 u42 42) u106 106),Z1378,Z1378⟩,⟨Z2432,Z6172,Z2432,Z2432⟩,⟨Z3446,(R Z7663 u108 108),Z3446,Z3446⟩⟩,⟨⟨Z802,Z5280,Z802,Z802⟩,⟨Z1659,Z5699,Z1659,Z1659⟩,⟨(R u52 Z2672 52),(R Z6410 u28 28),(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3692⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4291,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1038,(R Z5417 u127 127),Z1038,Z1038⟩,⟨(R Z1947 u54 54),Z5814,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u121 Z2951 121),(R Z6738 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4665,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1217,(R (R Z5521 u93 93) u102 102),Z1217,Z1217⟩,⟨(R u99 Z2233 99),(R Z5994 u31 31),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R Z3315 u127 127),(R Z7137 u31 31),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z580,Z4899,Z580,Z580⟩,⟨(R u84 Z1429 84),Z5633,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2489,(R Z6218 u108 108),Z2489,Z2489⟩,⟨Z3519,(R Z7747 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z853 65),Z5304,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1738 u42 42),(R Z5719 u102 102),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2757,(R Z6460 u31 31),Z2757,Z2757⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3800,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z873,(R Z5309 u127 127),Z873,Z873⟩,⟨(R Z1761 u102 102),(R Z5740 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2767,Z6484,Z2767,Z2767⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4332 u42 42) u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1050,(R Z5427 u93 93),Z1050,Z1050⟩,⟨(R u7 Z1992 7),Z5819,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),(R Z6754 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4691 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1223,(R (R (R (R Z5532 u42 42) u93 93) u102 102) u106 106),Z1223,Z1223⟩,⟨Z2249,Z6010,Z2249,Z2249⟩,⟨Z3322,(R Z7198 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z593,(R Z5194 u93 93),Z593,Z593⟩,⟨(R u84 Z1435 84),Z5640,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2503 u108 108) u110 110),Z6236,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3530,(R (R Z7783 u31 31) u108 108),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3859,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z903 84),(R Z5332 u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R (R Z5761 u42 42) u106 106),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2839,(R (R Z6534 u28 28) u31 31),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4419 u93 93) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5462 u102 102),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2042,(R Z5837 u127 127),Z2042,Z2042⟩,⟨(R u57 Z3022 57),(R Z6874 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4803 u42 42) u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u121 Z1277 121),(R Z5572 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2304 46),(R Z6062 u28 28),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3359,(R Z7453 u31 31),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z5234 u93 93) u127 127),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1584,(R Z5661 u102 102),Z1584,Z1584⟩,⟨(R u121 Z2551 121),Z6308,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4000,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z945 84),Z5358,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1857,(R (R (R Z5778 u42 42) u106 106) u127 127),Z1857,Z1857⟩,⟨Z2874,(R (R Z6586 u31 31) u108 108),Z2874,Z2874⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R Z4555 u42 42) u106 106),(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R u7 Z1135 7),Z5488,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2079 u102 102),Z5860,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6913 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z522,(R (R Z4839 u42 42) u106 106),Z522,Z522⟩,⟨Z1355,Z5589,Z1355,Z1355⟩,⟨Z2404,(R Z6130 u28 28),Z2404,Z2404⟩,⟨Z3417,(R (R Z7593 u28 28) u108 108),Z3417,Z3417⟩⟩,⟨⟨Z777,(R Z5266 u102 102),Z777,Z777⟩,⟨Z1639,(R Z5686 u127 127),Z1639,Z1639⟩,⟨Z2626,(R Z6362 u28 28),Z2626,Z2626⟩,Z3635⟩⟩,⟨⟨⟨Z163,Z4240,Z163,Z163⟩,⟨(R u84 Z1013 84),Z5392,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1922 u102 102),Z5797,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2926 u116 116),Z6680,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 Z364 71),Z4591,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1182,(R Z5507 u127 127),Z1182,Z1182⟩,⟨Z2189,Z5968,Z2189,Z2189⟩,⟨(R u126 Z3208 126),Z7038,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z557,Z4883,Z557,Z557⟩,⟨Z1389,(R (R Z5613 u42 42) u106 106),Z1389,Z1389⟩,⟨(R (R Z2452 u79 79) u127 127),Z6186,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3475,(R Z7696 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u1 Z814 1),Z5288,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),Z5705,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2683 52),Z6430,(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3821,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z885 u20 20),Z5314,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u99 Z1792 99),(R Z5748 u102 102),(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R u126 Z2800 126),(R Z6498 u31 31),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z247,Z4359,Z247,Z247⟩,⟨(R Z1070 u93 93),Z5436,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5823,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u121 Z2960 121),(R Z6789 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4732 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1227 84),(R (R (R Z5545 u42 42) u93 93) u106 106),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2259,Z6018,Z2259,Z2259⟩,⟨Z3326,(R (R Z7253 u28 28) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R Z597 u108 108),Z5200,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1443,Z5644,Z1443,Z1443⟩,⟨(R u57 Z2509 57),Z6252,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3547,(R Z7808 u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3863,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z908,(R Z5338 u93 93),Z908,Z908⟩,⟨(R u52 Z1830 52),(R (R Z5766 u42 42) u106 106),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2847,(R Z6550 u28 28),Z2847,Z2847⟩⟩,⟨⟨(R u7 Z310 7),Z4436,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1114,(R (R Z5466 u42 42) u106 106),Z1114,Z1114⟩,⟨Z2053,Z5844,Z2053,Z2053⟩,⟨(R u57 Z3032 57),Z6887,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u78 Z483 78),(R (R Z4815 u93 93) u102 102),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5576 u93 93) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2334,Z6084,Z2334,Z2334⟩,⟨Z3376,(R Z7513 u31 31),Z3376,Z3376⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5244,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5665 u42 42) u106 106),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u52 Z2576 52),Z6328,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4027,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z952 84),(R (R Z5374 u42 42) u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1879,(R (R (R Z5782 u42 42) u106 106) u127 127),Z1879,Z1879⟩,⟨Z2878,(R Z6598 u31 31),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4563 u42 42) u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),Z5494,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,Z5864,Z2083,Z2083⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6961 u28 28),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R (R Z4858 u102 102) u127 127),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R Z1365 u28 28),Z5595,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2413,Z6146,Z2413,Z2413⟩,⟨Z3427,(R Z7634 u31 31),Z3427,Z3427⟩⟩,⟨⟨Z783,(R (R Z5271 u42 42) u106 106),Z783,Z783⟩,⟨Z1649,(R Z5692 u127 127),Z1649,Z1649⟩,⟨(R u99 Z2658 99),Z6382,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3663⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4249 u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5407 u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1928,Z5804,Z1928,Z1928⟩,⟨(R Z2930 u116 116),(R Z6698 u108 108),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u71 Z368 71),Z4625,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1202,(R Z5513 u93 93),Z1202,Z1202⟩,⟨Z2202,Z5978,Z2202,Z2202⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),(R Z7049 u108 108),(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R Z569 u28 28),Z4889,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1393,Z5618,Z1393,Z1393⟩,⟨(R u46 Z2458 46),(R Z6194 u28 28),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3498,(R Z7729 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z827 1),Z5292,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R (R Z5710 u42 42) u102 102) u106 106),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2719,Z6446,Z2719,Z2719⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3829,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z890 u20 20),Z5319,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u99 Z1797 99),(R (R Z5753 u42 42) u106 106),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u126 Z2813 126),Z6514,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z271 u14 14),(R (R (R Z4384 u42 42) u93 93) u106 106),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R Z1075 u93 93),Z5441,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u71 Z2018 71),(R Z5827 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2964 121),(R Z6840 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z436,Z4776,Z436,Z436⟩,⟨(R u57 Z1239 57),(R (R (R (R Z5550 u42 42) u93 93) u106 106) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2264 u42 42),Z6032,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3337,(R Z7279 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R Z621 u14 14),Z5214,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5648,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),Z6276,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,Z5345,Z917,Z917⟩,⟨(R u52 Z1834 52),(R (R Z5770 u42 42) u106 106),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2854,(R Z6558 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u7 Z316 7),(R Z4472 u102 102),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1123,(R (R Z5470 u42 42) u106 106),Z1123,Z1123⟩,⟨Z2062,(R Z5852 u127 127),Z2062,Z2062⟩,⟨(R u121 Z3047 121),(R Z6891 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z499,(R Z4822 u93 93),Z499,Z499⟩,⟨Z1322,(R Z5581 u93 93),Z1322,Z1322⟩,⟨(R Z2345 u110 110),Z6104,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3385,(R Z7538 u31 31),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z710 7),Z5249,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R Z5669 u42 42) u106 106),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R Z2607 u116 116),Z6340,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4191,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z998 84),(R (R Z5378 u42 42) u106 106),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1895,(R (R Z5786 u42 42) u106 106),Z1895,Z1895⟩,⟨(R u52 Z2897 52),(R Z6614 u108 108),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4572 u42 42) u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1165 71),(R Z5498 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2100 57),(R Z5868 u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3195 126),(R Z6988 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R Z4862 u42 42) u106 106),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1373,(R Z5600 u102 102),Z1373,Z1373⟩,⟨Z2423,Z6158,Z2423,Z2423⟩,⟨Z3441,(R Z7651 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u78 Z798 78),(R (R (R Z5276 u42 42) u106 106) u127 127),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1656,Z5696,Z1656,Z1656⟩,⟨(R u52 Z2668 52),Z6402,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3689⟩⟩,⟨⟨⟨Z185,(R (R Z4275 u42 42) u106 106),Z185,Z185⟩,⟨Z1025,Z5412,Z1025,Z1025⟩,⟨Z1937,Z5809,Z1937,Z1937⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6731,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z387,(R Z4648 u127 127),Z387,Z387⟩,⟨(R u84 Z1209 84),(R Z5518 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u99 Z2226 99),Z5988,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u126 Z3304 126),(R Z7119 u31 31),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z575,Z4895,Z575,Z575⟩,⟨(R u84 Z1425 84),Z5626,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u46 Z2465 46),Z6202,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3505,(R (R Z7740 u28 28) u31 31),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z847 65),Z5301,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1734 u42 42),(R (R (R Z5714 u42 42) u102 102) u106 106),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6454 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3837,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,Z5324,Z897,Z897⟩,⟨(R u99 Z1808 99),(R (R Z5757 u42 42) u106 106),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2826,Z6522,Z2826,Z2826⟩⟩,⟨⟨(R Z296 u102 102),(R Z4405 u93 93),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1082,Z5449,Z1082,Z1082⟩,⟨(R u71 Z2023 71),Z5832,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,(R Z6848 u31 31),Z3018,Z3018⟩⟩,⟨⟨(R Z461 u14 14),(R Z4783 u127 127),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 Z1265 121),(R Z5566 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u46 Z2296 46),Z6054,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3352,(R Z7322 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z680 78),Z5220,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R (R Z5653 u42 42) u102 102) u106 106),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u121 Z2544 121),Z6300,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z940 u20 20),Z5349,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u52 Z1838 52),(R (R Z5774 u42 42) u106 106),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2863,(R Z6570 u31 31),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z322 71),Z4485,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1127,(R Z5480 u127 127),Z1127,Z1127⟩,⟨Z2075,(R Z5856 u127 127),Z2075,Z2075⟩,⟨(R u121 Z3060 121),Z6896,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z515,(R (R Z4828 u42 42) u106 106),Z515,Z515⟩,⟨Z1338,(R (R Z5585 u93 93) u127 127),Z1338,Z1338⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6118,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3397,(R (R Z7588 u28 28) u31 31),Z3397,Z3397⟩⟩,⟨⟨(R u7 Z723 7),(R Z5257 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1634,Z5673,Z1634,Z1634⟩,⟨(R Z2612 u116 116),Z6354,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4221,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1004 84),Z5384,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1914,Z5791,Z1914,Z1914⟩,⟨Z2914,(R Z6658 u108 108),Z2914,Z2914⟩⟩,⟨⟨Z360,(R (R Z4580 u42 42) u106 106),Z360,Z360⟩,⟨(R u71 Z1172 71),Z5503,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2125 121),Z5954,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3201 126),(R Z7000 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z550,(R (R Z4866 u42 42) u106 106),Z550,Z550⟩,⟨Z1379,(R (R Z5609 u42 42) u106 106),Z1379,Z1379⟩,⟨Z2438,Z6174,Z2438,Z2438⟩,⟨Z3469,(R Z7682 u108 108),Z3469,Z3469⟩⟩,⟨⟨Z803,Z5282,Z803,Z803⟩,⟨(R u1 Z1666 1),Z5700,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u52 Z2674 52),(R Z6412 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3694⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4303,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,(R (R (R Z5421 u42 42) u93 93) u106 106),Z1044,Z1044⟩,⟨Z1977,(R Z5815 u127 127),Z1977,Z1977⟩,⟨(R u121 Z2952 121),(R Z6739 u31 31),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4667,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1219 84),(R (R (R Z5522 u42 42) u93 93) u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u99 Z2235 99),(R Z5996 u31 31),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3318,(R (R Z7141 u31 31) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z583,Z4901,Z583,Z583⟩,⟨(R u84 Z1431 84),Z5636,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2490,(R Z6220 u108 108),Z2490,Z2490⟩,⟨Z3521,(R (R Z7763 u28 28) u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z854 65),Z5305,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1741,(R Z5726 u102 102),Z1741,Z1741⟩,⟨Z2758,Z6472,Z2758,Z2758⟩,Z3783⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35650 ok35650)
