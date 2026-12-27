import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s39739 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162443) (lf 107763548586026) (lf 57349)) (node (lf 18144022470681) (lf 8265105198911463276568) (lf 18144022470681) (lf 18144022470681)) (node (lf 175926223028272) (lf 12885770304) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407277777095) (lf 16846143582) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9740205143287027277830) (lf 10200743947) (lf 1044943977952362558) (lf 9740205143287027277830)) (node (lf 125906229436579) (lf 7896071240443822080028) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023060679) (lf 1080969471202246720) (lf 127008023060679) (lf 127008023060679)) (node (lf 131957436235950) (lf 7453340364479616499720) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 11879456905) (lf 737287) (lf 11879456905) (lf 11879456905)) (node (lf 130303739125901) (lf 864785693569187884) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843434569) (lf 1130496974085505032) (lf 62127843434569) (lf 62127843434569)) (node (lf 2105595) (lf 108861583835156) (lf 2105595) (lf 2105595))) (node (node (lf 48929945346057) (lf 8412417942723020161048) (lf 48929945346057) (lf 48929945346057)) (node (lf 3557187619) (lf 1035926877187555380) (lf 3557187619) (lf 3557187619)) (node (lf 191321466421276) (lf 137999044706330) (lf 191321466421276) (lf 191321466421276)) (node (lf 3195163) (lf 1071941381092147226) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335429) (lf 3342681) (lf 111062486171696) (lf 1335429)) (node (lf 87046201075363972919787536) (lf 8486529178191163850776) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1597507) (lf 136353804124246) (lf 1597507) (lf 1597507)) (node (lf 136905372803303) (lf 138001997561926) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1663115) (lf 10469212171) (lf 1044957172628963398) (lf 1663115)) (node (lf 10847144907794593103878) (lf 963856089278496796) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933703852101) (lf 8855473093253559795784) (lf 48933703852101) (lf 48933703852101)) (node (lf 1153054011731837104) (lf 999873890375893000) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12013723795) (lf 16644137080) (lf 12013723795) (lf 12013723795)) (node (lf 3154468903) (lf 1008900881645305900) (lf 3154468903) (lf 3154468903)) (node (lf 14430134467) (lf 1130493675819008012) (lf 14430134467) (lf 14430134467)) (node (lf 17248821441) (lf 7453205264187376533526) (lf 17248821441) (lf 17248821441))) (node (node (lf 84122707067016) (lf 9150359763266782461976) (lf 84122707067016) (lf 84122707067016)) (node (lf 103915996995733) (lf 12214681654) (lf 103915996995733) (lf 103915996995733)) (node (lf 1843297) (lf 1130534359092019232) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 855771895499833376) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630585349) (lf 3457387) (lf 108864805060676) (lf 4630585349)) (node (lf 1008911880453030032) (lf 8412490002516081475612) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 55530236715013) (lf 15435907174) (lf 55530236715013) (lf 55530236715013)) (node (lf 61030076604459) (lf 138004280361054) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647185) (lf 94567328858156) (lf 647185) (lf 647185)) (node (lf 15637815463) (lf 8855473069064303984668) (lf 15637815463) (lf 15637815463)) (node (lf 58829979639883) (lf 1035951066443415642) (lf 58829979639883) (lf 58829979639883)) (node (lf 1859795) (lf 7453250294686092181516) (lf 1859795) (lf 1859795))) (node (node (lf 99516339658901) (lf 109960491778120) (lf 99516339658901) (lf 99516339658901)) (node (lf 8781505959783715651750) (lf 105565196386356) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511432038939215052822) (lf 1130507970007253012) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3547567) (lf 855766398478565398) (lf 3547567) (lf 3547567))) (node (node (lf 2214830107) (lf 8264961083723387158552) (lf 2214830107) (lf 2214830107)) (node (lf 105015642742935) (lf 8855337975369133785142) (lf 105015642742935) (lf 105015642742935)) (node (lf 6913040483) (lf 1130512369261789222) (lf 6913040483) (lf 6913040483)) (node (lf 3309873) (lf 1044931881579446308) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 15570911306) (lf 13221798021)) (node (lf 8338730055520019054755) (lf 8264961085922410414108) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369543813) (lf 963875880487796800) (lf 15369543813) (lf 15369543813)) (node (lf 62129856929871) (lf 7453205256490795139080) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 927837190414745734) (lf 12214951990) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 10994736874783047434250) (lf 8486322023603420708908) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5436465223) (lf 8855473106447699329120) (lf 5436465223) (lf 5436465223)) (node (lf 16712130775) (lf 7453367388276404027404) (lf 16712130775) (lf 16712130775))) (node (node (lf 84023517546408279848181766) (lf 1026943867054456839) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 132503030849709) (lf 864790091615698996) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332287348761) (lf 1130514567211335702) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244303) (lf 765696604417376282) (lf 3244303) (lf 3244303))) (node (node (lf 103914386137229) (lf 864774697379168280) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564735) (lf 1008906379203444790) (lf 1564735) (lf 1564735)) (node (lf 195719848296484) (lf 138004279935018) (lf 195719848296484) (lf 195719848296484)) (node (lf 3473729) (lf 107763280150566) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 548869) (lf 3178833) (lf 11409227818) (lf 548869)) (node (lf 53330676293663) (lf 9150548914451132366872) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691421857) (lf 13422510152) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407143526599) (lf 1130512370872401982) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10268844169) (lf 963853892469833752) (lf 999903577189777470) (lf 10268844169)) (node (lf 12148056197) (lf 8486367050803601473564) (lf 12148056197) (lf 12148056197)) (node (lf 7896134315035445444742) (lf 8486466154184659615816) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407076245678) (lf 882780299124572168) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1543675923) (lf 15033171979) (lf 1543675923) (lf 1543675923)) (node (lf 130303739076749) (lf 8486403088396713525292) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396644407632502259728) (lf 1130511267736879112) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2105533) (lf 122055723565076) (lf 2105533) (lf 2105533))) (node (node (lf 48930482233353) (lf 9150287705672744402968) (lf 48930482233353) (lf 48930482233353)) (node (lf 12282405043) (lf 9150593965840568942644) (lf 12282405043) (lf 12282405043)) (node (lf 6510338139) (lf 1130534358689366042) (lf 6510338139) (lf 6510338139)) (node (lf 3391773) (lf 7453232291282698944544) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597575) (lf 3375461) (lf 130853695766576) (lf 1597575)) (node (lf 123705863938201) (lf 1035911484293300248) (lf 123705863938201) (lf 123705863938201)) (node (lf 5033746499) (lf 868442) (lf 5033746499) (lf 5033746499)) (node (lf 16712016103) (lf 138002265931850) (lf 16712016103) (lf 16712016103))) (node (node (lf 9887580933094851559428) (lf 1026906483658555403) (lf 999910174259609674) (lf 9887580933094851559428)) (node (lf 12282290339) (lf 85769021243420) (lf 12282290339) (lf 12282290339)) (node (lf 12101460473106039095364) (lf 1035945568885227606) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 974899) (lf 675616915825278988) (lf 974899) (lf 974899))) (node (node (lf 7748434236364146507923) (lf 1008911876090232839) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468967) (lf 8855473077860397006892) (lf 7449468967) (lf 7449468967)) (node (lf 1720468) (lf 16845471756) (lf 1720468) (lf 1720468)) (node (lf 3195139) (lf 91269531746326) (lf 3195139) (lf 3195139))) (node (node (lf 50029725442067) (lf 7379508360984463310872) (lf 50029725442067) (lf 50029725442067)) (node (lf 103366241173652) (lf 7896071254737473241142) (lf 103366241173652) (lf 103366241173652)) (node (lf 53332690018385) (lf 16845668388) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162411) (lf 909815091028377632) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483200005) (lf 3309935) (lf 122058944790596) (lf 2483200005)) (node (lf 3422855203) (lf 98966515908636) (lf 3422855203) (lf 3422855203)) (node (lf 13490495683) (lf 16643981418) (lf 13490495683) (lf 13490495683)) (node (lf 1630363545428901930) (lf 81372987424776) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 385055) (lf 1116987274916986924) (lf 385055) (lf 385055)) (node (lf 15637717129) (lf 7379508371979579588652) (lf 15637717129) (lf 15637717129)) (node (lf 12175328519692063694858) (lf 125351439925338) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 2023543) (lf 7453277316283856453644) (lf 2023543) (lf 2023543))) (node (node (lf 12147957909) (lf 1008923970718318603) (lf 12147957909) (lf 12147957909)) (node (lf 35737416605713) (lf 123157382692916) (lf 35737416605713) (lf 35737416605713)) (node (lf 118211661586583) (lf 1130525562193559572) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227913) (lf 1044943975268007958) (lf 3227913) (lf 3227913))) (node (node (lf 18143888187405) (lf 8855256894083166552088) (lf 18143888187405) (lf 18143888187405)) (node (lf 1107989974220161190) (lf 8412679167994082541622) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7181459523) (lf 1130525563401519142) (lf 7181459523) (lf 7181459523)) (node (lf 3473717) (lf 11006509092) (lf 3473717) (lf 3473717)))) (node (node (node (lf 319495) (lf 3187075) (lf 15972810832) (lf 319495)) (node (lf 55528894275619) (lf 8855256896282189807644) (lf 55528894275619) (lf 55528894275619)) (node (lf 56629748359235) (lf 1035933474257322048) (lf 56629748359235) (lf 56629748359235)) (node (lf 62129856897071) (lf 96766150443016) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 3288473613) (lf 963870381587218443) (lf 3288473613) (lf 3288473613)) (node (lf 95668988559498) (lf 109962706092076) (lf 95668988559498) (lf 95668988559498)) (node (lf 6375989323) (lf 1035953265735155812) (lf 6375989323) (lf 6375989323)) (node (lf 16577650871) (lf 1044946173620207628) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782145171) (lf 125351439925259) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953460909) (lf 8265042163909842763828) (lf 12953460909) (lf 12953460909)) (node (lf 66526963769417) (lf 138004279771158) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178773) (lf 108861986488346) (lf 3178773) (lf 3178773))) (node (node (lf 846764701413179532) (lf 864774698452910104) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 4362592303) (lf 1026920777712959542) (lf 4362592303) (lf 4362592303)) (node (lf 1062975421309026468) (lf 1130512369932877872) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3195205) (lf 11140792358) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286731) (lf 3293521) (lf 7453340383171314171946) (lf 286731)) (node (lf 35736342732817) (lf 83569997987864) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115557105825) (lf 13422641224) (lf 106115557105825) (lf 106115557105825)) (node (lf 9076870068535266394310) (lf 1130525565012131902) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7379382255801213173892) (lf 1026904287253135384) (lf 1071961172301512766) (lf 7379382255801213173892)) (node (lf 125906229502117) (lf 7896107269240841109532) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489704943750) (lf 109958277054536) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 202317723713584) (lf 1044943974328483848) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1812127763) (lf 15436144742) (lf 1812127763) (lf 1812127763)) (node (lf 8707709976289488486540) (lf 8412679162496524402732) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728595) (lf 137997836812296) (lf 1728595) (lf 1728595)) (node (lf 210014640652382) (lf 891794095985967124) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10330573015638421438472) (lf 7379472332187444281368) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12282388627) (lf 9150666023434607001652) (lf 12282388627) (lf 12282388627)) (node (lf 6376054815) (lf 1130500274231050272) (lf 6376054815) (lf 6376054815)) (node (lf 3244321) (lf 104464342564896) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335443) (lf 3539301) (lf 107764890763326) (lf 1335443)) (node (lf 106113677861009) (lf 9150666008041444212760) (lf 106113677861009) (lf 106113677861009)) (node (lf 15235326147) (lf 126458870415456) (lf 15235326147) (lf 15235326147)) (node (lf 136904835899593) (lf 1130534361910591562) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10537279629) (lf 85769020735499) (lf 127558247759952) (lf 10537279629)) (node (lf 15503646887) (lf 8486511165991677591580) (lf 15503646887) (lf 15503646887)) (node (lf 128106595147913) (lf 8412724221582542372950) (lf 128106595147913) (lf 128106595147913)) (node (lf 1666396739890462770) (lf 8781343810401557757964) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 29139004465171) (lf 105560230330375) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819243183) (lf 7084369478396991160372) (lf 12819243183) (lf 12819243183)) (node (lf 1761367) (lf 137998105182220) (lf 1761367) (lf 1761367)) (node (lf 3260675) (lf 104463671476246) (lf 3260675) (lf 3260675))) (node (node (lf 10404368998033136959498) (lf 8412526029114077249560) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1499191) (lf 864791191127326774) (lf 1499191) (lf 1499191)) (node (lf 6510223393) (lf 137999715794980) (lf 6510223393) (lf 6510223393)) (node (lf 3309867) (lf 8781559994178788212768) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000343173) (lf 3457393) (lf 13288210502) (lf 10000343173)) (node (lf 11476967587) (lf 810733700873879580) (lf 11476967587) (lf 11476967587)) (node (lf 15369543875) (lf 8412616123096857378880) (lf 15369543875) (lf 15369543875)) (node (lf 1974509) (lf 675614716802023432) (lf 1974509) (lf 1974509))) (node (node (lf 1187979) (lf 900818890580885556) (lf 1187979) (lf 1187979)) (node (lf 127554490237064) (lf 8486313016404165951532) (lf 127554490237064) (lf 127554490237064)) (node (lf 15906414733) (lf 1117019159478976602) (lf 15906414733) (lf 15906414733)) (node (lf 8121147447) (lf 111060070252556) (lf 8121147447) (lf 8121147447))) (node (node (lf 6641530511650192507012) (lf 123154631229530) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11215908654132681342992) (lf 131953475846196) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1108007568553951430) (lf 1130493676490096662) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3178765) (lf 7453205266386399789082) (lf 3178765) (lf 3178765))) (node (node (lf 10477894764999764770828) (lf 10201284632) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9076653868811560468630) (lf 1008906378532306998) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15504007363) (lf 16845717546) (lf 15504007363) (lf 15504007363)) (node (lf 3424567) (lf 7453367401470543560740) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1368199) (lf 3383707) (lf 15571075166) (lf 1368199)) (node (lf 10773132750418740527108) (lf 10469720092) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 56630687883331) (lf 8412724209487914467392) (lf 56630687883331) (lf 56630687883331)) (node (lf 61030076833839) (lf 108860778528776) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5435957257) (lf 100064887128118) (lf 5435957257) (lf 5435957257)) (node (lf 24741897609229) (lf 125355869110316) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 9150666050922397696102) (lf 7449862223) (lf 7449862223)) (node (lf 25233924214) (lf 7453178241490100633620) (lf 25233924214) (lf 25233924214))) (node (node (lf 963870386017198214) (lf 6641530511643681980440) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 132503030833297) (lf 9150485879449511854132) (lf 132503030833297) (lf 132503030833297)) (node (lf 12691792317210438467608) (lf 1130494776270176282) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3162391) (lf 15570518042) (lf 3162391) (lf 3162391))) (node (node (lf 6375612447) (lf 900803494398197784) (lf 6375612447) (lf 6375612447)) (node (lf 106115691372719) (lf 1080963973644107830) (lf 106115691372719) (lf 106115691372719)) (node (lf 61029808365607) (lf 1130525564072607792) (lf 61029808365607) (lf 61029808365607)) (node (lf 3342661) (lf 7453340380972290916390) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548899) (lf 3424599) (lf 999892582073565226) (lf 548899)) (node (lf 87045020344130017658339344) (lf 8486511163792654336024) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1153027620231151776) (lf 123159664394326) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 132506789404901) (lf 138001863344196) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 614411) (lf 1080947480969019403) (lf 999907975236288582) (lf 614411)) (node (lf 1368103) (lf 963856088204754972) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 9150593976835685220424) (lf 40136939708425) (lf 40136939708425)) (node (lf 141303419363505) (lf 8781559980984648679432) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10403094675) (lf 868363) (lf 10403094675) (lf 10403094675)) (node (lf 3288719403) (lf 94565114265644) (lf 3288719403) (lf 3288719403)) (node (lf 12470404365078690807826) (lf 1130484879725854732) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 17249018081) (lf 84672461881366) (lf 17249018081) (lf 17249018081))) (node (node (lf 88520954912905) (lf 8412490000317058220056) (lf 88520954912905) (lf 88520954912905)) (node (lf 169328347856932) (lf 12214550582) (lf 169328347856932) (lf 169328347856932)) (node (lf 15034212566) (lf 1130514567882424352) (lf 15034212566) (lf 15034212566)) (node (lf 3195173) (lf 10738139168) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1089541) (lf 3457383) (lf 12751405118) (lf 1089541)) (node (lf 864779649611399312) (lf 7379472334386467536924) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 14161633475) (lf 126459138850916) (lf 14161633475) (lf 14161633475)) (node (lf 16712081641) (lf 138004682096720) (lf 16712081641) (lf 16712081641))) (node (node (lf 11610988677) (lf 819749693805658119) (lf 1071984269562069086) (lf 11610988677)) (node (lf 11879637157) (lf 8486529180390187106332) (lf 11879637157) (lf 11879637157)) (node (lf 1044945627757707400) (lf 8486529212276024311894) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2023603) (lf 91268860657676) (lf 2023603) (lf 2023603))) (node (node (lf 10182836931262867980292) (lf 1008916276754251848) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16040452267) (lf 8264961099116549947444) (lf 16040452267) (lf 16040452267)) (node (lf 52232641372183) (lf 1130494775867523092) (lf 52232641372183) (lf 52232641372183)) (node (lf 3350935) (lf 10067050518) (lf 3350935) (lf 3350935))) (node (node (lf 10403070090) (lf 7084369463003828371480) (lf 10403070090) (lf 10403070090)) (node (lf 11437512784544503578646) (lf 8265042165009354391606) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101313184) (lf 1130500274633703462) (lf 15101313184) (lf 15101313184)) (node (lf 3522861) (lf 127554086961184) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074117765) (lf 3252619) (lf 130855172161606) (lf 11074117765)) (node (lf 12013854883) (lf 8855247889082935050268) (lf 12013854883) (lf 12013854883)) (node (lf 13490495621) (lf 963875879414054976) (lf 13490495621) (lf 13490495621)) (node (lf 1941677) (lf 7010456377123196321800) (lf 1941677) (lf 1941677))) (node (node (lf 1695883) (lf 1080962874132037643) (lf 1695883) (lf 1695883)) (node (lf 58827026571307) (lf 7379517379178834346028) (lf 58827026571307) (lf 58827026571307)) (node (lf 129755929673868) (lf 8486529217773582450784) (lf 129755929673868) (lf 129755929673868)) (node (lf 7986798679) (lf 15570403340) (lf 7986798679) (lf 7986798679))) (node (node (lf 47832447000599) (lf 126453166162010) (lf 47832447000599) (lf 47832447000599)) (node (lf 11216124835161333678096) (lf 864790090541957172) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1108007568553853078) (lf 16845553686) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3293453) (lf 7453232287984164061210) (lf 3293453) (lf 3293453))) (node (node (lf 103914386186381) (lf 10201415704) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685058221) (lf 1080963973643976758) (lf 12685058221) (lf 12685058221)) (node (lf 195719848542276) (lf 1130514568553513002) (lf 195719848542276) (lf 195719848542276)) (node (lf 3277119) (lf 7453250308979743342630) (lf 3277119) (lf 3277119)))) (node (node (node (lf 40133852274697) (lf 3539327) (lf 882809985938522174) (lf 40133852274697)) (node (lf 12148056227) (lf 10469851164) (lf 12148056227) (lf 12148056227)) (node (lf 98531217821735768226848774) (lf 1026926275271098432) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7449927727) (lf 122054918258696) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731940489) (lf 13422878792) (lf 9731940489) (lf 9731940489)) (node (lf 1351106279510409228) (lf 136350985551916) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14966972615) (lf 1130488177992351752) (lf 14966972615) (lf 14966972615)) (node (lf 140754200477928) (lf 7453232284685629177876) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 13745439023113) (lf 7379400274593406222360) (lf 13745439023113) (lf 13745439023113)) (node (lf 132504104607889) (lf 8486466143189543338036) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232909840411) (lf 1130507970409906202) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326231) (lf 7453376403172240179226) (lf 3326231) (lf 3326231))) (node (node (lf 4228112407) (lf 900803495471939608) (lf 4228112407) (lf 4228112407)) (node (lf 105565935550638) (lf 12885639232) (lf 105565935550638) (lf 105565935550638)) (node (lf 13208400238163494748198) (lf 16845946950) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3260743) (lf 1044957170481479718) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 90117) (lf 3195211) (lf 108863060230186) (lf 90117)) (node (lf 35736342749213) (lf 8412679151501408124952) (lf 35736342749213) (lf 35736342749213)) (node (lf 175926223028256) (lf 131954281152576) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407277777063) (lf 2056424) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9731907717) (lf 10201686040) (lf 8781541996272953114686) (lf 9731907717)) (node (lf 12148121765) (lf 864776896402423836) (lf 12148121765) (lf 12148121765)) (node (lf 118211393151171) (lf 963880277460566088) (lf 118211393151171) (lf 118211393151171)) (node (lf 1080995317645164718) (lf 855758701360300040) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 11879587985) (lf 737291) (lf 11879587985) (lf 11879587985)) (node (lf 97318390243469) (lf 7896107278036934131756) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192783) (lf 1130500272620437512) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056429) (lf 111060607123476) (lf 2056429) (lf 2056429))) (node (node (lf 18143619751945) (lf 8486204919017992585240) (lf 18143619751945) (lf 18143619751945)) (node (lf 3557187603) (lf 1080962874132348980) (lf 3557187603) (lf 3557187603)) (node (lf 1826911) (lf 137999044771866) (lf 1826911) (lf 1826911)) (node (lf 3244315) (lf 999883785980543002) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597573) (lf 3178845) (lf 11811815472) (lf 1597573)) (node (lf 87046201075363972785569808) (lf 1026904285038542872) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 4765294659) (lf 15033172058) (lf 4765294659) (lf 4765294659)) (node (lf 132506789404873) (lf 1130525565549002822) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1155085) (lf 10470121500) (lf 111056580640842) (lf 1155085)) (node (lf 10847144912192639614982) (lf 1008892084881145884) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120437257) (lf 1080973869248757832) (lf 44535120437257) (lf 44535120437257)) (node (lf 1153054011731804336) (lf 127552476348424) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 14161207443) (lf 900825483422728199) (lf 14161207443) (lf 14161207443)) (node (lf 4228243499) (lf 9150593961442522431532) (lf 4228243499) (lf 4228243499)) (node (lf 14430134419) (lf 1130494775330652172) (lf 14430134419) (lf 14430134419)) (node (lf 1157561459784024256) (lf 720658409657204758) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 87971199107208) (lf 6715425574329711493144) (lf 87971199107208) (lf 87971199107208)) (node (lf 99517816152213) (lf 131953610063926) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510338137) (lf 1130494776941264932) (lf 6510338137) (lf 6510338137)) (node (lf 3260711) (lf 855771896036704288) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409392645) (lf 3539307) (lf 111063828348996) (lf 1409392645)) (node (lf 1335331) (lf 8486276978811053899804) (lf 1335331) (lf 1335331)) (node (lf 1459205866317692932) (lf 131956831289446) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 58830516477995) (lf 1130534363252768862) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 253963) (lf 1035922481624170540) (lf 253963) (lf 253963)) (node (lf 15637733513) (lf 1080949679992946716) (lf 15637733513) (lf 15637733513)) (node (lf 58829979607107) (lf 123152416637018) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859763) (lf 8191120057635816423436) (lf 1859763) (lf 1859763))) (node (node (lf 10537345173) (lf 1117002667811340360) (lf 10537345173) (lf 10537345173)) (node (lf 1450033) (lf 109963242962996) (lf 1450033) (lf 1450033)) (node (lf 103367511432038389123694614) (lf 1130512368053829652) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3383707) (lf 8191210135125922136086) (lf 3383707) (lf 3383707))) (node (node (lf 15944730714125) (lf 8412535036313332006936) (lf 15944730714125) (lf 15944730714125)) (node (lf 135802505322663) (lf 9150485880549023481910) (lf 135802505322663) (lf 135802505322663)) (node (lf 7181475939) (lf 1130514568285077542) (lf 7181475939) (lf 7181475939)) (node (lf 3375413) (lf 104464611000356) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7231862348606289805445) (lf 3473785) (lf 130855440597066) (lf 7231862348606289805445)) (node (lf 1351717) (lf 8412535038512355262492) (lf 1351717) (lf 1351717)) (node (lf 15369543813) (lf 8855401031261475225664) (lf 15369543813) (lf 15369543813)) (node (lf 62129856929839) (lf 91268592222216) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1187857) (lf 900819985864507399) (lf 1187857) (lf 1187857)) (node (lf 783720904639398026) (lf 819749697295401004) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6376005711) (lf 1080987063388291168) (lf 6376005711) (lf 6376005711)) (node (lf 16712130743) (lf 7453376395475658784780) (lf 16712130743) (lf 16712130743))) (node (node (lf 84023517546408279781031942) (lf 1080987063388209159) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953460911) (lf 8855301945472603127860) (lf 12953460911) (lf 12953460911)) (node (lf 66526426882121) (lf 137998776270870) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260687) (lf 765696604954247194) (lf 3260687) (lf 3260687))) (node (node (lf 846764701413228692) (lf 8265006119719660945432) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 35738356211759) (lf 8855446061760190873654) (lf 35738356211759) (lf 35738356211759)) (node (lf 128108474179749) (lf 1130534359763107882) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522881) (lf 108862791794726) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155655) (lf 3211601) (lf 122057199960106) (lf 155655)) (node (lf 18143888220177) (lf 1008889885857890328) (lf 18143888220177) (lf 18143888220177)) (node (lf 106115691323553) (lf 123158724870216) (lf 106115691323553) (lf 106115691323553)) (node (lf 127008828350631) (lf 1130514569895690302) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 110511187435657) (lf 83568923705351) (lf 1071961172301447230) (lf 110511187435657)) (node (lf 15369412773) (lf 864776897476165660) (lf 15369412773) (lf 15369412773)) (node (lf 8486430125394151096454) (lf 963880278534307912) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1974385) (lf 882780299661443080) (lf 1974385) (lf 1974385))) (node (node (lf 1812111379) (lf 15033524320) (lf 1812111379) (lf 1812111379)) (node (lf 6936768500368374268044) (lf 900814490588217388) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396716465226540187664) (lf 1130512367248523272) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1941693) (lf 15570468884) (lf 1941693) (lf 1941693))) (node (node (lf 10330573015638421454868) (lf 6715389545532692463640) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12148170915) (lf 8486529193584326639668) (lf 12148170915) (lf 12148170915)) (node (lf 6510338135) (lf 1130493677161185312) (lf 6510338135) (lf 6510338135)) (node (lf 3440925) (lf 747685504442744864) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1204363) (lf 3391845) (lf 7453340386469849055280) (lf 1204363)) (node (lf 106113677893777) (lf 8855473066865280729112) (lf 106113677893777) (lf 106113677893777)) (node (lf 13356277955) (lf 16107044954) (lf 13356277955) (lf 13356277955)) (node (lf 15638257865) (lf 138002265997386) (lf 15638257865) (lf 15638257865))) (node (node (lf 9887652990688889487364) (lf 1026906486276390940) (lf 1071967769371279434) (lf 9887652990688889487364)) (node (lf 15503515811) (lf 1080949679992815644) (lf 15503515811) (lf 15503515811)) (node (lf 12101460469257547055112) (lf 117654858448982) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 811091) (lf 7010456379322219577356) (lf 811091) (lf 811091))) (node (node (lf 1220629) (lf 1008911876090232843) (lf 1220629) (lf 1220629)) (node (lf 7449600047) (lf 1080958476085968940) (lf 7449600047) (lf 7449600047)) (node (lf 14094467220) (lf 1130507969470382092) (lf 14094467220) (lf 14094467220)) (node (lf 3219847) (lf 7453232285785140805654) (lf 3219847) (lf 3219847))) (node (node (lf 10404098780955983101962) (lf 7896017195049270280216) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 99517749035156) (lf 8265006136212335362102) (lf 99517749035156) (lf 99517749035156)) (node (lf 53332690018337) (lf 1130507971080994852) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195179) (lf 909815091565248544) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630683653) (lf 3375473) (lf 15570862148) (lf 4630683653)) (node (lf 2886000675) (lf 7084360458003596869660) (lf 2886000675) (lf 2886000675)) (node (lf 125907571876035) (lf 136355548954736) (lf 125907571876035) (lf 125907571876035)) (node (lf 1630361895557480490) (lf 7453151213295266594824) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 647199) (lf 819754091852234759) (lf 647199) (lf 647199)) (node (lf 15637815433) (lf 7896017206044386557996) (lf 15637815433) (lf 15637815433)) (node (lf 99740291233317385788735498) (lf 1080989262411497562) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 991351) (lf 1044931879968833548) (lf 991351) (lf 991351))) (node (node (lf 10537312389) (lf 1026938369496236043) (lf 10537312389) (lf 10537312389)) (node (lf 62126769446957) (lf 125356405981236) (lf 62126769446957) (lf 62126769446957)) (node (lf 135804653068487) (lf 1130534358286712852) (lf 135804653068487) (lf 135804653068487)) (node (lf 3260681) (lf 82469278318614) (lf 3260681) (lf 3260681))) (node (node (lf 2214830101) (lf 105563317338136) (lf 2214830101) (lf 2214830101)) (node (lf 1107989974220161174) (lf 8486466144289054965814) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15504023779) (lf 138004279902246) (lf 15504023779) (lf 15504023779)) (node (lf 3522869) (lf 11006574628) (lf 3522869) (lf 3522869)))) (node (node (node (lf 581639) (lf 3219847) (lf 14898937944) (lf 581639)) (node (lf 55528894341157) (lf 105563585773596) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630151028807) (lf 105560230543424) (lf 56630151028807) (lf 56630151028807)) (node (lf 7584211023) (lf 7453277314084833198088) (lf 7584211023) (lf 7584211023))) (node (node (lf 5435957261) (lf 1026920777309929479) (lf 5435957261) (lf 5435957261)) (node (lf 1417261) (lf 117659287601196) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 8855473108646722584676) (lf 7449731147) (lf 7449731147)) (node (lf 1117028512710705334) (lf 8781559983183671934988) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 819738705199775878) (lf 1080989262411497483) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11879686289) (lf 8412616116499787612212) (lf 11879686289) (lf 11879686289)) (node (lf 53332287234073) (lf 1130534358420930582) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195157) (lf 111061009776666) (lf 3195157) (lf 3195157))) (node (node (lf 2214846491) (lf 8855301930079440338968) (lf 2214846491) (lf 2214846491)) (node (lf 4362592287) (lf 8855464076158700388406) (lf 4362592287) (lf 4362592287)) (node (lf 1062977070777794724) (lf 1130514568956166192) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3227973) (lf 122056931524646) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548875) (lf 3342673) (lf 1044939578563608618) (lf 548875)) (node (lf 53330676293661) (lf 1080947480969560088) (lf 53330676293661) (lf 53330676293661)) (node (lf 141300197630113) (lf 131954818023496) (lf 141300197630113) (lf 141300197630113)) (node (lf 9076870068535266394278) (lf 138004280098878) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 106507) (lf 83569997447175) (lf 1071984267414585406) (lf 106507)) (node (lf 125905692565637) (lf 900805693421453340) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646665) (lf 1117002666804461640) (lf 1646665) (lf 1646665)) (node (lf 202317723467824) (lf 909801896888844296) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 3422773267) (lf 15435874315) (lf 3422773267) (lf 3422773267)) (node (lf 8707709974640019669132) (lf 8486466138791496826924) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107619411) (lf 1130525561388253192) (lf 6107619411) (lf 6107619411)) (node (lf 210014640652350) (lf 909808493958610964) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 88520954929301) (lf 7895981166252251250712) (lf 88520954929301) (lf 88520954929301)) (node (lf 819754100241744018) (lf 105565330604086) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 105784551419033653416149022) (lf 16845635616) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277089) (lf 108862389141536) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597587) (lf 3359079) (lf 108864402407486) (lf 1597587)) (node (lf 123705863905425) (lf 6715389547731715719196) (lf 123705863905425) (lf 123705863905425)) (node (lf 13624729795) (lf 15033253984) (lf 13624729795) (lf 13624729795)) (node (lf 16712016101) (lf 16845045840) (lf 16712016101) (lf 16712016101))) (node (node (lf 11611021453) (lf 85771235967004) (lf 1071978764487606352) (lf 11611021453)) (node (lf 127005875298467) (lf 1008892085552283676) (lf 127005875298467) (lf 127005875298467)) (node (lf 128106595131529) (lf 8486511197877514797142) (lf 128106595131529) (lf 128106595131529)) (node (lf 2056439) (lf 7453205258689818394636) (lf 2056439) (lf 2056439))) (node (node (lf 29139004497941) (lf 105560230330379) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040468655) (lf 7379517383576880857140) (lf 16040468655) (lf 16040468655)) (node (lf 52232775721031) (lf 1130534357749841932) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293443) (lf 108861718052886) (lf 3293443) (lf 3293443))) (node (node (lf 85772310036618) (lf 8486313005409049673752) (lf 85772310036618) (lf 85772310036618)) (node (lf 34638307581975) (lf 8855301946572114755638) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287299617) (lf 1130525563267301412) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391789) (lf 999887084515360800) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 13288276038) (lf 11074084997)) (node (lf 12013838499) (lf 8264952078723155656732) (lf 12013838499) (lf 12013838499)) (node (lf 1646789) (lf 8486403099391829803072) (lf 1646789) (lf 1646789)) (node (lf 16175177901) (lf 5903651732698609958920) (lf 16175177901) (lf 16175177901))) (node (node (lf 1433745) (lf 963869282075574279) (lf 1433745) (lf 1433745)) (node (lf 127555161342088) (lf 8855247897879028072492) (lf 127555161342088) (lf 127555161342088)) (node (lf 15839346884) (lf 131948912394330) (lf 15839346884) (lf 15839346884)) (node (lf 974951) (lf 9395896332) (lf 974951) (lf 974951))) (node (node (lf 1237015) (lf 125351037190151) (lf 1237015) (lf 1237015)) (node (lf 11216124835161333678124) (lf 136351522422836) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 999917328870719638) (lf 1130494776001740822) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3195149) (lf 720660608143589402) (lf 3195149) (lf 3195149))) (node (node (lf 88521223397525) (lf 123155503644696) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953559221) (lf 1026920777310224438) (lf 12953559221) (lf 12953559221)) (node (lf 15504007331) (lf 1130507971483648042) (lf 15504007331) (lf 15504007331)) (node (lf 3522871) (lf 7453376408669798318116) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1630343) (lf 3408255) (lf 130856782774366) (lf 1630343)) (node (lf 10773348923200854310916) (lf 123155772080156) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630687948871) (lf 1008911876761583680) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449960527) (lf 111059801817096) (lf 7449960527) (lf 7449960527))) (node (node (lf 3288604689) (lf 1080963973643681803) (lf 3288604689) (lf 3288604689)) (node (lf 26941055082509) (lf 126455380754476) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 1117024657037197418) (lf 13893198023) (lf 13893198023)) (node (lf 206716307161176) (lf 87970862596116) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 963870385950048390) (lf 6715317487938654404632) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953460881) (lf 963869282344288308) (lf 12953460881) (lf 12953460881)) (node (lf 6376087627) (lf 1130496975293464602) (lf 6376087627) (lf 6376087627)) (node (lf 3227927) (lf 7453340374375221149722) (lf 3227927) (lf 3227927))) (node (node (lf 2080595991) (lf 8265042148516679974936) (lf 2080595991) (lf 2080595991)) (node (lf 105565935550638) (lf 9150666024534118629430) (lf 105565935550638) (lf 105565935550638)) (node (lf 61029808136231) (lf 138004279984176) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162439) (lf 1044939578295173158) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178841) (lf 104465416306736) (lf 77978150488493595035746308)) (node (lf 87046200935750735069642768) (lf 1008889886529028120) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 9445602264933595480224) (lf 125358687682646) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 136904835916005) (lf 1130534361507938372) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1155211) (lf 1116976279800709144) (lf 127556637032518) (lf 1155211)) (node (lf 56628540137507) (lf 8265105201110486532124) (lf 56628540137507) (lf 56628540137507)) (node (lf 48933703852103) (lf 1026930673317609544) (lf 48933703852103) (lf 48933703852103)) (node (lf 1153054011731837160) (lf 74772696924168) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12013707411) (lf 1138794) (lf 12013707411) (lf 12013707411)) (node (lf 3288719399) (lf 1080958476085837868) (lf 3288719399) (lf 3288719399)) (node (lf 1761491) (lf 1130485979237498892) (lf 1761491) (lf 1761491)) (node (lf 17249018049) (lf 7453178242589612261398) (lf 17249018049) (lf 17249018049))) (node (node (lf 720660063086346376) (lf 8486276976612030644248) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 169328347856916) (lf 123157516910646) (lf 169328347856916) (lf 169328347856916)) (node (lf 15034212558) (lf 137999447359520) (lf 15034212558) (lf 15034212558)) (node (lf 3227941) (lf 122056528871456) (lf 3227941) (lf 3227941)))) (node (node (node (lf 872488965) (lf 3359083) (lf 122058542137406) (lf 872488965)) (node (lf 1008894837687255184) (lf 7895981168451274506268) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 15235375299) (lf 15301689444) (lf 15235375299) (lf 15235375299)) (node (lf 16175145161) (lf 138003608223832) (lf 16175145161) (lf 16175145161))) (node (node (lf 11611119757) (lf 11543085063) (lf 11611119757) (lf 11611119757)) (node (lf 11208532105) (lf 1026906484061798428) (lf 11208532105) (lf 11208532105)) (node (lf 127556839325832) (lf 1026938369899003990) (lf 127556839325832) (lf 127556839325832)) (node (lf 2056419) (lf 7453232280287582666764) (lf 2056419) (lf 2056419))) (node (node (lf 10268876947) (lf 1008916274136809483) (lf 10268876947) (lf 10268876947)) (node (lf 12819226791) (lf 8412535051706494795828) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215151174) (lf 1130496974890811412) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3449251) (lf 122055857782806) (lf 3449251) (lf 3449251))) (node (node (lf 1286173) (lf 7379517368183718068248) (lf 1286173) (lf 1286173)) (node (lf 11437512780695877238806) (lf 8412616117599299239990) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 140752589668512) (lf 16845684774) (lf 140752589668512) (lf 140752589668512)) (node (lf 3178801) (lf 1044957170078826528) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221601413) (lf 3375481) (lf 13556645962) (lf 13221601413)) (node (lf 15235080355) (lf 100066027552796) (lf 15235080355) (lf 15235080355)) (node (lf 125907571875973) (lf 8265105220901695832128) (lf 125907571875973) (lf 125907571875973)) (node (lf 1957999) (lf 7453178234893030866952) (lf 1957999) (lf 1957999))) (node (node (lf 1433735) (lf 1116991672963498036) (lf 1433735) (lf 1433735)) (node (lf 10994466657705893576714) (lf 7896026213243641315372) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 15839297676) (lf 8855464099248444571744) (lf 15839297676) (lf 15839297676)) (node (lf 7986798647) (lf 130851279847436) (lf 7986798647) (lf 7986798647))) (node (node (lf 84022336846697872777953286) (lf 7114276871) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11216124835161333661712) (lf 8265006135112823734324) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 9076798001593970114710) (lf 1130507970141470742) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326221) (lf 747682205907861530) (lf 3326221) (lf 3326221))) (node (node (lf 88521223348365) (lf 131951596797976) (lf 88521223348365) (lf 88521223348365)) (node (lf 12685058205) (lf 1116992771199811638) (lf 12685058205) (lf 12685058205)) (node (lf 195719848542244) (lf 138000118448170) (lf 195719848542244) (lf 195719848542244)) (node (lf 3350935) (lf 96768163708966) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9739988966106397196292) (lf 702645114081869848) (lf 891817185193279550) (lf 9739988966106397196292)) (node (lf 15369281699) (lf 131951865233436) (lf 15369281699) (lf 15369281699)) (node (lf 98531217821735768159698950) (lf 8855464081656258527296) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110620845065368920025317422) (lf 15570370568) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10805715085) (lf 13422362635) (lf 10805715085) (lf 10805715085)) (node (lf 97318390292645) (lf 7379562415175108132908) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 1130491476527284232) (lf 16040714439) (lf 16040714439)) (node (lf 17181909238) (lf 93468420816916) (lf 17181909238) (lf 17181909238))) (node (node (lf 48929945346069) (lf 7895909108658213191704) (lf 48929945346069) (lf 48929945346069)) (node (lf 8855301943827497320592) (lf 8855401024664405458996) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 794715) (lf 1130511268944838682) (lf 794715) (lf 794715)) (node (lf 3408153) (lf 891797394520850458) (lf 3408153) (lf 3408153))) (node (node (lf 6375596055) (lf 8855337958876459368472) (lf 6375596055) (lf 6375596055)) (node (lf 12819284142) (lf 123158187999296) (lf 12819284142) (lf 12819284142)) (node (lf 13208400242012120989734) (lf 16845979722) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3293511) (lf 96768432144426) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155653) (lf 3244363) (lf 111062083518506) (lf 155653)) (node (lf 35736342749209) (lf 8486466127796380549144) (lf 35736342749209) (lf 35736342749209)) (node (lf 175926222913568) (lf 136352327729216) (lf 175926222913568) (lf 175926222913568)) (node (lf 135805324288199) (lf 16846274670) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10268778629) (lf 864774695634010119) (lf 909831583702794302) (lf 10268778629)) (node (lf 11611185285) (lf 8265006121918684200988) (lf 11611185285) (lf 11611185285)) (node (lf 127008023044291) (lf 8265105225299742343240) (lf 127008023044291) (lf 127008023044291)) (node (lf 131957436039342) (lf 855758701897170952) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 792721505079361672) (lf 1138778) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 130304007577741) (lf 900814489514475564) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192777) (lf 16845438984) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056381) (lf 9932767252) (lf 2056381) (lf 2056381))) (node (node (lf 48930482233365) (lf 702645111867277336) (lf 48930482233365) (lf 48930482233365)) (node (lf 3691405347) (lf 1116991671688183860) (lf 3691405347) (lf 3691405347)) (node (lf 53332690034775) (lf 1130525562596212762) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277083) (lf 7453223284083444187168) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1204359) (lf 3277151) (lf 11811881008) (lf 1204359)) (node (lf 88521223381137) (lf 8855464059666025971736) (lf 88521223381137) (lf 88521223381137)) (node (lf 5033730115) (lf 15301640282) (lf 5033730115) (lf 5033730115)) (node (lf 16175145191) (lf 138004280164422) (lf 16175145191) (lf 16175145191))) (node (node (lf 24740152582149) (lf 963856091493089308) (lf 999910174259544138) (lf 24740152582149)) (node (lf 10847144912193109417990) (lf 1026906483659063324) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933166948361) (lf 1008923970718351446) (lf 48933166948361) (lf 48933166948361)) (node (lf 1153054011597586608) (lf 7453151215494289850380) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 12013756563) (lf 900825487650652224) (lf 12013756563) (lf 12013756563)) (node (lf 7449468971) (lf 1026915280154820652) (lf 7449468971) (lf 7449468971)) (node (lf 14161584277) (lf 1130496974353940492) (lf 14161584277) (lf 14161584277)) (node (lf 3162371) (lf 7453223278585886048278) (lf 3162371) (lf 3162371))) (node (node (lf 87971199090824) (lf 98966247473176) (lf 87971199090824) (lf 87971199090824)) (node (lf 103915996881045) (lf 136351656640566) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510338129) (lf 1130496975964553252) (lf 6510338129) (lf 6510338129)) (node (lf 3309863) (lf 8191210140623480274976) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483134469) (lf 3244399) (lf 13153992772) (lf 2483134469)) (node (lf 2617548835) (lf 774704904928591900) (lf 2617548835) (lf 2617548835)) (node (lf 11953940559313576148996) (lf 136354877866086) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1630363545429098570) (lf 138004683096174) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 385035) (lf 94565113888775) (lf 385035) (lf 385035)) (node (lf 11879620745) (lf 6715425585324827770924) (lf 11879620745) (lf 11879620745)) (node (lf 12175256455500754599946) (lf 1080987063388209242) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1728691) (lf 1044928581433901068) (lf 1728691) (lf 1728691))) (node (node (lf 99516071190661) (lf 1117002668079775816) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737416622125) (lf 117659824472116) (lf 35737416622125) (lf 35737416622125)) (node (lf 122609976631495) (lf 1130514567077117972) (lf 122609976631495) (lf 122609976631495)) (node (lf 3178761) (lf 882787996242837526) (lf 3178761) (lf 3178761))) (node (node (lf 1946378261) (lf 8486322012608304431128) (lf 1946378261) (lf 1946378261)) (node (lf 135802505322647) (lf 963870381855916086) (lf 135802505322647) (lf 135802505322647)) (node (lf 6778806339) (lf 137999850012710) (lf 6778806339) (lf 6778806339)) (node (lf 3391797) (lf 108862657576996) (lf 3391797) (lf 3391797)))) (node (node (node (lf 73735) (lf 3506553) (lf 720976) (lf 73735)) (node (lf 29140078338083) (lf 8486322014807327686684) (lf 29140078338083) (lf 29140078338083)) (node (lf 1630279) (lf 1008911876090445888) (lf 1630279) (lf 1630279)) (node (lf 7584211047) (lf 7453232278088559411208) (lf 7584211047) (lf 7584211047))) (node (node (lf 1140957193) (lf 900819990092513334) (lf 1140957193) (lf 1140957193)) (node (lf 95669055742090) (lf 8855256905078282829868) (lf 95669055742090) (lf 95669055742090)) (node (lf 7449747535) (lf 1117015860944126048) (lf 7449747535) (lf 7449747535)) (node (lf 16577781975) (lf 891789697939456012) (lf 16577781975) (lf 16577781975))) (node (node (lf 100615582834835) (lf 1117015860944044039) (lf 100615582834835) (lf 100615582834835)) (node (lf 16174686383) (lf 7896107282434980642868) (lf 16174686383) (lf 16174686383)) (node (lf 48934106505241) (lf 137998776336406) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293455) (lf 8191120065332397817882) (lf 3293455) (lf 3293455))) (node (node (lf 846764701413228684) (lf 8412580072309605793816) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 35738356211743) (lf 9150593966940080570422) (lf 35738356211743) (lf 35738356211743)) (node (lf 1062977070778040516) (lf 16845766704) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3547567) (lf 111061815083046) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286727) (lf 3244369) (lf 15570649130) (lf 286727)) (node (lf 35736342732825) (lf 1026904284635807768) (lf 35736342732825) (lf 35736342732825)) (node (lf 141300197744817) (lf 125357748158536) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407143297191) (lf 138001460625470) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13490069641) (lf 83572212580376) (lf 999903577189843006) (lf 13490069641)) (node (lf 15369281669) (lf 8855301932278463594524) (lf 15369281669) (lf 15369281669)) (node (lf 8486466154191170060422) (lf 9150548940839411433544) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129856716849) (lf 7453376393276635529224) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3422724115) (lf 15301640203) (lf 3422724115) (lf 3422724115)) (node (lf 8707709976289488486564) (lf 963864884297777196) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396716473473078771728) (lf 1130514566271811592) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 140754267504828) (lf 7453340371076686266388) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 10330573011789929414664) (lf 94568200896536) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12148170899) (lf 8855464075059188760628) (lf 12148170899) (lf 12148170899)) (node (lf 6376087639) (lf 1130494776672829472) (lf 6376087639) (lf 6376087639)) (node (lf 3178785) (lf 7453250305681208459296) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335435) (lf 3424613) (lf 1044939578966261808) (lf 1335435)) (node (lf 123705863938193) (lf 9150620972045170425880) (lf 123705863938193) (lf 123705863938193)) (node (lf 13624713411) (lf 16643981402) (lf 13624713411) (lf 13624713411)) (node (lf 132506789388489) (lf 1130525565817438282) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9887652997286160605194) (lf 1035913685531148316) (lf 122052099637328) (lf 9887652997286160605194)) (node (lf 12282355879) (lf 1116978477548650524) (lf 12282355879) (lf 12282355879)) (node (lf 128106595147973) (lf 1080981565830021206) (lf 128106595147973) (lf 128106595147973)) (node (lf 811059) (lf 7453178237092054122508) (lf 811059) (lf 811059))) (node (node (lf 15944596496403) (lf 1026926274868150283) (lf 15944596496403) (lf 15944596496403)) (node (lf 11879702699) (lf 9150666019036560490540) (lf 11879702699) (lf 11879702699)) (node (lf 14094467220) (lf 1130512367516958732) (lf 14094467220) (lf 14094467220)) (node (lf 3227907) (lf 7453250300183650320406) (lf 3227907) (lf 3227907))) (node (node (lf 85232590831888008332066826) (lf 810731501850624024) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 846776247694688404) (lf 8412580088802280210486) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 53332689952801) (lf 1130512369127571492) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244331) (lf 8191264183819008819232) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630814725) (lf 3408241) (lf 130855037943876) (lf 4630814725)) (node (lf 3422871587) (lf 7379508363183486566428) (lf 3422871587) (lf 3422871587)) (node (lf 1614019) (lf 7896107289032050409536) (lf 1614019) (lf 1614019)) (node (lf 13355938164155175485482) (lf 82472499068936) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 647215) (lf 12080021515) (lf 647215) (lf 647215)) (node (lf 96768164659336) (lf 810742496966901804) (lf 96768164659336) (lf 96768164659336)) (node (lf 113263322349706) (lf 126450951569498) (lf 113263322349706) (lf 113263322349706)) (node (lf 8121147495) (lf 104463000387596) (lf 8121147495) (lf 8121147495))) (node (node (lf 12147990677) (lf 1035945568885194763) (lf 12147990677) (lf 12147990677)) (node (lf 62125695672337) (lf 126455917625396) (lf 62125695672337) (lf 62125695672337)) (node (lf 122609976533143) (lf 1130488178931875862) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293449) (lf 999881586957287446) (lf 3293449) (lf 3293449))) (node (node (lf 2214830093) (lf 109961363914776) (lf 2214830093) (lf 2214830093)) (node (lf 1107986125593821334) (lf 963870382929657910) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15369789635) (lf 1130534359494672422) (lf 15369789635) (lf 15369789635)) (node (lf 3359031) (lf 15570599972) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122439) (lf 3416479) (lf 1900632) (lf 1122439)) (node (lf 55528357404677) (lf 109961632350236) (lf 55528357404677) (lf 55528357404677)) (node (lf 56630687899719) (lf 1080969471202115648) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449960551) (lf 104462731952136) (lf 7449960551) (lf 7449960551))) (node (node (lf 2214731785) (lf 1026920777309929483) (lf 2214731785) (lf 2214731785)) (node (lf 26941055131685) (lf 11543461932) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 1080989262411546724) (lf 6375989319) (lf 6375989319)) (node (lf 2039929) (lf 999876089399148556) (lf 2039929) (lf 2039929))) (node (node (lf 963853893275631750) (lf 126450951569415) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16174686381) (lf 8486403092794760036404) (lf 16174686381) (lf 16174686381)) (node (lf 66526963769369) (lf 1130491477735243802) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227925) (lf 10335485978) (lf 3227925) (lf 3227925))) (node (node (lf 2214846487) (lf 9150449835259330035736) (lf 2214846487) (lf 2214846487)) (node (lf 4228309039) (lf 1035927976967716918) (lf 4228309039) (lf 4228309039)) (node (lf 1892455) (lf 138000521101360) (lf 1892455) (lf 1892455)) (node (lf 3260741) (lf 15570616358) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 286739) (lf 3277139) (lf 909820589123387434) (lf 286739)) (node (lf 35736342700049) (lf 1116976278525394968) (lf 35736342700049) (lf 35736342700049)) (node (lf 869299194305052832) (lf 136352864600136) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 9076843046387410583718) (lf 1130534361105285182) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 221195) (lf 83569997447179) (lf 1044946177378304068) (lf 221195)) (node (lf 125906229436549) (lf 8265042150715703230492) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453701) (lf 8412724213885960978504) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507192107241) (lf 909801897425715208) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5570256915) (lf 15436177510) (lf 5570256915) (lf 5570256915)) (node (lf 8707709976289488437388) (lf 1008900880974168108) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839151171) (lf 138004279656456) (lf 5839151171) (lf 5839151171)) (node (lf 210014640521278) (lf 1044946174157078548) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 84122774184073) (lf 774702704831594520) (lf 84122774184073) (lf 84122774184073)) (node (lf 1482805) (lf 109963377180726) (lf 1482805) (lf 1482805)) (node (lf 123710025162959) (lf 1130507970812559392) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326241) (lf 111061412429856) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1597603) (lf 3408231) (lf 111063425695806) (lf 1597603)) (node (lf 123708011454617) (lf 94568469331996) (lf 123708011454617) (lf 123708011454617)) (node (lf 14161600707) (lf 131956428636256) (lf 14161600707) (lf 14161600707)) (node (lf 15638241481) (lf 138003608223824) (lf 15638241481) (lf 15638241481))) (node (node (lf 95118293049477) (lf 1080949681804935196) (lf 127558247759960) (lf 95118293049477)) (node (lf 127005875364007) (lf 8855446047466539712540) (lf 127005875364007) (lf 127005875364007)) (node (lf 127556839325892) (lf 8855446079352376918102) (lf 127556839325892) (lf 127556839325892)) (node (lf 2023651) (lf 7453223273088327909388) (lf 2023651) (lf 2023651))) (node (node (lf 29138736029701) (lf 963880280748900424) (lf 29138736029701) (lf 29138736029701)) (node (lf 11745452199) (lf 7896026217641687826484) (lf 11745452199) (lf 11745452199)) (node (lf 52232775720983) (lf 1130485979774369812) (lf 52232775720983) (lf 52232775720983)) (node (lf 3318163) (lf 111060741341206) (lf 3318163) (lf 3318163))) (node (node (lf 10470252682) (lf 8855247886883911794712) (lf 10470252682) (lf 10470252682)) (node (lf 65425170161703) (lf 7896107283534492270646) (lf 65425170161703) (lf 65425170161703)) (node (lf 141302345490593) (lf 1130534359360454692) (lf 141302345490593) (lf 141302345490593)) (node (lf 3440941) (lf 127554086895648) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221568645) (lf 3359091) (lf 122059079008326) (lf 13221568645)) (node (lf 15235063971) (lf 8412526031313100505116) (lf 15235063971) (lf 15235063971)) (node (lf 15369576645) (lf 900825485704495168) (lf 15369576645) (lf 15369576645)) (node (lf 1941733) (lf 6125012661583527231496) (lf 1941733) (lf 1941733))) (node (node (lf 1695889) (lf 1035926877187244039) (lf 1695889) (lf 1695889)) (node (lf 127555161325704) (lf 100067101294636) (lf 127555161325704) (lf 127555161325704)) (node (lf 13557596300) (lf 136347495776346) (lf 13557596300) (lf 13557596300)) (node (lf 974935) (lf 9395961868) (lf 974935) (lf 974935))) (node (node (lf 47830433718291) (lf 125351037190155) (lf 47830433718291) (lf 47830433718291)) (node (lf 11216124826914795126800) (lf 7379562419573154644020) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1108007568553951382) (lf 1130496975025029142) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3244301) (lf 720660608680460314) (lf 3244301) (lf 3244301))) (node (node (lf 88521223397517) (lf 125354526933016) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953559213) (lf 1035927976699183158) (lf 12953559213) (lf 12953559213)) (node (lf 1035953273856082082) (lf 1130511270018580522) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3211583) (lf 1044946175230820388) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1122313) (lf 3441023) (lf 15973810286) (lf 1122313)) (node (lf 10773348927598900822020) (lf 125354795368476) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98530627489893313900199942) (lf 9150593972437638709312) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449960495) (lf 9127460872) (lf 7449960495) (lf 7449960495))) (node (node (lf 5436088337) (lf 12885426187) (lf 5436088337) (lf 5436088337)) (node (lf 1351106279510458380) (lf 11543593004) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14966972619) (lf 1130480481410842632) (lf 14966972619) (lf 14966972619)) (node (lf 25233924184) (lf 7453205263087864905748) (lf 25233924184) (lf 25233924184))) (node (node (lf 1253401) (lf 85772107743256) (lf 1253401) (lf 1253401)) (node (lf 16174817457) (lf 8265105214304626065460) (lf 16174817457) (lf 16174817457)) (node (lf 6376087579) (lf 1130500273828397082) (lf 6376087579) (lf 6376087579)) (node (lf 3277079) (lf 855768597501820954) (lf 3277079) (lf 3277079))) (node (node (lf 4228112411) (lf 8412616101106624823320) (lf 4228112411) (lf 4228112411)) (node (lf 12886466742) (lf 109964048269376) (lf 12886466742) (lf 12886466742)) (node (lf 13208400242012121219142) (lf 1130534360165761072) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3211591) (lf 909818390100131878) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3227993) (lf 107763951239216) (lf 1138821)) (node (lf 87046201075363972919820312) (lf 8855446045267516456984) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 1153027620231053472) (lf 126458199326806) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 128108608659657) (lf 1130514570432561222) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1269899) (lf 774704900767711243) (lf 999907975236354118) (lf 1269899)) (node (lf 56628540203047) (lf 8412679153700431380508) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453641) (lf 9150611991234194735176) (lf 44535120453641) (lf 44535120453641)) (node (lf 9445818464107210014896) (lf 999873890375827464) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14161191059) (lf 16107044875) (lf 14161191059) (lf 14161191059)) (node (lf 4228259887) (lf 1116987273641672748) (lf 4228259887) (lf 4228259887)) (node (lf 1728707) (lf 1130488178260787212) (lf 1728707) (lf 1728707)) (node (lf 17248952545) (lf 693636811892932630) (lf 17248952545) (lf 17248952545))) (node (node (lf 720660063086346376) (lf 774702705905336344) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1387137825643986964) (lf 125356540198966) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123160269340878) (lf 1130525562998865952) (lf 123160269340878) (lf 123160269340878)) (node (lf 3162407) (lf 15570567200) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409359877) (lf 3391851) (lf 15570812990) (lf 1409359877)) (node (lf 1008911880453062808) (lf 774704903854850076) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1613893) (lf 131956697071716) (lf 1613893) (lf 1613893)) (node (lf 16712016073) (lf 16846225496) (lf 16712016073) (lf 16712016073))) (node (node (lf 6346382602072256233604) (lf 11543085067) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15637733541) (lf 8855464061865049227292) (lf 15637733541) (lf 15637733541)) (node (lf 127556839309448) (lf 8855464093750886432854) (lf 127556839309448) (lf 127556839309448)) (node (lf 2056403) (lf 93467883945996) (lf 2056403) (lf 2056403))) (node (node (lf 10537312403) (lf 1008916277022687304) (lf 10537312403) (lf 10537312403)) (node (lf 16040452263) (lf 8486322028001467220020) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151126) (lf 1130500273425743892) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3482023) (lf 15570485270) (lf 3482023) (lf 3482023))) (node (node (lf 18143888236565) (lf 7896026202248525037592) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015642841255) (lf 8486403093894271664182) (lf 105015642841255) (lf 105015642841255)) (node (lf 140752589668512) (lf 1130507971215212582) (lf 140752589668512) (lf 140752589668512)) (node (lf 3211569) (lf 91270471270436) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074183301) (lf 3408249) (lf 13556711498) (lf 11074183301)) (node (lf 12013887651) (lf 7379517370382741323804) (lf 12013887651) (lf 12013887651)) (node (lf 1876165) (lf 8412679173491640680512) (lf 1876165) (lf 1876165)) (node (lf 62129856929895) (lf 693629114774667272) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695879) (lf 12214255623) (lf 1695879) (lf 1695879)) (node (lf 90068884478223274941366282) (lf 8264961094718503436332) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 9150612004428334268512) (lf 1695823) (lf 1695823)) (node (lf 7986667575) (lf 7453340366678639755276) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517438318590189256710) (lf 9329000538) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879702701) (lf 8412580087702768582708) (lf 11879702701) (lf 11879702701)) (node (lf 53332287348809) (lf 1130511268676403222) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162383) (lf 93468823470106) (lf 3162383) (lf 3162383))) (node (node (lf 103914654638229) (lf 136349643374616) (lf 103914654638229) (lf 103914654638229)) (node (lf 12684992669) (lf 8412724203990356328502) (lf 12684992669) (lf 12684992669)) (node (lf 1603336999258325028) (lf 138000118513706) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408193) (lf 7453277330577507614758) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79791760533807327459983364) (lf 774702708119928856) (lf 891817185730150462) (lf 79791760533807327459983364)) (node (lf 99517413499043) (lf 136349911810076) (lf 99517413499043) (lf 99517413499043)) (node (lf 127007083520195) (lf 1035933474525855808) (lf 127007083520195) (lf 127007083520195)) (node (lf 132507192058031) (lf 7231979435594699227144) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11879456909) (lf 14362001419) (lf 11879456909) (lf 11879456909)) (node (lf 97318390292621) (lf 7896071249239915102252) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 1130493675550572552) (lf 16040845519) (lf 16040845519)) (node (lf 16712122600) (lf 7453250299084138692628) (lf 16712122600) (lf 16712122600))) (node (node (lf 18143619768329) (lf 702645110793535512) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466419) (lf 1008905279020679220) (lf 1466419) (lf 1466419)) (node (lf 745501) (lf 1130512368456482842) (lf 745501) (lf 745501)) (node (lf 3490073) (lf 909811792493494298) (lf 3490073) (lf 3490073))) (node (node (lf 6375858207) (lf 9150485864056349065240) (lf 6375858207) (lf 6375858207)) (node (lf 1581121) (lf 125357211287616) (lf 1581121) (lf 1581121)) (node (lf 128108608643271) (lf 2056272) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342663) (lf 7453277332776530870314) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286725) (lf 3293515) (lf 11409162282) (lf 286725)) (node (lf 53328528793625) (lf 963853890255241240) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115691421873) (lf 117661166649416) (lf 106115691421873) (lf 106115691421873)) (node (lf 128108608413863) (lf 1130511271360757822) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13490004101) (lf 900803497686532120) (lf 104459510874174) (lf 13490004101)) (node (lf 15369347237) (lf 8412580074508629049372) (lf 15369347237) (lf 15369347237)) (node (lf 127008023109831) (lf 8412679177889687191624) (lf 127008023109831) (lf 127008023109831)) (node (lf 1080995317645164718) (lf 7453367386077380771848) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1204243) (lf 15033171975) (lf 1204243) (lf 1204243)) (node (lf 103915460010125) (lf 8265042159511796252716) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750363153) (lf 1130507969201946632) (lf 53331750363153) (lf 53331750363153)) (node (lf 2105581) (lf 9932832788) (lf 2105581) (lf 2105581))) (node (node (lf 48929945329673) (lf 8855139800492854706200) (lf 48929945329673) (lf 48929945329673)) (node (lf 3691405331) (lf 8412724202890844700724) (lf 3691405331) (lf 3691405331)) (node (lf 53332690034767) (lf 138004279803930) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293467) (lf 91270202834976) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1335431) (lf 3318163) (lf 122057602613296) (lf 1335431)) (node (lf 106113677893785) (lf 9150611964845915668504) (lf 106113677893785) (lf 106113677893785)) (node (lf 5570601027) (lf 15435874394) (lf 5570601027) (lf 5570601027)) (node (lf 136904835915977) (lf 1130534361642156102) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 80999653353768227677749252) (lf 85771235835932) (lf 1071967769371213898) (lf 80999653353768227677749252)) (node (lf 88859811120685952352403462) (lf 1035913683048022044) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852041) (lf 1026938369496268886) (lf 48933703852041) (lf 48933703852041)) (node (lf 974947) (lf 7453160222693544607756) (lf 974947) (lf 974947))) (node (node (lf 14161240211) (lf 105559156588555) (lf 14161240211) (lf 14161240211)) (node (lf 4228243495) (lf 1035922479409578028) (lf 4228243495) (lf 4228243495)) (node (lf 1720516) (lf 1130500272888872972) (lf 1720516) (lf 1720516)) (node (lf 3187075) (lf 738672808166719510) (lf 3187075) (lf 3187075))) (node (node (lf 1269787) (lf 7084360455804573614104) (lf 1269787) (lf 1269787)) (node (lf 103366241173668) (lf 7379562420672666271798) (lf 103366241173668) (lf 103366241173668)) (node (lf 6510338081) (lf 1130500274499485732) (lf 6510338081) (lf 6510338081)) (node (lf 3326247) (lf 7453376406470775062560) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 13154058308) (lf 4630618117)) (node (lf 2885984291) (lf 6715425576528734748700) (lf 2885984291) (lf 2885984291)) (node (lf 13490495683) (lf 16107044970) (lf 13490495683) (lf 13490495683)) (node (lf 1630363545429098538) (lf 7453115184498247565320) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 253959) (lf 94567328989228) (lf 253959) (lf 253959)) (node (lf 15637815461) (lf 98967589650476) (lf 15637815461) (lf 15637815461)) (node (lf 12175328513094792527882) (lf 1117015860944044122) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1126035161941164210) (lf 8781415867995595816972) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10268876933) (lf 117657073041494) (lf 10268876933) (lf 10268876933)) (node (lf 62126769446959) (lf 12080332852) (lf 62126769446959) (lf 62126769446959)) (node (lf 122609976631447) (lf 137998642053140) (lf 122609976631447) (lf 122609976631447)) (node (lf 3211529) (lf 891795195497594902) (lf 3211529) (lf 3211529))) (node (node (lf 1946378253) (lf 819738702179123224) (lf 1946378253) (lf 1946378253)) (node (lf 855784546461073558) (lf 8265105215404137693238) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7181492323) (lf 137999850078246) (lf 7181492323) (lf 7181492323)) (node (lf 3424565) (lf 111061680865316) (lf 3424565) (lf 3424565)))) (node (node (node (lf 188423) (lf 3539321) (lf 1900624) (lf 188423)) (node (lf 55528357404707) (lf 819740901202378780) (lf 55528357404707) (lf 55528357404707)) (node (lf 47833655337027) (lf 1026926274868363328) (lf 47833655337027) (lf 47833655337027)) (node (lf 62129856897103) (lf 7453250292487068925960) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 2214731789) (lf 900819985864507403) (lf 2214731789) (lf 2214731789)) (node (lf 94569476931722) (lf 105564659515436) (lf 94569476931722) (lf 94569476931722)) (node (lf 5302214727) (lf 9150666047623862812768) (lf 5302214727) (lf 5302214727)) (node (lf 16577781943) (lf 909804095912099852) (lf 16577781943) (lf 16577781943))) (node (node (lf 118209782161559) (lf 1117015862219309152) (lf 118209782161559) (lf 118209782161559)) (node (lf 132504104607919) (lf 900818887560986676) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526426882073) (lf 1130525562327777302) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326223) (lf 7453277323980437848090) (lf 3326223) (lf 3326223))) (node (node (lf 846763051944411276) (lf 8486367048604578218008) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592311) (lf 8486529194683838267446) (lf 4362592311) (lf 4362592311)) (node (lf 1062977070778040484) (lf 1130507971886301232) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3178821) (lf 11140726822) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 155659) (lf 3260753) (lf 130853293113386) (lf 155659)) (node (lf 53328528777241) (lf 1035911484024766488) (lf 53328528777241) (lf 53328528777241)) (node (lf 141300197744801) (lf 126457259802696) (lf 141300197744801) (lf 141300197744801)) (node (lf 135805189808295) (lf 138001460691006) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 13490135177) (lf 1008889888743620632) (lf 127556100227134) (lf 13490135177)) (node (lf 99517413499013) (lf 9150449837458353291292) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466157489772093574) (lf 1008916274136957000) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 202317723713616) (lf 8191246156226359771144) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 5570207763) (lf 15301959780) (lf 5570207763) (lf 5570207763)) (node (lf 8707655931444491223180) (lf 8265105209906579554348) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 101553901350691461298454544) (lf 137997836746760) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7449862207) (lf 7453376399873705295892) (lf 7449862207) (lf 7449862207))) (node (node (lf 10330573015638421454856) (lf 7084324427007554584600) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12282388643) (lf 8855473082258443518004) (lf 12282388643) (lf 12282388643)) (node (lf 6376054863) (lf 1130496975696117792) (lf 6376054863) (lf 6376054863)) (node (lf 3211553) (lf 7453277327278972731424) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597579) (lf 3457381) (lf 7453376415266868084784) (lf 1597579)) (node (lf 123708011454621) (lf 1080947480969691160) (lf 123708011454621) (lf 123708011454621)) (node (lf 14161584323) (lf 125359358771296) (lf 14161584323) (lf 14161584323)) (node (lf 16175145189) (lf 138004280197194) (lf 16175145189) (lf 16175145189))) (node (node (lf 95118293082253) (lf 85769020735495) (lf 15569977424) (lf 95118293082253)) (node (lf 15503581351) (lf 8412724189696705167388) (lf 15503581351) (lf 15503581351)) (node (lf 110514274869385) (lf 1117010363385856086) (lf 110514274869385) (lf 110514274869385)) (node (lf 679987) (lf 8191048000041778364428) (lf 679987) (lf 679987))) (node (node (lf 29138736029715) (lf 1026926277485690944) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702695) (lf 100067638165556) (lf 11879702695) (lf 11879702695)) (node (lf 1605780) (lf 1130514566540247052) (lf 1605780) (lf 1605780)) (node (lf 3252619) (lf 7453277321781414592534) (lf 3252619) (lf 3252619))) (node (node (lf 10404368998033204142090) (lf 8264952076524132401176) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 103366241058964) (lf 8486367065097252634678) (lf 103366241058964) (lf 103366241058964)) (node (lf 6510288929) (lf 1130514568150859812) (lf 6510288929) (lf 6510288929)) (node (lf 3260715) (lf 1044946174962384928) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9463472261) (lf 3441009) (lf 111063962566726) (lf 9463472261)) (node (lf 11208532131) (lf 7896017197248293535772) (lf 11208532131) (lf 11208532131)) (node (lf 15369543875) (lf 8265042170506912530496) (lf 15369543875) (lf 15369543875)) (node (lf 16175177957) (lf 7453160220494521352200) (lf 16175177957) (lf 16175177957))) (node (node (lf 81605370723245044590002182) (lf 900818886352863239) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 127555161342116) (lf 8412526040109193527340) (lf 127555161342116) (lf 127555161342116)) (node (lf 13624713357) (lf 1080990361923141722) (lf 13624713357) (lf 13624713357)) (node (lf 8121147479) (lf 108861046964236) (lf 8121147479) (lf 8121147479))) (node (node (lf 12147925125) (lf 123151745499143) (lf 12147925125) (lf 12147925125)) (node (lf 62126769446929) (lf 12080463924) (lf 62126769446929) (lf 62126769446929)) (node (lf 135804653068439) (lf 1130491477466808342) (lf 135804653068439) (lf 135804653068439)) (node (lf 3326217) (lf 127553415872534) (lf 3326217) (lf 3326217))) (node (node (lf 1946329101) (lf 117657945423896) (lf 1946329101) (lf 1946329101)) (node (lf 1107989974220062870) (lf 8855401025763917086774) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15369789603) (lf 1130500274902138922) (lf 15369789603) (lf 15369789603)) (node (lf 3408183) (lf 7453340379872779288612) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1237127) (lf 3359103) (lf 15972810840) (lf 1237127)) (node (lf 55528894275589) (lf 117658213859356) (lf 55528894275589) (lf 55528894275589)) (node (lf 56630151012419) (lf 1116998268757950528) (lf 56630151012419) (lf 56630151012419)) (node (lf 61030076833871) (lf 107761266884616) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 3288473609) (lf 1035927979182309430) (lf 3288473609) (lf 3288473609)) (node (lf 26941055131661) (lf 123156845821996) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 1117019159479009382) (lf 7449731143) (lf 7449731143)) (node (lf 206716307161176) (lf 82473304375316) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 7896026202252887867526) (lf 131948912394247) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 132504104607917) (lf 8855337974269622157364) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426767385) (lf 1130493676758532122) (lf 66526426767385) (lf 66526426767385)) (node (lf 3277077) (lf 122056126218266) (lf 3277077) (lf 3277077))) (node (node (lf 4228128799) (lf 7896107267041817853976) (lf 4228128799) (lf 4228128799)) (node (lf 11732417495893667069982) (lf 8855473083357955145782) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 61029808365639) (lf 138000521166896) (lf 61029808365639) (lf 61029808365639)) (node (lf 3293509) (lf 130853024677926) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 548883) (lf 3359063) (lf 999892582073499690) (lf 548883)) (node (lf 53330676293657) (lf 8412724187497681911832) (lf 53330676293657) (lf 53330676293657)) (node (lf 1153027620231151792) (lf 14362034262) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 9076870067985174806694) (lf 1130512371275055172) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 352267) (lf 83572212711448) (lf 107758045757508) (lf 352267)) (node (lf 8412526040113556504708) (lf 900805694495195164) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964805) (lf 1008916274808094792) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507192074417) (lf 8191264170624869285896) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10134659219) (lf 1106026) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 1035922479141044268) (lf 1433647) (lf 1433647)) (node (lf 5839151123) (lf 1130534357481406472) (lf 5839151123) (lf 5839151123)) (node (lf 17249018097) (lf 8781559987581718446100) (lf 17249018097) (lf 17249018097))) (node (node (lf 88520954929289) (lf 8264916047727113371672) (lf 88520954929289) (lf 88520954929289)) (node (lf 29140480991253) (lf 117659958689846) (lf 29140480991253) (lf 29140480991253)) (node (lf 123160269340878) (lf 1130512368859136032) (lf 123160269340878) (lf 123160269340878)) (node (lf 3178789) (lf 10738073632) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7158066364012550996100) (lf 3424615) (lf 12751339582) (lf 7158066364012550996100)) (node (lf 123708011454609) (lf 7084324429206577840156) (lf 123708011454609) (lf 123708011454609)) (node (lf 15235342531) (lf 136354475212896) (lf 15235342531) (lf 15235342531)) (node (lf 136905372803273) (lf 16846225488) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10537246853) (lf 1116978478823964700) (lf 1071978764487606360) (lf 10537246853)) (node (lf 8486322024707295297670) (lf 9150593952646429409308) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 110514207752328) (lf 9150593984532266614870) (lf 110514207752328) (lf 110514207752328)) (node (lf 2023635) (lf 1044925282898968588) (lf 2023635) (lf 2023635))) (node (node (lf 10182728842672787832836) (lf 1008916274136809479) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12819226795) (lf 819754094268170292) (lf 12819226795) (lf 12819226795)) (node (lf 48934106488855) (lf 1130491477332590612) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326211) (lf 10066984982) (lf 3326211) (lf 3326211))) (node (node (lf 85772310036618) (lf 100065759117336) (lf 85772310036618) (lf 85772310036618)) (node (lf 11437512784544503578662) (lf 900819987072614454) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 17181712606) (lf 1130496976098770982) (lf 17181712606) (lf 17181712606)) (node (lf 3457325) (lf 999887084515426336) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000375941) (lf 3391859) (lf 15570878534) (lf 10000375941)) (node (lf 11476983971) (lf 8486313007608072929308) (lf 11476983971) (lf 11476983971)) (node (lf 15369576645) (lf 8855337980866691924032) (lf 15369576645) (lf 15369576645)) (node (lf 15906676909) (lf 84671522357256) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433739) (lf 1080962874132037639) (lf 1433739) (lf 1433739)) (node (lf 1400875) (lf 7084369473998944649260) (lf 1400875) (lf 1400875)) (node (lf 15839346828) (lf 1117024657037197402) (lf 15839346828) (lf 15839346828)) (node (lf 974903) (lf 122055186694156) (lf 974903) (lf 974903))) (node (node (lf 47830836387863) (lf 125353654517850) (lf 47830836387863) (lf 47830836387863)) (node (lf 91882494649641645491191824) (lf 7896071253637961613364) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1108003719927611542) (lf 1130500273559961622) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3260685) (lf 91269800181786) (lf 3260685) (lf 3260685))) (node (node (lf 86322065875085) (lf 126454038577176) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953559197) (lf 100062672404534) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 1130512369530224682) (lf 1876069) (lf 1876069)) (node (lf 3244351) (lf 93469628776486) (lf 3244351) (lf 3244351)))) (node (node (node (lf 40133852209157) (lf 3473791) (lf 7305793463174249873470) (lf 40133852209157)) (node (lf 11611185315) (lf 126454307012636) (lf 11611185315) (lf 11611185315)) (node (lf 98531217785703672605851654) (lf 8486529200181396406336) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927759) (lf 9127526408) (lf 7449927759) (lf 7449927759))) (node (node (lf 5436219409) (lf 13422362631) (lf 5436219409) (lf 5436219409)) (node (lf 1351104630041640972) (lf 131952938975276) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040714443) (lf 1130485978969063432) (lf 16040714443) (lf 16040714443)) (node (lf 140754200477928) (lf 91269397528596) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 18143619768341) (lf 7084252369413516525592) (lf 18143619768341) (lf 18143619768341)) (node (lf 16174686353) (lf 8412679166894570913844) (lf 16174686353) (lf 16174686353)) (node (lf 6107521051) (lf 16845586458) (lf 6107521051) (lf 6107521051)) (node (lf 3293463) (lf 8191210137324945391642) (lf 3293463) (lf 3293463))) (node (node (lf 6375596059) (lf 8486403077401597247512) (lf 6375596059) (lf 6375596059)) (node (lf 12886466734) (lf 117660629778496) (lf 12886466734) (lf 12886466734)) (node (lf 13208400242012121219110) (lf 16845881406) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3227975) (lf 999890383050309670) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 108863462883376) (lf 1204357)) (node (lf 87046201075363972919820304) (lf 9150593950447406153752) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1153027620096835744) (lf 14362165334) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 15638257893) (lf 138001997496390) (lf 15638257893) (lf 15638257893))) (node (node (lf 1400971) (lf 10469212167) (lf 127556637098054) (lf 1400971)) (node (lf 10846928735012479320070) (lf 8486466129995403804700) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933166964745) (lf 1035937872572366920) (lf 48933166964745) (lf 48933166964745)) (node (lf 1085498367919587504) (lf 127552476282888) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10403111059) (lf 16643981323) (lf 10403111059) (lf 10403111059)) (node (lf 7449485359) (lf 8486511174787770613804) (lf 7449485359) (lf 7449485359)) (node (lf 1728659) (lf 1130491476795719692) (lf 1728659) (lf 1728659)) (node (lf 17248952513) (lf 87970996813846) (lf 17248952513) (lf 17248952513))) (node (node (lf 87971199107220) (lf 8855211858086892765208) (lf 87971199107220) (lf 87971199107220)) (node (lf 169328347742228) (lf 126456051843126) (lf 169328347742228) (lf 169328347742228)) (node (lf 14967029966) (lf 138004279853088) (lf 14967029966) (lf 14967029966)) (node (lf 3211559) (lf 7453340377673756033056) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483101701) (lf 3441003) (lf 130854635290686) (lf 2483101701)) (node (lf 1008911880453062800) (lf 8264916049926136627228) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 55530236715075) (lf 136354743648356) (lf 55530236715075) (lf 55530236715075)) (node (lf 9150666052579048063176) (lf 138004682096728) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 253969) (lf 11543863340) (lf 253969) (lf 253969)) (node (lf 11879637129) (lf 1035913683316555804) (lf 11879637129) (lf 11879637129)) (node (lf 1663051) (lf 1026943867054456922) (lf 1663051) (lf 1663051)) (node (lf 2056371) (lf 7010528436916257636364) (lf 2056371) (lf 2056371))) (node (node (lf 12147925139) (lf 1026930675532202056) (lf 12147925139) (lf 12147925139)) (node (lf 16040583343) (lf 8855256909476329340980) (lf 16040583343) (lf 16040583343)) (node (lf 103367511405016791359471638) (lf 16845537300) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3514795) (lf 7305766419586253045782) (lf 3514795) (lf 3514795))) (node (node (lf 18143888236557) (lf 819738701105381400) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015642841239) (lf 900819988146356278) (lf 105015642841239) (lf 105015642841239)) (node (lf 17181712544) (lf 1130511269750145062) (lf 17181712544) (lf 17181712544)) (node (lf 3244337) (lf 1044928583044513828) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221666949) (lf 3424633) (lf 122059347443786) (lf 13221666949)) (node (lf 15235113123) (lf 7896026204447548293148) (lf 15235113123) (lf 15235113123)) (node (lf 1613957) (lf 8486466149786613104704) (lf 1613957) (lf 1613957)) (node (lf 7584211051) (lf 87970057289736) (lf 7584211051) (lf 7584211051))) (node (node (lf 1695919) (lf 12214255627) (lf 1695919) (lf 1695919)) (node (lf 10994736874783114616842) (lf 8412535047308448284716) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 5436465227) (lf 1035951066711900256) (lf 5436465227) (lf 5436465227)) (node (lf 16712130791) (lf 1044939576550342668) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517546404981246148614) (lf 136348770959450) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106114751783085) (lf 8486367063997741006900) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769431) (lf 1130512368188047382) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211535) (lf 7453250302382673575962) (lf 3211535) (lf 3211535))) (node (node (lf 103914654638221) (lf 7896071238244798824472) (lf 103914654638221) (lf 103914654638221)) (node (lf 864795044384964764) (lf 8486511180285328752694) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1603336999258325028) (lf 1130525563669954602) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3440961) (lf 104464745218086) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740205138888510980100) (lf 810731505138958360) (lf 8191246185913173721150) (lf 9740205138888510980100)) (node (lf 125905692565667) (lf 7379562406379015110684) (lf 125905692565667) (lf 125905692565667)) (node (lf 118211393167559) (lf 8855473088855513284672) (lf 118211393167559) (lf 118211393167559)) (node (lf 131957436235982) (lf 7305766411889671651336) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10805715081) (lf 14362435670) (lf 10805715081) (lf 10805715081)) (node (lf 95119232770189) (lf 8265006130714777223212) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071978770998051014) (lf 1130494775062216712) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17181909224) (lf 104463537258516) (lf 17181909224) (lf 17181909224))) (node (node (lf 48930482233367) (lf 8264843990133075312664) (lf 48930482233367) (lf 48930482233367)) (node (lf 3691421747) (lf 1026919677798596660) (lf 3691421747) (lf 3691421747)) (node (lf 794653) (lf 1130514567479771162) (lf 794653) (lf 794653)) (node (lf 3162395) (lf 84668301574170) (lf 3162395) (lf 3162395))) (node (node (lf 1318945) (lf 963853889181499416) (lf 1318945) (lf 1318945)) (node (lf 35738356162593) (lf 126456722931776) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108608643239) (lf 2056280) (lf 128108608643239) (lf 128108608643239)) (node (lf 3457353) (lf 1044931881982099498) (lf 3457353) (lf 3457353)))))))
set_option maxRecDepth 524288 in
private def p39739 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11da916c4eb09de3872915c7fd0e73033c39c8766a3eb1e743d287270e6a1d143fd91f4a4531d84067522781360cdc17282ff05994896067875d0ec21c9c39787450fee47d68fa807ea44721643fb522185fe0b9290fc4b30a4d4876034806b1b81486e27a859ea4330a8490bc24305d1484e12582a09bdf14cc6f7520b8e0a1c0435f86b3079a107c1fa5101885214e423d4db180620ba26c8c069053e46541218dcf066e0ba2694d1c91b212cae117859a965315342cf48c39bd6445c6f4400d9c0a0cec88091c3242600341fb83fb07820ac46f283fd064a025c69482ef0e061c0435088c30d1a358c71b81f3057a36046d891af0376482a461cb290cda2caa006ce05242644048e19197067601c490b83f707f60f041588de51a520ff4177800d09ba139427888c301c208dc2cd8e349187231c33688c2a42f0cec382870122fd003604b82ef01d2003290ad1171c45484e88091c3232e3742908c107022245e46b9520f9afa445c6bf520d80f600140ad435786ae033a905c0e9008a48260538351240f1d4c902c86b0f79480e8fd80cea3cf479c067520190b21dca8ffc5391ab147ee3b991f390b21d828f3c76323cb18140ad51018676475c8f2809b23aa01c470287050e020fdc1fd80e107fa107c1e091c922020bac8f343578eca0d5c8f4c7350f81479e381870123e6479c8f491f909ea1a848fd81f31ac635848fec68d0c82311a8fdc2bd1b0d47e68fb8d8503f635328fbc1f303ee359a8f9d1f31bc947d60048476a3e747bc26e800d01de0aec8f8c2bd1a29003618f835123221eec006806700d61c9c6aa8d5f0f52445c16e86411ac147be04a80971ae547b607b80ef1a1d440612780590e0a1c0c35f86bd0d7646241d48129052e440415e91eb889e17928f2c33b013647540388e050e0a1c041fb83fb07fa0f048eb841f01c247248f28dd11ab237946bb832503e6025426e8067232203dc6fe51e99aea07cc6ab51e79ae607cc6aa51e59bca478e8f18da8a313026c0ed9188a3c70bb46e851e190d21dc28efc07b23bb033c8c6d18d0e89476e29c8162a3b3211c3c251d78e0a1c0407d917ea3ab095c17451d387620ff48e351d1863601a406791910ec20ff439783f50f420ec414f51cfa32a0ff41d883f4a39b07cc0ad51cb86760f328e4c1d5235d471e1a8910f053d4716434879ca3871c143818311062a027c19b91c184a20ba28dfc8690fe546f63c091bb90d61d7a8dcc33108160fda8dbc78d043546063828701230146d61fb80e107fa13748d9c219019e46c68c6878ca35f02740da518ba31606fc04d8d32a3071afc359806f00e20f348c151ad8e4e1d1403d51ab822e05aa8d4c775108e1e8a8d3c15b00f646963b888690e89468e435876aa34321c442a5197813e465a87cc0a121f1467e3bb824b053e467639a87a4a33708bc2de483d90da20f28ccc7a5019e1cd43b25197866e0b928c9c09d2325031e06480c7232b092c14f5193823e06e28c8c351231f033c3dd918d90d21d728c5c1bb037a06fc6a58d332313015c05e518789da13a48c2ce27222e38c28c1c0db07f5214606983fa8e7b1cf4428518181a604048bfc41f07ed4576365915d0e2545f622e85e4a2f7115c2935179813a06e28bbc4f90b3d433636590cca2eb13e42db51738d961bc28b8c33f07ed45be38187010fa70dd435247418e821f4a12cc25904b61b1a8b6c6270ded45768ae886ea2d7059c1e640b18162136a8b4c43d09b5459e36686eea2cb1b2c38a51638de645861cd915f90ba1f1643687c48e77217c39d87df080145763a1885b0de5456e36c846d0a7545661c483a8a27f44fc1fb515788a6149a8aac12b0735454e0958528a2a31b8c3be514f8e2e453631c86f8a2631c5c898514b8d961bca8a4c63d0df9451e87f8036a283146c8a051458dae1c528a1c217080545060a685288f9b21c43e6513f81be167289ec51b2277050c29447c78f8e100c39d87dea27321bc43887c2a26f0dfc1cd5135811e12ea899c15907711df638d86fa8e7f1cfc3be51318c421bda897c6370ded44b611785bea2571cec3e883b8902f21c440b5129a24e1b1a3c5c78b06f321843e3436786f20d9c0705127806200cc2ea51258dba1584891c1590a79448635d90d6a23f0d3c10a8404a23b0cd4171511b8caa117426951198e321bda425c7110d1e21bc438884aa22f02842798433099944560c99113822e0542888c7190dfd443e3ce910d90d21eea885c4f90a9a165a884c3d50e19441e06a823a9d23126c748510580e6122c3728488a20701b407f81990121181642387748bfb122c2fe86050d8d440606c80dd006d43fe12982550d8d154e372855300e613cc24550fd80e613cc24450fb8142344c87cc4f5099943de07f8197047143d627e80e0a1e71c6c37f50f18dbe1bf2877c4df0a1943b607f8197047543ae081837aa1d311d4873c50921cb1fcc871c8691011438619986868ab3156435b8552a1bf34342bc8d12a1bb0a541408036a1b70f7438650d98d7a435e1eb870ca1ab1bc42ed90d390ba20ae436882aa1a31af4867c6590e19433637887132197216c864c87110dd431e36785670de5431638c86fa8367049c0d950c38da21bca860c51d0a3e00da85fc34b0d2542f612b8335056d42ee85d855f0ac6313a85dcc4d0ad2316a254c46d0951) (ReplayFast.packedGroup 6 0x462268cc17d02f234dc8e48d1890df21c44379164a42335cc3208d7ea30303fc8c050dfa1be33e2403c7010e0613f4352868481830d0c2f7833f07f6465c1a983430bde0cfc35f86b30e021c0c1d883cd07ee0ff406084fb06af1a2434286010d4903068c991ef0f8248741ab80c101ee376c8f684f709fa37146c08e351c52387c8ca84290af21e944138807098947b635d86b30d121a1431286148f830c6418d8db686af48748c983510f7e21643d083570f8246546dd47c1a43a36dc14f82451bc20b246d2435786a21efc42c87a10e9248748f78357232a0a7c6808dd7000e48dc03f435786a21f044138811243a35c46e08cff06ae1a2c34284dd09fa46440fb8dc886af3714270849d231e143c0fb85a11b9213f42cd4353868617bc19f917107fa0fec1d882b107821a04344868b22de13ec27e82bd058647b41a9835b0f7e2164396877323b60c641ab51db80ce377c6eb921103f6476a1abc067067e1a2427e84fb09ee025c1ab91f903f645e47118d131b6638b40838247007e10a400d4353a3da355418c83531ac6357c3df8d5119ee12740358859007e1d2403f527b89da13a4397527981f248d293bc11922f10d5e34086890d1613741ab52759b3207b46b05255a4aa35340f58d4ea3cb363c0f581ed1ae6464c6aa4677a3ca01a43b187a3019e19dc153527385ba49c606791bb0f55498e43487a8a49f498c9278d24a4df05f403d526d9bb2445c6eb51d1813e0cdc17282e905d6090c8e8526ba3e64652934c8590f41499e6aa8d3b1a0249960bc815aa4c70bcc1778da4a4a31e4491dc8590e91482e68691171a15458603491609abb19046e14b2b89d613bc397cdc3222e3702393c067019e47ec0b145ef801a38146f285ef24a21cbc3938dc28e6b14c429c859f1b911c9e88b8dc109de354c033923b063e1afc35983cd24160fd442283fd01be0cdc5958db7012e033c3ae8dc50e4e1a343dd83588e5f17bc7028de5063e0034034884501ae037c19b9263222e13340198421085a45e43978d5f1aba355427785f324261e9439a87fb08ee125c6b2472fa3de445c034831f1ba237e46bb824b09de17cc0f982a10f421cbc3b08dfd01ee033a931d2511bf549862f98e24a4bf0604715525d893e38aa92dc42d09b5496604982f30155473e88b8e1e8e57092c03482dd0f521eac393872b0f761e7c8e78350a4af457c378525583da07cc6b652538f5648141aa52519c0a00342f78845066e37443208de50e061c043508dfd0d1a311a927c2ed1a41440e0289102a2c300f403d4b2b83e607ec6b88dc9165646ba4add1610de1211635f86b3079a0fea2f7c00d1c0a21142f7895b1bf249262f98dba99c7370c2f98e1c8bdf17bc671524790d61d4a8c7d18f06a948ee07b8dc499c700346dd45ef908a17bc67191171bf548c63468e1e99c738142f98de50e061c043508e1f0d1a25b63368c468d3b0ec48ca45f19ae235fc2f991171af917be4b69193108a003470287030e0219042f78d710be635f491e8d850cca1a8466985890b6e338a2f7ce0512da21146f2800d07c217c4320923b1b9248f46e085ef0c8215dc38287030d3a098c176830d1631335691890ec8be338144b68641232647bc4228de507c217c4923924905da15dc34e47438e8621bc38a469d8e061c043328cd30d3a18e43178cd51992176c8b2924da19220a2925ce1f247a38d2924c24b00d2190418f82dd0f521eac393872b0f761e7c8ca83b107ea0ff43328352a3431ac48d08828a48f2114702896d0c8248ee38187010af219943508cd2a44f10f4293496da32647bc4228e051bca0c7c0068db71ae601a42f98dd7222e48f49138dd91bbe13ac0fb8579019e1d743af87610e4e1cac39787bb10061e844b6829f07620fd41fe866506b125b62f98dd7222e3764275896ca2ff016405e4845a32638146f2831f001a48ec88b923d108a256c6db8ddf1ae63764278923d1bbe15e40fb809900d245fc067922781ee376a8bfc09900d21d7c3b0872b0e5e200c3d082a112db0064262495b813e0cdc17282e9244e09dc16784b1238601bc38287030e02013c07c82c901220c340cb833722fd211691d923d232638146f2831f001a21144b68641248a35c44ad8dc8a48b025c034824b2426490e16e879f247f21ac3d5495b9c0a00346f2923b108a25b432084eb05ae025c18f87050e061aec35981f70af2256c6668b190c260c3416491ed019e1d843978dbb0f42484a4b6c097247a445c8c98d7f1b8638b40fb824b09e248fc8e84845812e48f488b9193063e2114346834d12da35fc6e18e2d03ee01a490984f1233147ce8f987a092db190471a896d00d2490c4ad496d89d638d404b896d0e5e1e849098dc4a48308bc20f496d8ec2033c0fb8d80908b48f48c9831f248213ac320867b108a1cbc3d0896d1b9225be034921292db1c0c380896f0d3a18944b69245199925be4b78cd3248b484c921c5791ae1490604b923d222e464c18f8d7f1b8638b4034921309e207dc3d0872f0ec2033c91fc0f71c5148f627c8b28a477381400687030e021aec359861724661a8462152398eba21a43a85237893a376a913c09f066e0b9491391c2a46b026c02780bca467197c620523180de1c149188091032e06540f152318e0a013c02881e6a45f00ec8fa807f05421d1400c87270fe6)) (q (ReplayFast.packedGroup 6 0x3f426d533fa706133270dc0651c4e4cfc70d53a1807602aa985c065013e0cd41748dc3004e00d41218251065236bc067803f0eba466443485ed2616338a9cfc06523294e761608e2ea73748ec3d653998aea15dc716539786b2443c8ca539189be01942149390a72b1a242f684df01e202540328323019e1d7c3b0886b10b21e043d587f70f424cd49c98e2325d2484c6e4539380ca4e4624e84768f3b46543ce91f5270b21a42f687bb270a1a026d9c065066a0ba46e48251064e4d4c6d9538f81de0394693538d8b5a242a9c5d18306cd4e2623a807d270f14c40ba816ca70b1a2c1ac5383805203829c0c09f06720ba401a84f709994dfe344937d8bda46629bdc0651bb238a404f8335067203c4174849d1b8609441938daf26a7033c01f9352a6f34ba470f53779c8614e46b553759ba64dce9898ddea6e338e49b7c70f1c694db6718936b8e1e38b29b4cd5b1ac24cd49a15367a58637429b2c4c524d94d8e88b8e0b26c3190426452e78e1e4b9a8c5cda123160bac0d8801505b51d9e3b380cea6bf359c2bc8d60a6bb390c2bc9184a6b735ac2758d609c2b4d6c19183251c124ba470a535ba586374c6eb92e925c54d069719340a6b3382470891170af2382a9a0cdd3064a3852703c4cd268210b4703528fa3de06c4088928ea6af0b0434d5355819e4d4e3ae88690e8a01fa9a8c49d02f201f29a7c17902b94d36032817d02b94d2e1608e02a69306ac2be81b0a68f14e46b0534586a648446c453438c82132a971c32325c54d063ae88690e8a019499fc041093201fa99ec80d102621643ed87f70ece11dc067842108520c8c2668dd8a59316b4964533b90d24ce6404850aa66f48ec406532f8c824cba99ac323002e00640d884c305c148960329224a6671c3c6ef5331a22e38b2997c57718514cb629c8726a657197c70252ad82fa4ab2994c17d257148b69168e2709ce38c2993c75d019d4c96976831d1ba54c8e8f78d732643092c8cc520f89d213b4907531f9be618046f4531da63a0ca41958dbca63b37341938e14a6370dd420d5215a42a38b2985c74526154c663208c28a62f15542485199a3320a8298ac7f310d21f9c22153138e1e378a987d30f05494c4634b8d86a61f443c1ac530d8cb617ba985c48b092601fa984c86d10af215c358530787ce2e6297cc06525f14c1619183eea60748ec3df5301a3ba020297fc0ed25fb019404052fb8a6216842cc52f9807e01ea97bc17d01da0c6c8d352f58bda1a22979cde305f636d24a4c6b30e021af404b80991b1e376493691170a72156c2de8ddb0b5a2522978c17d1b254bbe03291dea5db0c8c18c8de6a5d716b429c8c18a35b01948d652e98c1a1a22973c6411c594b9601d803d1a4649f469c52e38656378a970c3ff06b14b7e2d6850ea34f019490688270f4a0a7c00a8007234d4836032874d0eee48328c3c4f1230d47ce8f982a49b3f367c34b8da08fb3211c3ec51b1819e46c411051ada35a1d7296ecde70766355a96dc33107f54b6608881f3012e0ecc0d592b924021e0a96bd29f180146ee00d80cf23761ca28e0c8270f61369e6d38dcf013e470296ac3330d110bee12882fa8fd721643f552d38fb61ff2968c09b05fa0b92967d239019d4b363af80cea37b033c8de81aaa597033c963d2c70a114b26067850f258f438c3ae52c586661a6a961c09f06694b0694b840485f7027c17d82e6a57f494410c52bd80ca039495e4d3f82f234fa95ec0a700fa4aee91d8754a57304440ad52b786620fda95ac09705b54ace0c381811a694ac619682e8a55f464c93b819aa55b019407681ed0432056c9008790a557211c3d741b58e0a02740da9179023207a405191931a3234d40c18d4ea553204c953c7db0eb54a9605392a38f62209c3ac517f813603f4181917ea54346e46ba5299846a16fa94bc85f0fbd1ce639c8812866b095c19a82e8a52b209c399528f9ace1c3c6b55287893a4636067918d00f9217e430885ea4871d9406752179af2464c6ad51d7a372470a8eacd59221b464c6bb4353a51e0d4c94c47a98f5244341a851898496490c8ca472b80d2465414f92171ae50d4e92783f7251e46249438d7506a635c418d80690182470c04d85ef249e0ff48c191d707f603841d884f71afe360404c80f70e560d446b987bf05d2216412187a1053d0d4e06091c30136493c8ea8352a50f493c35f86b3013a464c943917900620f3417483531bc94a3e8c486bf0d662bd41b4835d18020fdc6bb919307964a5a8c4c6bf0d664a3c94a924f1aee464c94383f7079a0dd41588c4718821a048c45295a51e4a546bb529f87ce2e8294ac6bf0d66464c1e58ba1253e4a54600529f922e246c61487050e021c0c20c836306e606d48e480e1045e30cc2c48e01253b13d426b528fa51e4a6694c8d76a537457c1cc5299a3261c1435f86b30e02105c1e58c01252f2e8494ac3e71bed4a4e1ac868b0cfd4a463458680a51f35dc175919722de3792946c66519d94a2e36a858b0e294a2670584eb1c294a1604e9284a50f493c1fd528585ce4a0e0189178a503170486a420781ea033c1038508a4fb027493e527f813a00ec01e8d2b1a8249f608c81d7036d493e19f83310bdd46263328e04a2df464c38286bf0d661c041a185ef067e0fec1fb83cd0562107c34091c922de0af4927516581f6) (q (ReplayFast.packedGroup 6 0x38a248bc4650d761acc9d88dc48353245c0d492e8a7071c0438184e524624612974c0a10aea13d4266842d222e385c21091cf00820194251807f0e8e21ac3f48442835306a42708dfc9c67128c2844e1b8142133421680290e060cbc9c180e08353245c050857509ea133421691170b3610842cf853103520c8c04a81f500ca033c3ae886910121d8442c87f71c3616848e78e2b9c42129c2844e1b80ca11d470cc49f0932386248bc1a903ea15d470d84dd2782245c70e923d1ac238ac0c08e33253e38c42728e28a53f0cf49744e339ac20c8c9e28dc2922f15d470d93c109ba13ac26f84c1122e38e419e9378922f246c48b84dd0b360f8435f86b31c6636d491693bb1b9a48f41d983d1174138ce1f085830e0a1afc35987011c3e48f41e8929f1802106c11a89d9279a06047194db58d761acc19986850d1248946da53d58102497e92882209c3706a419181f50aea025403280cf0ec221643b98e1b0aee387491e84f91ac2167c088853124be05729e9c33d0d1238949e8c603100d4f3e97d859f0a6201949dd811102ba060471f4e25865e4ba434286971c494f369258d62a79701949be53bb9c4e48f46b5539d83ea02549dd537f80ca4dfa97dc4f909fa389a70dc1a9064602540fa8065019e386c2bb92fb0eba21a44048e29093a4e746f593bd8d1a142a9dbc065001201fa990c5a10a1d4bee70d846503520c8c04a81f500ca15dc6e1923799c64c82918c33d0d0a1a2430186a49c3737ec0d48323012a07d403280cf0ec221643fb875f10d61eac3c0875d10d220242ba9335066a34842cf853108ea375624f8e329b7f0ccc34286891b6b1a5c30a4d2189fa38e219ac065093a11d497d8508835307d42ba8095035212fc19a8d21270236d48c284e5239d36d627784e11c71348625f926d09c2376a19ac4f50b3e14c405084cd085a10840148035222e0f840328db5066a4e04174931d065a033c3ae876110d221643a287f71c3636fc6908dc09b7f019423a847b093217cc6df4db589ea166c2d080a1099a10b421084bf24da375491b84990fe621a440485091bb506a66da81a909ca13ac71441a99b6a0cac0fa8575012a0194067875d0ec221a442c88090fee1dcc0d492c31bb248c46eb923d09f235542cf81110a6205740c08ddca4634b0c03284292462376c6e7868d093a143c97d8474a46f01942cf8531246e11d2918d2c3058237820d4cdb5065602540fa8065019e1d8442c87730aea4f240d48dad0aee387491e84f9277a35826d6c0651b8248f427c8d530b3e0444298815d0302371a690c09f0ec221643d0875d10d21eec3a2832b00ca37a469082eb05ce00c41218251053e36b41d883b325f2357c0ba816a9a430cac91883548353027c195809503ea0194067876110b21e843fb875d10d21d1423281a91b86338c15082a50486006400383b107660ba423d807b1ac2036c29893b68353025403280cf0ec221643fb842903524f2c06f859f0a62348423a53cb813e1d74434874500ca0ba41288da3007e01fc690c49f1b8d06a6214809f00ca033c3b088590fee17cc23d85310b3e037c17482432331009e04f809500ca033c2ba832d05f64b4417282e905d6009c12181a91a42489638084f90b36038408185be9a431d744348751012a4e8469641a9812a0194067875f10d61ca43ae88690ea2348401f8daf1b86348c21481a89b5f01949124d218ebe21ac394875d10d21d4404a80651b5e3484214803b035306a405353c9865602540fa8065019e1d8442c87f71bb236dc9e18dd7247a13e49de8d54a78717cc9c88dda9b6b15d497a8e311b6a137c71c4db59bc6027c19a8dcd07c24c740fa809500ca033c3ae876110d221643a287f71b6a389c91e84f91ad64ef62cf8111076614c43934db5885236d4910c49f1c7d36d604f806508ea01fc298803b007e167c6998db501be4882979c76110b21e843ae88690e8a378c04f83351b9a0f8498e806525e60cb412292f905d20a7c0ba802700620ec41d9816b1ad54bd627e92f525860cf434486031bc14bd627e81f5277a4efc97a93c3247a0d5c6db8ddd1aaa4f1e0c093c58766469a9e1d3c11c3a137c70f53c189ce138471453bf863a0c9c6dc52f5a77a13f40fa809500ca033c3b088590fee1e849df93c11bae486419c92f4a78313f42cf853103ea025491e83571b6e4eec6aa43578e021c0c19c8356a43301946e08dd7013e0ce490c53bf89fa167c298806526f610a423d84750bda127c34483391bb94ef627e859f0a62166c0fa80950d761acc38083330d0a1a2434b861500e648f42df810301c2027c6ec8db71bb6355419384df277704449dcc3b30e4d15d62ba8e00a76b092c912c5f323312446912809503ea2442912c0f11c6924467218325276a445c71184ef122237c49128e3512db1c04381868d0d4225b2488d117276a390c71184ef064a0194067875d10d21d143b088590fee1e8448882c11c81244672183251c4613bc03286bb0d66372430b824b0be60a9c488847708f20ec41d980090a62359c03e93b782ea05c29dad1171c46127471a53b39b92390c35d86b31c464ec630b93af8be63102968c32d25a14eb61708015035506a60d4801aa75712749d3865d0a154e9e24e8065274d4ea61608610a74f11e42c285089b3746e46cd53a587620fea9d1c42d2707) (ReplayFast.packedGroup 6 0x21ac4018095098a38c29bdc42926d9132e03284e1093a11946df876110b21fdc986875f10d6200c3c0875d10d220243a281f50d661aec30b93d90996028426684210a1619949c944cb8e0216f424e84e108ca009c04a937b2726338c2f984cb1b92363432e92dea7b31c042de80271c864f466d085ad18454dee013809500ca002400b842908e201f40d68d99041e3302986c46508ea11e42108429278a338c71847fd893a13842328027012a019435d86b30ffa38446de81f7261a381498e86170be6033c666875d0ec2197c434885910121fdc287858b08f14c3606f84e1004e025427b8e0b085236bc9c885ed0d02371e34b8e129b5f1fd46cdc86b100613123fec49d09c2025403281f50ffa4c74067875f10d61e046e385311b3636ba953c5a10a11366e06e80270d7e1acc6cd4daf812a07d403280cf0ebe21ac3c080df01b2009c0d3928f26ee36cc1748539048636bc6a94dc78ec221643fb875f10d61e040fa849d09c2009c04a8065035306a423a47fd83ea138404a80650ffa4a9c06783271b9214cc6e352a781be12742708465004e01d43af876110d621643c087f70aea4e4c2f686810d2e12ec6044d238d7e1acc1e481708ffb13dc0fa80df01b21274270809500ca4c040678323064e4dec6db842925a20b9423a8d2305d61ff495393a0a60301943af876110d621643c087f70aea11d2944d2d109ad366e6cd90e9879205ca6b4ce410a7235a26cdc1f5012a041c0d8457583ea009c04a81a9802e06c2013c1a9004e03b407780f11c1a366c6f640278aea009c874928927ca0cec00693d10d114a269808575004e166c0d493d8a1d34f9c874930d21d215d401393e8a1d34f9c32d90e9035238249f5911725114f9e98090e90aea009c2cd81a91c0a4f649f28dc51bda0c6c98753e583524c0470653d98e024f642df5301a1d2009c0d4930127da381427293e7001a379c18f93e4a7cf009c2ba859b26021c0419793e7004e43a498093ed1c0a139470a93e4a7db4a7c6fc53018aea009c9808e0509ca4fac9f485eea7d74c749f253e98b361c049f3d1b90b7d4f968748575004e167c29881a9012a0194707ce09247a356c707811103e6060498fc0cf23f60572980d0e9004e15d4380870327c64c0418b86850d121a94300931f06363702980c5750352009c9f190e9261e3824980911709be382a987c0650e021c0c19f83f707f61a1434483fd07621a2c35285ed0c024c7c9878dc0a60343a42ba81a9012a0194704923d1ab6383c0f98181094e4c029f1c7031b7e0ccc0399117278748948e7c09b09ad43a601381a921d2473c9e19231001a3832918c7010e0648c29e1d1cf21d206a49e185ef1c194f0e8e78465004e06a48f6833f1c19473e8748575004e166c2d0859f0a6206a403284e1093a473c9ab8e05001a379c346850f101a21643fb896d08f14d5e19e93c2a39f12748748575004e166c2d0859f0a6206a403293e11c0a1acc23286bb0c2e473c9ab53e1893a138403293c3062e0cfc19c8dd31b7a092c9ef8475084210a49e28e0aa7bf1fcc3fd8869104e20243d2850f05421a2c2f6867ea1d34d2c87453dd834e07ac92a8d9527b70f041fd53c389c21a14344868b21cb17b487250e988ca009c0d48575012a01946df8e0509de43a49e192c70fee21643b080cf03d64f646cd8d94a7b346e470652c789de11942cf853100ca4b1c2108429278a338c92e8478a78b028426653c386523712963c4ef0b3e14c4032847508f6127c2f98dc6a1d306a423280271b7e381427785750b36168404a8065093a43a496393c50be64f0c6de83252372033c0f58d8ca78b019401385750b3e14c42cd85a108ca36fc702849d0d661aec30b9356a787119467185f3014213346db803525614d5e277923321cb11e4872850ea58f13bc96350e9893a11940138dbf1c0a13bc2ba859b0b42167c2988065085243a2924c8090a11009e2ba84f91bf237f40d4857509fa13d40139249001a15dc70553219886199462352e98ec221643fb875d10d2202424e806508524e4423a85f30a6236e42cc868d2641009e2ba84f51bf649242ba84fd1c0a009c27c87010e0619049748c410cca4d5c62352e9893a304435d86b30c561842924c575004e13d46fd857509fa1acc27c86bb0c2e381432092491881009e2ba84fd0352009c97492c3001a374a974c57509fa1c0438180270d42381427c86bb0d66185c62191cf8be625b46dc4c43a466310a68fc31f065236e2013d367035215d427e8e0509ea13e426e80df01b2025403286bb0d66185c8e792e9004e4b446e98db723720ca49e191e52455009e0d48d2b004e46e40f58d1ea5d31c0c05184d6a39f37646718e0b05ca48cc1fb836f1885009e2ba84fd1c0a13d426e8d251a460ca40134d31807610a405487550ea6216443587f710160cd20d4c5750352038c07780e501e237b49d88d3101364ba49dd93c1239e4f129ebc3b30c822e829e2d3bb07c2160c35f86b31c3e38a492593cd1b8a01cc1e883b31b6a2e843208e38a77713e470f52e9835203940788d31013603bc6f693b101c601d435d86b308ca4ba49e08dbf277638e430b8dc5099e17cc70c84b7181d4f06038832f01c14ba62ba84f525d14eee2328dbf122f38a471c8641122d4ec669892d11bb536fe35d86b31b7d4ba60d480f10aee)))) (q (q (ReplayFast.packedGroup 6 0x16b42de8c229b5b127427b84fd066a0cbc3ae84c910d217b440486810d16143c700849d1bee162c9804d8d9b2a0c8c6c74575a652359a264c76110b21fdc3af886b0f024e449c985751c150cd635f86b3066a0cc41fd83cd099213746c68dad1b7e48f46e34dad9c0a461c277924a9b1b137427093e921d113266fe84c9066a0cc41fb91b9004e1c049f485bd1b5a36346e485ad198625449c58685265633126d6d1b91b5a0cc41fb8e2b1c0a0dd434244c99bfa036419a8331230646e470784c903d636b49128d968993383c19a84c91c0a03646dd8331230638ac9128df89c5747cc19883fb076246e438085bd1c5638028f9d1b91b2538ae04a80650652009c2d68cc30cda36ba707c3352372383c0f58d929c1f13247028dbb066a0cc41fd83b1012a019419485f31b5d13262648dfc9b5f47cc06744c9866a46e427e8dad09f613246fc4dad83ee07ac6ce44c99b7613f42648e0096570c848ca44c9866a13dc06c833107ee025426483211b5a37ec2148b2b272136b62f686810d2e0dbc1728de09657009c04a8dae8993127419883fb07620194067875d0ec221a442c88090fee1e84264939300320a9a264c65b23720cc42f686811b3e1a2c96f4335866a383419a80270d7e1acc6d684dd1c1e13247158e1f222e48f41e8935b1c722cac1d9867317ad38ae2778e389c1f371c8c38e4309de13ac998928e9b8f13746df91171c6a13a47144dad83ea0cd4013809500ca371c70784c9263a033c3b088590fee1dcc71592c71b5a371c19a8e0f03ea0254032802709924c74067876110b21fdc3b98e2b258e167c2988583273a4f32715c59f0a6201949e792212619383e01386bb0d6613e427e8d212776371430b8e2a9b8f07d419a80951b8e383c9f581f5012a0cd46e38e0f263a4a24232936f03ea025403280cf0ebe21ac40187ab0f02009c9798dd523094a2619a80270d761acc30b928f1c7238ae2f98c269c1f36fc199868500e60dc46e28ddb064e092c9bf4dc7866a371c9b84dd5a66a13126e3c0df03ea0cd404a806509ee13ec7148dc51c3e10a419380cf0ec221643fb84cb1baa11da265c5ed0d021a5c71b433589960cd426e84e109ca137c9f19184866b0cd46de84cb004e02540328dc70b3e166c9f185310b424c747028e0f0d761acc232849d0ffa17cc30b87f3199a21a432f88090a1d371e013809509f213f427a8e091c0a382c2f984291b5e4e42696c86b10050cd62658027066a137427084e509be13248c2433583ea132c013809500ca1c0419a859f0b3614c4264931d019e1d7c3b0886b10b21e043d588030fee1dcc3fe8d2d279e36b40399117247a4e749b485bf2792040c6d9c09f065a0382696c59f0a62009c264809503ea0194067876110b21fdc3fe875d10d220242cd85a11c551ff6032849d261913266df833300e62414912433583ea132c04a806509f213f427a931d019e1d743b0886910b220243fb84c91b82370c2148334899302540fa8065019e1d7c43588030eba21a43a884f509f2037c06c80270ffa127497d8e1d0992131432080091a591ff604a81f500ca033c3af886b10061d7443487450d6613f435d84f90c2e13d406e80270ffa38749db84c48ffb02540fa8065019e1d8442c87f70ebe21ac3c0875d10d21d1401381b1184e041c00b8005022217cc23a807d270e35aa265c027012a019426587fd21d236cc7088dbd1c1207dc03991171c16371c98e80cf0eba1d7c434886b0e8a200c262842100324edc24993649b8f0ccc6e38684a1d3138c26f92149b671ff42658db3263a4a3c9f59117012a07d403280cf0ebe21ac40180272616129c9bd90e9251238fa874c75f10d6200c013809521d14dee2498073012a07d4032842100324d969be848aa617445c3af886b1006009c04a937b26164a24702530ba22e1d7c435880303ea009c04a92f326ca0cb4262930a9b6736fc19986850d12445c34b85ed1b66372c0fa8027012a019419380cf0ebe21ac40184c51c5d4dae03280cf0eba21a43a2807f000e46626d9cdb31b950dc604f82e506e203829b0c103047536ce00c81f5012a019419391988ffb132c013809500ca036406f84dd1b66384470481f7222e13ec705931d1c0a033c3ae875f10d221ac3a88803098a00243fe93611ba51ff696882e50ffa34aa944d34326d543a638184c5251249b26d9c4cb00ca009c87484dd012a07d498e80cf27ca4a3c6d984a70e1e38ea9f2c75f10d61eac3c081f5012a4614979933527c94fae6e493e78e1e37326d9d1170ebe21ac401937b27ca1c3c0fa84dd01be036401380951b654f963af886b100613740138095098a46126d9cdb31c5a4d0c6ef537b8eba21a43a293b6a51f388c3878e26a1d307d426e80df01b2025427b84fb1c3a370419380cf0eba1d7c434886b0ea21e043d58803098a002499a8d2d9bae4b441728d2d0ffb0bac05544cb804e025403286bb0d661194270849d0ffa36fc98e8617099638446de8e0503ee17cc0678ccd0eba1d8432f886910b220243fb850f0b164c32265c4650ffa36fc98e849d09c2009c04a81a700ca1afc35981f5019e1d7c3b0886b10b21e043fb930d0a62132c081937b01421334014803301c20cb4874928ea6f71d8442c87f70ebe21ac401846509c2009c04a937b27264f942628ce2a7cb1384013937b0ebe) (q (ReplayFast.packedGroup 6 0x6a401380650d661af43ce83fb07620f042ad8d1f1b460c646c88c169b47127404a8065019e1d8442c87f70ee647fc7008da3268d36466f885391aad347e2328ddf1bb2355421491db0a721de496984748f3b13dc06f849d035202540328ddd09ee0d6c96181a9004e02540328dd31b9e376418e84290ae90d6e24e84650352009c35d86b30e021c0c1ad86a10c2e1e7468f81f51c0a333c3468d911bcd333e669866d199d36460328db91b2217cc8fa4d1f83520d6c2f781a906b61e7404a8065019e119435986bb0c2e1c0438186a1093a36b468f8dc91b9a13d49748ce3188536b60d4879d1a3e4f9c6de4d1f812a4dac2f98e048f3b347c702435b81be12740d4806509fa0d6c06481f71c5637246f883f707f60ff41d88da70f3a377a6d3c0df01b20ba4172824305d6471a1adc4fd01be06a404a80651b5a0fec1d8835b1b9237c418d80cf24d638521adc1a906b60b5c6d387c11bdf0c846dc4da786b6037c6d683fb076213dc04a8065019e1d8442c87a11b464e7c6e14da3812a0194067876110b21fdc3ae8869101212740138429272211d42f685310d021a2c979850e86b7037c6d683f707fa13dc06c849d035202540328e0f05d20b9412882eb1c2a369c18d8dc31b4600fc03f87450e9221a442c87f30f7e4e441ad85ed2521369e06f81a900ca37ac6d38429007e01fc3a288690fe637bc23a4e1581be036424e83f707fa383c17282eb00ca033c3b088590f4246446c8c0df07f60ec406c8d911b71383e0328dcf1b6e0c6c067936b270a1d726d6c4fd01be127401380951b5a3724708832726d617b43408e411c0f18ec6044dad89ee037c06c849d035202540328e071b5a0ba412884c91b7a379c6d5831b26a5132624e81a9012a01949df80cf0eba132498088690bda2024340868b0b16143a703c4f701be12740d4809500ca377697680cf0eba132443485ed10121a04345850a9b5b06a404a80651b9e374c18e80cf26020cd62998ddc83530cd419781a909ba366c70393791c0a13ac6d64e079b3613742738dad9c3638a26cdc4dd09c2139426f9185253e386c70e4d97a776365c6cd8e0d0e1e371a6cdce391b2f13ec70f41a9835237f2488c4fd1c6915d60678d9b0ebd06a619a832f00e2009c6d681a903ea383c9ee41a99b5a0cd419792c30e0206a48dc83fb07620f044888d9727da38142ba85bf0b3515d604a80651bbe15d419292029b2f24440d48335065e0fec1e083b107ee46e46d692c3004e1c042c191f30b7a381494f86851b2e4e2c2d68950922306a419a832f07f60f046d686b30d7a11944888e011b1b155c2cf49118352119419a832f07f60f048dc80270d661c0435e85830b7a156c98641a99b5a0cd4197809500ca06a470a80cf0ec221643b989111b1a0cbc9618071004e371c2cf93cf1c36381c61489050c82489470e4e078a6201946eb854d1aaa3774088818102b9371e7118ddf1c86445c98c8e2c9b1b4a7c9e98e22922302540328dad066a0cbc0d48e15019e1d7c43588032586009c4888dc7261524466d68e25066906a66d683352586009c04a8065093a36347039341019e1d7c43588030352374c702928f1c36382a0d4c76110b21fdc3af886b10061e0419a92c3004e025403289110b3e14c40d44911804e02547218ddf12224a3c7164e07893a119419a832f25861a1434b92f11c0e3842978c49d00ca167c2cd85310b424d5a703c02700ea377c9ca92f11c5936366d683352586009c04a80651b1a4d04067875f10d6200c6e38dd31c0a4a3c70580a11c0d371e6d68335065e01c40138e0f0b061c3c9ec4d8d9b5a0cd41978071004e1c0c6c68dc71b2a040c07093298136028426b4dc78b06371a6c6c335065e36b434485ed0d0a1a5c34592c300e2009c6c68e0f820624140704d8d8b0612742328027012a019403a87010b7a383c6c680cf09924bc64828c09099a111c25c4e0f8b5a4b7c4a8933c9b5b0cd419792c31b5a0f848dc83fb27ba0ec41e08e0f1bf247cc702457580ca15d46ce51f3812a01946e88325019e1d8442c87731ab24bc495c4df989f637e2707cdad066a0cbc1fd83c107620fdc1fe83e123724f749618027012a019424e93291c0a47cc70084f51c1e0c94067875d0ebe1d84434886b10b21e3440187f70ee647fc29885990b424a3c6cc8d6102fa0882947c429268547fe23a80170852058c6b051f3893a1194013809500ca1acc35e8583251e156c19280cf0ec221643fb91ff23e54ca627e8e010d7a36b419a832f07f60f04359846509fa156c8dc87010b7a009c986cc2325e7162c60b528f8d7a1acc232855b0e0216f46c78d550b5a14e46524dada51e36b40fa8e2b09f238226d6d28f066a4b0c6d69341004e025403280cf0ebe21ac40192f32617374c70493631c094bce19a92c31b5a4d0404a8065019e4a3c01387010e064f9438792f31852190432f866d1856309c34d86071c4613d470e52f39bbe13e46eb528fa51e07d46fb52c788521312947c335258636b4944d3412497025403280cf0ebe21ac3c0875d10d21d1424e9221804e06c4002807ea3e732ac33684789b5b0cd49618027012a019427e84f709f638ac6d68e091bae38741919183819e1d7c43587810f56200c6ea4e2b83ea07dc7084dad812a01946d680cf1c1e0c8c6fb4e0fa6ce0cd26e3c70103fe) (ReplayFast.packedGroup 6 0x1d743b0886910b21d143b98e0f1bd2360448891930372358c08381191c2b14e49a78d469c1f009c0328d7d232606e46af81191a86381e01e8df982f201ea6f4c02700ca33346bf8e2d232606e46b08107023214e49a78d449b57464c0dc8d61020e366e1d9932c89970ccc01387051b56132c9618ddb1ae6366c04e91af037204646f493c11bdf03f408181e89bd3009c6b991931aaa02740dc81191a7605e401e835300ca13dc27e84fb1aba377c6d38ddd898636c624e853900fa36b623a8da3a37e1d1268fc0271af2374c04e8d1e89970ccc2658dbf0d121a14039860106e23782265cdab0666009c06c84f709fa13ec6d18da71aba333c19384ca9b57039407893b08997026426e8333004e0194067876110b21fdc6668d811222132c8c991011ac5369e0138d7d1a3e375a6d1c0271ae2347c6db4d5d804e35fc6ec8d1f9b6206e2667c1f903fa359c8c98d84999b026424e80651652033c2f6875d0d0221a434593389653019404c922b2721215e6de8e050d761acc30b8e090be63332013c0270ffb03c46fe47c180ca4e5a3cec1bb04711cbe38287010e5e105c321472f8d7e1acc1e44027804e37f2321d30717f1188e88b8616899301946d341a99aba3732089c2eb06a1033617382eb231d020603280cf0ec221643d0875d10d21eec8ca93cb07ce4a4a013c1a9004e1afc35987010e06020426e80cd09c2139426f90e9230a4e0c98781130d4a132408984e109be13740138e1d014213342168e170946381a089c4e109be43a401386bf0d66044c264d117247a382c6e183d11ac204561d98b988227137c27084e5230a137433f80270d761acc30a8c2b0a0218ac60440818352044c2f781a90e021c0c08986a1004e13243e08113022a4b0c9a0809500ca009c04081a90e021c0c35084c90ffa07d4067875f10d6200c3d587810c85045639784c903521c0438181130d42020401386230f3a07d40f981151c551e7608984c903521c0438186a1004e1f04089931d012a0194067875d10d21d1404091850f3a01fc2538e3e8f3b025403280cf0ebe21ac401802700121312397c4c903521c0438181130d420204013879d25864d043fe81f50e5d1ff67028e091ba61a3488b8dac8e5f025403280cf0ebe21ac40187ab0f024b0c0d487010e06044c3508081004e1ff427c872e8ffb389c3e0c68d18551e7626481a90e021c0c08986a10102009c31184f91c56009c040811303521c0438186a10992188c88b931d01be036404a80650f3a3814705868d19a6463c32082eb05ca374a3cec0270102044c0d487010e061a8431184f901be03643ce82e905ca090c17593eb012a0194067876110b21e840139191053e0ec4983479d812a0194067875f10d6200c3d5878102260204013872f9b8e1c3c321d1851baa378a311c6bb0d66389c30b879c899306a4380870302261a840138d1e822702040d48113099237e491844c983520d6c264930f0f820c6c1ab8dc089930cfc1fd83b1012a019427e84fb1b82388c18d81f723a2033c9358dd686b737a427d8357253e4c3c6f78dce822702040d48027012a01941ad8113258648c499284fd09ee13ec7158e1d1c12460c6eb411381020d6c264811303ea07cc7158e09022b2ca46ad411381020d6c26481a9004e025403281131c1236f41ab831b1ba6033c125875f279621ac344867f0f02035c069868b231e0bac17782ed1a5636ac02c80bd037606ba089c08106b6196c0d48027012a01943808703063a033c3af886b0f02188c3528c290362005408a81130c86309c2e386d30bea4c2441a46438c024f2c6e04623812a0194040835b063a033c3af886b10061e0426480270cfe06c400b80152796131439744c9804e025403280d901be13f427d8e2b1b82382419380cf0eba1d8443488590f761e8426485ed0d021a2c8c7835905d64c1c17283b1232a375a264cdc100ca484c90c435b8cb606a4013809500ca379c6f481f5222e13ec1ab8deb253e373c6dc93bf049630a49e580cf0c86309c3af86d310d617d43c08835036221b408a811310ad02060d480270d761acc380870308ca13243508081001a381430b879d199e36e42f9865f199902060d487010e061324350835b093a009c0328d1f010238ac702859f0b361a343ce85310b424392040c4c901024b0c944408183521c0438184c90d420d6c2328027012a019435d86b3263a185c04080cf03ea38143ce8de68103119435986bb0c2e4c7438087030d4212743ae876110d221643a287f70f421ff4298859f0c461e749bb806f01011e763468cce810314c40328dcd26ee01fc040800702ea0a7c1d881708c47379c310cdf50e1e37c2264c35b093a06a401387010e06196c26483e1067e1a1434486a50c4618848668c92899306a41ad9231099207d4715859f0b3614c42d093e0899312740d4809500ca1324976879c899306a4264924b277e0c6c6de479d819e1d7c43587810eba21a43a29220899306a46f38dcf27020ce497a84c91be10d6e0d480270e021c0c1ad92c30f3a00343508d1f1b4607d47158e051ba613d43468dad9c1619046694da3804e06a41ad92c30f3a003438087030d42347c9a0849d012a0194067875d10d220249de8e049a3f37d4614865f18551e761ad80df09fa1e7471593db23ed1e7627b84fd06b64b0c06f849d08ca))) (q (ReplayFast.packedGroup 6 0x13d43fe8e0d1c2212740fd918c899711ec68f832d1ba511ee1b88703099611ec961832f1a42347405084cd27464f0223dc4cb004e11ec6b780a1222e13346be8033037135be23d8371263a132c013835300ca35bc04e9193235e06e469081bb020e04641968e2f0b3e14c487290e90c82370c6b08d45076600f40bc815f0ee221a43b48136a1d3464c6ec8d5503f2369a872c0651ad6378c6e681f90766467c71f4e2f865a009c6678d9f1b4e378638792149b4f02740dc8119020e464c013835300ca026427586411b6e34ec6aa81790766056c3ba88470ec6033c07680e51b1e47246924d9f804e333c04e81b90232041c8c980651bc6390c71f8097230e1dd442387631b4e033a6b7c0271afa3474039809f065a0b941b580e088f70dc498e84cb004e01946cf859f0a6235bc25f80a1099a00d4019842122f236246b885f109de11ec3fd88270f4a4ac40138065242635ca6b7c4cb1b3e167c298846506e24c7435986bd1ade464c2ab4d6f88ca48b401380651b1235c46bf8d1d0be610a417d847b1ade1fec12288270f4a0a826cfc3710996009c6f080a1099a00cc8bc8d9e9bc30dc4232931d0996009c1a9922d1b5634841969373012e4b9c6dac09d0372041c8c98027199e35ac9bb8dcd07661c9c6d3c0ed01ca387a690c7051b693476013934489ff35549568d8e8997132c27f860781be036401383531a4213d46c08e290372190401882e91bb513fe1b893710997037c06e80d906e2009c35d86b30996369c66790e525864b8c68e9193037200c46ee84ff222e4ea227fd2c3004e0d4c27f86071bc239143208e2ea1cb009c2658da7199e0dc498e90e49b4f037c06e80d9004e0d4c97d922509ea369c3208e1ca1cb03c426e80df01b2019468e9193037200c4083811905d2390425f911724da37046af8d43012e0ecc0bc91e69c831374013835300ca389c04b80cf0ec221643b98e3f0c82370c6b08e1b1a8938fe0328d6b1a96386c6e64e2789ba037c06c806500ea35746db8d5501320ecc06791fb24cd347607884dd01be0364013835300ca35f46c49117242235fc17d92d105ca02646b78d1d05d6033c01f9239015536c624e80f109ba037c06c8065165235746b08d45012e00f40bc918c89971acc1b88db1232606a406e80d9037200c435d846501be4ea46ee41a981be03640dc803105d204640839193004e0d4c26584f5035238960fc8d6b1ac219de3208d5483534b8c07884dd004e0d4c03286771bde025c067876110b21dcc0d480650be635ac6a58e1b8766499233bc0f109ba037c06c8065165238c46e18d5d1ac219dc6a244cba3261acc23280df01b206e401882e925c60464083849d01e2137401380650d7a333c2ad8e1b09964dd404b80cf0eba21a440492f30a11387e6d091c91a65386e0138ccf25c601947218ddf1b92359c6a48677812e092c1d981790ced132e971849d01e2009c1a98065099637bc04b80cf0eba1d84434885910121fdc28493ab0b0a35ac9dc8dcc9bdf378c2f98db689974b8c07880652626025c2654db1804e0d4c6c48db1258637ba6d8c0271b120cac24e80f109ba0d4c6b885f31b6237be90884f51ad136c6013806525a248bc68e4dab804e367e6c48d698e1e3612265c0cf0eba1d84434885910121fdc9d34371804e1c1419987fd06e235e4706809d235e06e401281191b3e009c90b8d79013a06e408c8d4102f249fc03284dd09ee13f427d8e0b1c2238242148db086e30ccc01387051ad237bc6b483331c1e386c2658dbf06e201cc91290e889970ccc6d5868486e30ccc6b486850d1217b426587fd004e019435f86b31b7e01cc912837106ce333c32183d1232635c419393229c370ccc34284651b5636fa707c703265136ae1bb93c09ad3132c01386b30d7a13f427d8e0f1ad2360448891931b56358a707c02709fa333c27d84dd01b21ff419980651b4e025c19180cf0eba21a43a28e0e9ad3009c27e84fb09ee132c35986bd1ad235fc71691931ac236ae2ad8539182d35a66b492c3004e13f466784dd01ba03643fe833300ca36ac8c981b90062041c08c8ddd0bda4e4459487f90646211c6ef8d551a761dd470bc539269d377635f86b307960ada6d5cd692586009c27e8ccf09ba1ff41998d73064633326b4c02709fa333c27b84dd01b21ff41998d691b8635746bf8e2d064e025c6d54d69804e13f466784dd01b20ccc6ee9193037200c41748d69064637a61938db69ad310a404c849d0ffa0ccc0328b29019e17b43b0868110b21a5c3fb8d6908e9377601384fd199e13743fe83331ae20c9c59485ed26221a02265c7fd0666009c38284cb1af2383404e91af0372009408c8d9f004e485c6bc809d037204646a0817924fe0d4c03284dd09ee13f427d8e0b1c22377470444cb8ffa0ccc01387051bd2132c6f7cd811b6b02748d781b9004a04646cfcdef01c1132e3fe8de9004e1c1470b84cb253e35f404e91af03724f0408c8dee89971ff46f487031b7e445c8e787fd1bd236fc88b80731c2e0ccc342869709960c8c04b802700ca36d40708ccf21d2040c067875d10d2202471786970d161ff432d90ef1c8216b46cf4e1786661ff46f486850d16132c1918097004e019423284e1093a36fc9788ccf019e4cec3ae4de9804e13f466784fb09ee137406c84cb0646025c1998065019e) (q (ReplayFast.packedGroup 6 0x4efc06684bf004e01946c48d751ae217c427780ef01ba4f142168d7b09324dac8fa80110541037627a8daa819b445c013806509ee4e049e28033085a45e46bd8d751afa47bc020849901de01fc3a288690eba033c2708d808103009c1a98081019a4b0c68e91931c4a020406692c31a3a02740dc811906e233348c9802706a64b8c06e806506ae46146b08d451bb200f40bc8097235a19cc0674357810203349618d1d013a06e408c8371199a464c971806501320d5c30380ce86af009c1a992c30c0601943ae88690e8a0d5c3208e071a750d5e3ae88690e8a01947038d4a819b037404083710e064c74066919306ae07e40f78d4f2392135a1abc3710102037498e80cd013a06e408c8ccd23263774040931d06e20374066835708f6181e2758e0488f74a1404c809d037204640838ccd23260194067875d0ec221a442c87450ee638fc23d860725ca354c6fc8d388c0f026403280cf0ec221643d0875d10d21eec3a882eb004e0d4c1aa865d23320a940038245076602ac6a882ff1a3511ee0328d571a7a386c6dc4357813a06e408c81072326369c87240cd804e362468e8d751afe35f46b8809909d603340fc8ccf247a3532066c0ef013e009c1a98065019e1d8442c87a106ae35341d98daf053e197412180cc86af009c91e8d6881bb02041b8802706a603749618d1d232633341ab8e251a3a02740dc811923264b8c232922d00ca11ec3038dd91ac2351404b803d02f2033c3ae88690e8a497403e4607a326119435986bd1b1a4b8c0328099019e1d74434878d0e8a009c1a991930c0602740dc8119235e06ec3038dc51a62190468c8e1f0cef0ffc10c447b9a3a02740dc8119020e464c232922d004e0d4c032847b0132033c3b088590ee6180c33b864126ee4d3c6a5467780ca34ec70b8dde8c0719dc6b5447b80ca37646b08d451c5a025c0bc8539263d0d5e6f58dcf0c8237d206ec4650102009c061919301ba333c69481a90c0d03761b88081263a030c04e81b90232041c01886b32326333423286bd01ba3634040931d06e2030c04e9193199a06e4018810702320374232922d00ca2534067876110b21dcc39a808106e24c740619193129a02740dc8107199a1194916835708f64a141758602929b1af435984650ab61aec30b80991c6235847168ce30a722532301c4650d661aec30b80651b6a463c2f9923288f737ac96e8d571b2202643934357818602748c98ccd037200c4083811901ba119491680650c064dcc6cf8097246d037606f82e91c81030e0138d7681030dc406e923108f603741b88081013a464c8d781b9199a06ec08c8d4306720d5c06181f903fa07bc6ab8d351aaa353c01e91c91aca346c9e692b305de129c95e435786e2037423d8081013a464c66681b90232350c19c8107277e01946a4859f0a620d5c6db8d531a72370c04b817902ba1dc43ba8869108e1d143b18d6f019d0d5e06e837108f6020404e9193199a06e4012811900664efc380870306ae19fc265848b0e9b18ec352435781ba35242cf853106e211ec040809d232633340dc81191a860ce408393bf00ca17b41ab9213012e092c3d293cb104e1d343bb8d6f1ac20ecc0b14d6f89be35ba6a4c37101ba11ec040809d232633340dc81191a860ce49df80651a9236dc9728d531a72372404b817924f6477a6a4c37101ba11ec040809d232633340dc80250232350c19c8033277e0d5c2658d831a9236c26c1c6b30d7a4c5a6a4c24b012e01942f693cb242613a43d28d671a92209c1d981792419350e9df87010e061a2434286a50c02370469484cb9abe361c6a143579a76361c6aa4081a77e009c6ba8d7f1afa35c407780810b3e15346a68d8303f24f1a040c0271afa0d5c6b9824b013235d40778ccf1b0a483c040447b81ba0dc491880dd08ca132c8c98d2906e2333404e81b902324efc23d83390c0637766e18db19ac235146c3c3b302f2469a694c0270d661af46c68cce999b03b40778d29271d180e21484e701324efc04e81b90232041c8c98065019e1d743af876110d221ac42c87450e521dcc3d08603199a1cd66a98d390e6a4d3a666c09d03720464083919300ca092c00d803d1a6a0ecc8ca4603813a06e408c91931a7635546668db6899703740138d7f09960cf434486031b0d132e21484e706e2009c6ba831d01de35c423d83391ae6092c2658d830b3616842cf8531004e019424f847527be3602265c0271ae211ec19c8d730496139c04c831d01de019466780cf23321d742f688690cfe20243458d81093a142a23dc46523d903761b8802700ca036406f84dd09fa13ec3fe8ccf08f6464c0dc803102320ba471380dd1c3a357c6a18099007a05e48ef40dd86e2037c06c847b037200c41748e270232464c01384fd199e03742658ddd0bda180c6d84e27a5da4c946e74db19b6238da6e2c7fd00ca34ec6aa8ddb007a4d42265c0df01b20dc423d81b900620ba408c81072326009c27e8ccf0ffa137403293bf1c4e025c067875d10d21d146b784cb1b8635846668d449adf1ff46e28d631a8e33360bc9160899713741b893bf004e13f466787fd01be333223dc02709fa333c3fe84fb09ba037c6ba8d7f1b0235f418e8ccc86e3009c1a9806506e211ec6bc92171c0a02740dc927f006604646a081790996025c19286411c16445c2668e0909ba) (ReplayFast.packedGroup 6 0x9c0dc8cf91b0235b408080f501020cd670780e083730ccc6e880c123de06e46df8689247a17b419a8dc91c5a367471a80690496137c07a9198866b1c0491e85bd066601bc013833521be15e40808e291b324e3407043358e0248f42de833300de009c4828c2301c2040468885a91a1d06e606084fd09f6020416c81b91b3a03d448842d99c5203d46cc41b98e0216f435986bd0af2154498641b58a0e11d2063c8030f561e042bc8dd48187009c67d80f51a1d03060608323064236f2060cde91ba5020627d921d09fa13748f780cf010203040618d7709fa009c06380dd9a0e03361658e12818f0ec49cc86428187137427d921d019e1d8442c87a101b20ccc061872b1ae1030e26e84fb243a033c3b088590f4213f435f86b3079246546de8dc31b9215e432140c18e021c1420c40818ec6211c41284dd1bb235cc6eb8ddb1bbe363c2bc85ad066a164a013c0810186009c19d83f707f60ff41d883c10182031c8dc9255019a13d469040c78182009c0da808081830204013833b07ee4b0c3828701018e037420f91c923860304013808101ba0034063809d067601c48d783f70e021c141fd841f0456038427e83c10186355c0fd8df081bb031c040802706760fec1e083b107ee0ff496191b91a420d5c06684fd1c09031e040802706760fec1e092c3018649548fc8d1d237211ea013c081018e02840139193037200cc26680df1089009e06380a101ba030c05f80c90102009c6b88d7505b235cc19b83f707f60ba41fe83b1006a132426642d981ba009c6ba8d71018e02042f780c3017e0324040833f09ee0fdc1fd868507fa0ec434587c0818f031c06e808105b217ba1adc8470edd0d5e061802706a64794320927485b302048c9833f1089033604e81b9020e46bc0dd91930186033495681fb1b3903366a781f11acd031e06e80c3017e0324040802700ca35c46ba80c7013e465c19b82e905d60fdc1fd824323a5031e0138d7f018602fc06480811a3a35cc19f83f707f60ff41d887c1018e1a2c3d286850d02209c27d85ed0ff636049c88d7c818b13f46df40c38102031406680c3036b0d5c00640c3810203143fe80cd06760fec1e083b107ee0ff496180a12372030c8d781b9099634840dd810709ee13fc1928e04819b031405080cd037200cc26680df06e1033606280dd0102009c6b88d75063603342f740c58ffa03120d4c6411c09031604081a906760fec1e083f725861c1438085f10c0e46bc93b81bb036a003420f91c92386188406280c1a2de0302062c0c50102009c1a98d3d1b9e349c1ad8ded007a05e416c849d257918866ab83191aa906d6303809d0372041c8d781bb010249dc1fd83b107ee0ff4013835300ea1c148dc81b5255e13fc0f482d901762632303c08107ee009c1a98d1d1ae60c6416c8d752372181c342938b06de22fa303cd811ada353435987010d7a13f427d8d850ab616f49758d7c8be302040d4833b07ee01c403287050e02030c04e91af037249dc08384cb083e08ac07084dd0be2033c04b80991ab917c6040833b07f60ec4032876110b21dcc2f88d3f02b517c601391d4899702740dc8107235e06ec040927706760fec1e083b107ee0ff4961807100ca46e469081b509fe035426e8097236a033c69b803d235906a604086bf0d6606a42659193199a0f3496d44cb81de03b40408027254235b20d4c0810d7e1acc0d4831707f6030c8c983cc835302040d4924f06e3464c4228080835303740138d751afe35c40d484df1b0106a60138d7f0132020403280cf23a21d8468e8d7310b20cfc3d0869d07f5037604080270d7e1acc19883fb221a0f32040c02700ca0dc40408d791bce485c04e9193037233340188033020e046406e8e0b222e133470480df09ba13dc27a8d1f05d24d047028e11012e07ec30380ce81bb009c04092171af202740dc81191a8205e41b88ccd24fe0d4c04c80dd1b7a4b0c6e98e270c8238140d492ef03f6384423dc4fd246106a626e84e7253e382206ec099004e020490b8d79013a06e408c8d4102f246bc0dd8371199a49fc8b0874710d61d4c06e81ed1b2a47240548d2a81bb0dc40408de7004e485c6bc809d037204646a08179199a45843a288690ee21d7418d8099020e0194067815d09ba13a4298859f1c2102061b8802700ca020488b81a900e24b0c713835701ba02fc0658ccf09ea167c9e28d290a62108421691931aea35f46c48e1908ea36043f990e30be1037688b80a1097e009c06e91851afa06e401984cd09ea378206ec0a100ca11ec06e81b9199a00cc0838119099a137427a86210996181c0678097012635546ef8d2523922522303c0650eba1d84434885910121dcc2f88d631c2a38d22f8c49d2779132e0328de31ad6352c71c8097007a05e494340dd804e01946ba8d4d23de362407784ef019e1d8442c87f701ba4f14210842d1af6126423a85310a72167c6c2447b804e01948c98d7523de362407784ef019e1d743b0886910b21d143fb80dd278a00cc210842d1af6010424c938886af13dc91841a98102445c0138065035202fc0658ccf09ea167c9e28d290a62108421691931af635f470c80411b5a01fa0d4c371277e020488b80a1097e009c0d488c31afa370407791930372046426541a986e202049df80cd01420d5c0dc8033099a06a427a937086af))))) (q (q (q (ReplayFast.packedGroup 6 0x37946c981f900ce03cc1ff91e32321031e04c91931a9e355c06e83ff018d030e04086bf0d66464c1e58701014a1c1420b80c31bca364c1ff8b92840f024c07482f3008a029a08ac01b252a1e9206ed1931a9e355c6a881ef01e60ffc8c882eb05da4a146aa40c7a58601ac4988d5f066a180a052c027014a0afc68240a5810202948d781d30d7a14a2061c1151ab103060138d04814b009c06e80c70102029416281010e0a1c0420c808123261afc35983d1018237ec35d86bf04c2190c03691930186069c1a9809d0e06026426084c31ba235640fc811509ae134c93e804f1b76092c8ca87a5104e1d943998811054205d40488493088e00dc083801b040e34dc0248d8a840f081c6fe42a18eca1ddc067815b021234dc07a8d46822b0ecc6dd40c380ce01a46a940a5834e0d4c8c9809d004e33fc6868cfb19ee01a4193809903de0ecc0618d1709d61904680928505f64b441758cfd19ea039c02280a48187026403480270666343c06184df019e1d8442c87a1022a0a9c121824b05d2340208ac333004e17b434086971a2902066bb8df701024b0c38286bf0d661c0438184c909960a8416182bb082e0c346fd82d908f637cc26683cb0229133638087030d4a1acc35d923d0c2238146fe896d188511ee19e880685b33794700857915da0bb46d442a18996132404092c3004e0b6423d91f1004e340c382870319fa0c34150447b804e11ec86f42d9804e340c68687010e06345c35082d889974d9c04044c9a696020208ac1151c0911fe0138d1486e349c4170433589f64a7a040cd77010237da16dc3390d1102060408dfa85b3009c68091fd1a1d0a861768aec810302042bb872e837301a415041a98ec6033a08ac64125ad033603492d881030204063d2d1018b1c0c26b40a5a59e02aa040c6bb0d660204052934503ea07cc7158e0b1b7a374c7028d5b247a190430b93af1c1102960628d7903f2333c0528d4c818b07d40f98e2b1ab6029691e80c4810347bc0138081018e4d1406681a901ba1afc35983d1018202946e18d611c6201a4125811107662e84387866d1c5a0a9c27c859f0f4a14c4413877702c5029623286bf0d660f440608115020202942bb8c290c0619041d98dcc814b23744708b99174213042bc86030c82130c0888dcd1c864bec125859f0a624e740b187750ee6211c42c87310f5e1e0c00d82db035600e405282eb037602f469941a9804e037435980c70d76185c35f808107a206a46e18d611c62338c1d98b9e8353033406386bf0d6602041e881a8836b296c1f38a6a835304540d486b30d76185c6dd83b31abe35ac30193ae83532e8432082cb1c8904560138cff19ee4f5c68b40cd818e4d1435f86b301020f4406080271a02374c6ec8db71aaa378c03481110766033499984f90b3e14c40b18775108e1e8c1628da5048a0a7a066c6bb0d66375c30b8def0aee2f52063c6bf0d6602041e880270666031c6bc8d7f19f201b408080cd09f60cd2066cd711a9a0ecc35986bd018a35f42ad8d850a7215cc5e240c78666020438180cd00e613ec9e183330e06045408080c6819b1afc35983d1018247bc0628115019a1af435980c50ab636fc0d481b526be06e46e18e1d1c5a0ecc29c8b96836b190c5cc8c17036a08d44e881591ab106e635e86b30ab64d7c2bc8dc91c460ecc5cb85371c7506a635e86b30ab6137490e87010b7a06d49af81a90222370c70e8e2d05b2366a0dacb99261a37241d98d66835313742bc935f1b9236744888111076603d45cd80cf0ebe1d8443588590f021dcc0d5820f02b5045635f86b307a2009c67f8cf71a0e437c08a40c7a39e0382040c7011ba202049a280c7035204040dc923d036a065c1b885b7048106d66e88081268a06a40dc923d08ca06d470593591c0a19047088d950e0216f470685ad198506d691e8465268a06d49978de0836b48f4232935d1c861c040da4371832e040403786bf0d660f240b5802b06af0d8c07041b9818e1acc35d8617020201bc0dc8dc31c3a38c42f98c43122a0d9407041b98d661aec30b82cb1c8a190462092611b9506d62de83571c7106a606a80811ba21c0406381b5037206a427c847f0b6e33520d4c0c70372065c06a81a90b2a09041ba8dfb0d661aec30b8e050c824c820dacdd10102031c26e80c123de06d491e921d06e2370c70e82d9276a38c21b8c08123de374406381b5247a160c060921d09ba03540a983710aee30a43208da101ea033c3af886b0f021eac8c581ae86e3245c9e641b5835211940da87010b7a0dc42bb8dc686e315e46cb83571b2a38142d6864119850d5e38793d083530b2c0d481b5a6da382a0d4c1a91c8619049d941a98af206d40d48856836b1c3c72240c7804e1aec3598cff1a1a345c3208c2921be48f430b93af1a15020603783330102040c0638dbf0d12038491e801d036a040c03781970372120404841b5804e437c48240c78102009c35986bd09fa13ec063835719f1031e27d84fd0102009c35986bd036a031c1ab8d12836b009c35986bd06ae3432063c4fb243a13f426e80811ba203048f786b30d7a031c435875f0fea033c0da83578aa206e60cb806f1a4506d62bc84fb243a13f426e80270e02343c6858429036a16dc61141b58b1606d2063c57909f6137440180c7258e3822063c4dd018d0206199806f0182) (ReplayFast.packedGroup 6 0x2caa3b7c11100ce47323b1c6e10df51d7e04f911c8e931c5c89742b780e20ada174c09f05d10b8e04f82e285cb027c17242e7813e0b9a245c073091505ae037816a82e301bc0b8417380de05ca048c06d012102f604d80bc82df01bc0b7416d80de05b20d9c09d036506de04e81b6891b01cc246448f80e6123a244c07309111cd6013920a8c231b7c89845f1886643f2266c071217913060138d0e88df009c6854469804e3422067c0cf20690ed63d482dc854303cc0858183037a00f41da40dd8caa1c32067c2a1099a03740679020825b062410d40cf863a033c0968f591d5a3d7c7a8809305de092c308412d83ea04b403485f11cce3b047c680ef00760ffc0df846905bf4afc03d412d812a0c747ec8e651f123aec07781bf00760bbc26040cf819e3d7c7608fd91cce1d9477e812d030e4052096c1c301de00f408583b4819f1d9418e806f012e033c7788f591cb63ab401e8069049603bc17782dd0f5a1eac3d8885910d6209c3a487a10f7a1d643b0919506a2029c0ba812d07ca05ac0198734819f025c3b2831d00de07d416f824b05c21eb442c80cf02d605d43b140cf863a025c12582e10f5621ac3af87ad10b21e843a4872d00d207d40198107082a1dac07780cf242613742f6876f038600f400d807f08de124c2458ee28edf17b426e8ea50076006c03f846f0926122c787476b9c96070c72342df812e3aec77c82ef0216070c16f82fb03551d9603781932355037681080dd20091d762d984a727a911a60c49014876b45843a3886b0ed604da089c8530f6d037626682a10eba044c7f28f6b049601a40ba8097063a07d417087ad0f56216443587a10ebe1e3c3de905d1f2a39cc07683ff04424b8406e9213019e140c2d583b50cce212a089c7651ed601bc23491ab022511a618e809704960b843d5886b0ebe1eb442c87a10e921cb40fa8069021610540de8e6101de00f40679213003601fc26e85ed084211a4249848b1f4d044e18e809704960b843d5886b0f7a1d7c3d688590f4207d4034806f1c963bd407783ff019e484c97084dd0bda1a2c3338f170d0e034c089816a8ecb0c740378e651eb23e2407781f507fe1d948d58ef88ecb060c0de84c904311d7604b831d099a0a847f2824b0eba05d40c9876310b21eb417047638e9239cc781876181de45823aec24b063a01bc0b5801f020e1cac7b547538e3a1a9239ac24b00d2025c3d687ab10b221ac39687490f421d7c00d807f2426033c23484930bda13742458f788e5f0f54186472b81f6026c20a81bb017a1a7611d847b04711a5e39091088227041c00f8097063a026c17084150f5606ec43580bd0f7a044a266c4cd204119ce037819702d513361508fe5099a4012310c3d90cb20c322adc7190dc21bda266c31d012e092c266855b0be23ab47a882ef0c230b743d5886b0f7a141a2f8c24b063a3b447ca80e905de06fc2f84607820e045c20a86038c0606fc0de8ea48c073acc0e18ef48be3025c17087b1104e1d6420a8005014d141e18e85068ab73dac1258097063a0b842ad8415020e042c0378f03032a05aa2adc0f9037648d417587ab10d61ef418e8f950a0f03cc1ff8350899b092c04b831d00de03fc0cb816b020e045c26685071d5a3bc407482ef00860b743d587b110d6209c3de875906a2029c1fe879c8a0f092c18e84151da2070c78144ff85de0bb475a44cd80de065c0b5810704960c7426681bb1ed6105604b81f5082a06aa266c0ff21ee43b491a872109970f5420b44c9812e1e4c3c7884710d61ebc3c093ac898748143d544c1a54a0b7a23dc721083b0f5486742a1854240d420e8f671fba3ff4797809503ea0444193824b07660b843d687ab0f62216443588270ee61f543c3833507de06ac0ba83fd041a06ec7c780ff047110767f2841d2009111e32c84d2883b092c04b831d05c21eb442c87a100d20c740629194866b07d403483b325710a86150903485b315ec10d42a185420b647ee8fd91cca3d64795809703ea04449a480ef00ca025c18e87830f0a216442387490f5e0b8416f800705d60cd49378f88866b01948b28df91df10b6615080c5064e01a416c8e5b1ece3d7c78d80ef012e092c0fc92f7232a469c7a887a102f2216477887ad22ca0bac16e42d9864e01a404a847b03ea0c9c19a8ffc85430a8420e82d91fba3f647328ebb063a025c07782ef05be1ec4413875927410b661d982d91e351076150841d054202540fa84471fba3f647328f2b1d760c7403282ef05be1eb442c8773257206047fa444783ea02540348327088e39ac7fe8f2f1d92092c08880e500760b843d687ab10b221ac39687730f421d7c00d8163054e033c210846f0a6217b426e902f092301cc2484447864e01a404a844708f7092c17087ad10b21e848ca4447864e07d419ac3351e590a867f8902b1ee640447408edd06360254150441d9eb23d9c7568f5f00d20c9c04982ef2311105617d82e0866b399c07791a70302405217dd2ab0f090b6604a832707663cbc7278f2d1d4e0a86077824b00760bbc17087b1104e1d6405540dd864e01a40fa83ef232a1e8442c87d6818f10743848414818b3f94061c3b31e690296434877e810337ec04080a523920312052cdf7010202940608099034e1afc359919307960d4c3808705082e190c26080c325860aec71380c71c4e)) (q (ReplayFast.packedGroup 6 0x4bf4928821a90db034c82d886d20b9268627c848885430a84781450381360c3c0f580f31fca0c6c06780f9165205d42818b2b00da025c0348f35022e05ac1d88771233a26849214b2b82fe4172594c30f1fca033c0f580f3012e0c6c034905d16560bac93c81bb16512cae1258097063601a416e88bf0fe648fc34585ed259a1374333882520c52ca659487d70f1a16bc10d4b2981f201b404d89a189ba038419f906309ca416a422c2f1108925b6411807a929b0e643e287dd080125262d9821a8613034c1fb430786120c1c386486d8eba129c1fe92fd12221d12430c319012e0b7445f87ad247e48ec966850125f9216638684d1212921563eb91b68a070c3c7f2885502ea092c034885901e607ac18c809705ba48fc9668f03037a140a42ac04f01220c3c07981eb03fe3f9412580690632025c42a924323820b7417580bd03c61c2c26984b320c12156036809b061e033c42a8861030a4172430c30f019e026c0368855037a013c7f2824b01e607fc43681eb0a060bac05e81e310c21c2c38482c90d4a27a41a58a2e8a0703cc18c82dd117e1ebc3bb905b0a06086a42ac4dd1e26139442a8f16922f0d6c398421984320ff41fa43b588561242187c3b5061e3f94077824b06323b4417782dd23821d643fb491580f600ec7684911849647143b0c29f07620fca1dac3b51f290bee0d582fb05c10ed618780ef1fca092c04b80fb0ec205d4488916503b60bac11c83fd07692446781818720b9230e87f829690e348ec03f485789f620ee215848a8ec303bc12583190ec2459417582dd0f5a48ec97e905d094e416a3b0c83b00b203ec12583191e06042c3b0803d0e8a1d1c93191a305ba0bac05e81bb026d214e2f182d290773f1c077831905da211a27fc6b10f850c3e7f280cf10763e54461824b00d20c6404b84ff1c8e0bbc3f982dd117e17b43d6923f23821a2c9348759053e0c3c1d887651c9e07cc96684dd0cce3a64412c33f0d0d13fe42b831909fe3b444128fc690773e54429883b1ce63f9442b80fb02ea013c04882cf096212cc43882ed1f8d21c607d8175049601a418c809705ba0ed43d683fd0472076c7818fc7209e410c085804910e123862118476918703a4768483b9076214e07b905a90773f94429883b1f29212608b816a9077092c0348319012e20ec72382ef0fe60b742f687ad238248049348759053e0ec418787651c9e07cc088815d248614c423984dd1d1a1244210842b0e66011c743430f9c8e1dac1878e4a9077212442b8199220603fc1258319061620ec27f83fd0fe60b7411c87ad037649a414f86db118618d431e8ed1133226844229280918713fc18c8fd5108a3ba2424ced105de092c18c88489077025c41d83b505de3ad2424c2dd23821d647818ed110920c3e02180a686170c3c385830a90a73f9442988c31f29237608e91569187092c04b80fb22ca076c17583b507fa08e40cc8e72917f0c6492982dc90e3108c396486d812e0ff41da82eb24f20f5c0f1485390a639ca435c1df0179214e429885985da2162434c03102420ea414b4861809e024416784b30a5d21667e38857859241823b7c77123521dba42ac33f01c1214e7f2824b06320b743d6876d10923c0c085906110a60b247e34853809204da424c1c51e050b7e91d92fc85b307ac0de803d05bd06b603d87450e9602943bb82d90359211e123803f05ba4e6c03d4845808a091c05392a305b921063b681369077025c176824707692096022824705ba47043ac882490731ee42014837886210bc363483383ee1f5a417c07b234a1dba416c7170dfd0f3e0e183ce904f0c6c40ec0e9008a0bcc40e4825838e029a411c747248e02a23eac2e1247e1f52410c16d103f1ba41e443cf82161052067cfe50102033c1d8882120563ff4191881e878f0f1c35c83ce904340147f2831b0102033c1d8881f84961dc43cf923f05c11d76032875c876b0c641da481d8126482240cc069233117f603985fc902b139c59447c186361f02409c06b23e9154e2a98554882b0c8c20a480781e238ca401c4e325bd200618e92e08fff07b49a647fd83da4bda3fdc4e127251fde04993a08fe70c8492247f1894e3a4203fc06500fd01ee032807a80fb019403e41ab812a06aa14fc069053d02ae04980aa85bb025c16e41ad812a06b20d8c095036111de0358476814f024c05344c78132131a23ac06b08e911e60358478835f02540d742a380d20a8a153c069054d0a9603482a482c7019c0b1415d80ce05720afc06702bd0586033816082b7019c0ad44c581321312054c093015102b604980ac85c3025c17047e990c220da3f2c86110311f4643087d08fc7218441647b390da1eca3c4c86d0f111cb642c872c8fb7216440e479b90b21e6a3b6c8590ed91f5e43493268e4b21a439247cb90d220023dcc7e50fc51ede3f287ca8f631f943dc47ab90a621023d4c85310711e9642987fe8f47214c41746b190e21ac23d0c87110751e7643888328f331f6c41047938fb6204a3c3c7db0fe11e1641388488a33211c28c4781908e20923bfc847103d1dde42387928e5321ac394477590d61fa239bc86b0f311ac642a86b08b03208c2c04519902a146200dc73700351cce399801a8e631cc400d472d8e5a006a394c72900351c96392801a85bf03b403282de8ee707d4982477180d2) (q (ReplayFast.packedGroup 6 0x217c41f485986d2105a423c85f0de521162e1864a90270cdc1fd47d9813603ec07047d58e16134a3d7d25b27891dce92387f48edf010424c84770ed7368c03e4761823e06da395c65909b119ce0538b290435132609281b6882b43cc888823e87df04640e981b685f710ac2a689a0814b491c05540a385da091c45f4007a00a132400382fb01460292067c0bb03c902964308f9481473dac06780071fca0bec05191b90149030e2ea86c6814b040c0528175047206ec81a824b00d207d41b88415020e044482d86731e6a138c0b6854d20bd0296190824b014a40d2051d1b9049640d40518175004e40d4061824b020608e40dd8cfc8187092c19082e10f5e1f640fa83fd07de0ec40618f0302d6042c00f872a8ce740d482d904f09c20dc2052c7d5014910de21b84350d8d181e04b83232379180e1ed83a686e3025c19183708b0f0ecc08487712352056a003c00709930bec078905a8827104c208870c879f146c293435f83b6132217dc0cf1a0239ca0d6c4530121001e0039004818b1ad437c401587120e9a003cfe5019e00540038f6b018a07ac19882fb035a3acc01d807b0e8a47149d28770860713e424841ad835a0bee06291b901fa026c0fb81eb01960cc419082fb1f5a01bc67d850309f23ec47d48fa70be61274409896e843312b424540c5818a0864181433589c61f5a181c9150e8e491c7688f9500760cd210cc0c5035b0cc4190840b12221d1448a40c5a3720c8406287450496498c16e82eb0e961ddc8e2877107623e5410c81ad1e05086607e8057017a06ec10c40c5a5f201ec020803d06623f1c8bf82c71e2a0784062840d07ed03160138858800f001c7b540a3818a3b42003c0151fca0c8412580cf000e07d40518edd00760c0a051c1f50ee60c8412580a322ca3c3401e830380f61d1493182e0800f3f9400a83210496001c18182e0866b06fc05443038642025c03487ad247e48ec93492cd00f64bf44b784dd008200ec249846b0bda3b8441d8ee2800f033c7f28015000e40d20d6c10b007a06f40d640078642092c04b8069000e0b840dd87ad247e45fc91d9269259a4be403d92fd12de1374020849308d617b47e8883b1fa506be0e180a8818b0f3c78140a385d60c0c4238fce802b3f9406780151ed6028c0808e72814739cc06280a2819b47848db40c5818a0c8419a81bf1f290316190840b018a43dc0dd8334818b102c19081af108a031406641af8376070c11c81991e05028e0d78ed1014607ac1658fae814701b4198809b0642092c03480a303763e54190809700d2038426e835f07fa46ca17dc1eb03e63c820d7c1af1da2102c0cb82410b4201b41988321009e0244249891110120bea1afc3210496025c034922924d21d8217dc3310136038426e850920b506be79a80c588160cc41f983b10edd028e0368097013649e407082eb09ba49ca00acfe50642092c06780a3020203f40818e5b1d0239847238773037e005417d40a39ed63f9412580cf035e0314051835f1d02105400ac015000a1d44054435f86420cd642282c51f8d03361628f248147028c190824b037606fc3018e611f3e014417087ad24021e6c19a8f210c0e065416281511f0a0e5402282f104e10316190824b06be031474083cf019a0b847258e4f0f5a33e43b240c5a06a0c84125841505c2041c3d69269018a2cac339435f81460c8412581bb03860d7c740876b05c21eb43d792010fb20cd40528e4f0993064c11c435fa06a0c8412582e10f5a1ebc93487d9018a43dc0528f02818b03143b841af9fca0c84125809700d2033c67b835f0ee633fc7408e471cc2033404d84c905c2393c10d87af247e01bc2d091d9259a06bc26e85871d2e442c0708e8d066613bc74c4cff9a02033a1afccf71fca0c84125835f1d02391c20a80cd05c2042c72787af1c96064c3ec81db014a08e21afccf71fca0c84125835f1dba105406682e1020e3a9c3d6867319f349a4595435f99ee3f941af8cff19f10d7e67b8fe506be33fe0ed9035049633f620a810b1e0533de0678fe50642092c04b806919ee33fc3b98d011d0233f47234d018596418267fccf703763f94190824b012e01a467c8e811c8e07d467ec09b05c21eb491f9201259a0cd426e8e4f19f701bc0704cf99fca0c84125809700d2033c0368cf91dba07d417087ad247e4804966833509ba3a9c0cb888301c133e6190824b24f20bac16e87ad24020da487b9035066a3cd267bcfe5019e39cc1998321049601a467c8cf71dcd33e60dd8cfa8ee707d40f58f9e86bf033c190824b00d20d7c0678333012e33e467b8cfb1d021dcc74c4cfb86ba49e267cd0851d2643dc1e380c517410d7e1af8ed124f239ca67bc0971dba3bac3b9c1f509ca0dc20d5c5c10bbd02961fe877307621d940624007802a1d1403d8005000e105200ac323014a498c0d5801505c106ae0fa81aa99eb19443864ce38a36455a66ac5b30a11333e2118474819f033c8104ccd822e05ca621c5ed09152cae1d887709653491c3c740cf819e4012436c4fd1049140e19f90f4861f13e42a6848e819f3dac7f2824b0636033c17782dd23821d64074830f037e02b2067c0cf1ed50a8699b8508819f3b441878fe5019e140c73982a110c3062482e42a183d60a84079831b10da092c034905b00ae03cc43082eb017a06ec82e84a70b66) (ReplayFast.packedGroup 6 0x140a7e9d1a902c13f461228327053d3f3e36388371f8f174c01b4e178e3e1a82262c42509891d7e3008e1684af095c3af4127824e45e21afc0fb06bd3ec627a859a9f5f0f74775c71d1dd535de01e8d769f5b10b42934681849e0ada33fc67f01be1a026a7c5c11aa219946a74fab8e6e1e7a7d3c2fd1f3f016c05e4e258942011c27084231f3e4c547124f9f8942011c075856119fb110c67e85089f1f015425980908d2f08ec34b82389bf71b342e08dfb0de13aee75d86f09c3f17cc70f479b8eaa1e6c1394f8d8256344a7c4c79f053d3e160e5821a9ef346740dc4daba56a47046d54f67852e0b327afc1fb0a7205727acc34b0809077e0ef870c9ea3072407380a89e8b1adc2944f3588ba1794797c6c10a593cb638384da9e57172c2f240a58e8e0bcc0524f258e721432790c245053d3c6e33285f49e1b19941f38da09deb01cc77a8f0d1dfa414a78bd2bb01553c5624f849d215d3c4e12588189e1f09ac1cf8dcf0bc13c3624f8f03893a419277ec4a720a120be01d882e9df321bc8b94ef580e601b47388e77093639d2779c7370f793bc6179918e9dd7194c3864ee98da23b9e92b91369dc72174770c7c5226d3b2684d84a7213d3b063778ebb8d62216a007c7f924461814914800f02b93ad62e585e69d671f141cf4ead85d24022753c6af0d5214ea752c6cb0e213a5e32c80bb09b53a461228e289d1b1f141cc4e878b821762740c26b0bc10b8617080a89cd739947384e6787aa0dbc20f4e65893a128c8204e618e8a46fc23a47738ee602a272dc6e31bc125361bf894c8edf108c3b744ff89fe0e62727cdcf0bb1392e6948d509c8f4c0c1aa43d187c20f42722c07300de361a720ce7702fe393271fc1771c9938ee71d817d03063bba71dcef302f23c7a71cc17d1f3538de7fc90a10be642e271ac3e7228a38ce2008e318f7221e26aac3dd1aa938be3e2839a9c5b172c30a4e2b8e961fe424e8475001201f2714c31b1031389e36086c504c13896211849708e9388e1228e1f865206e2438c50910e2203270ec04f01f20242014c023005200bc01a8e1ba18214aa70cc4df100b131422187eb1009385e27d848a9c2b0cec9ed4e1181aa034c34442dd808a0c9412382f10e5a1eb416e4e0f80ce07ec9214e0d88761b1a351c19302d90a9e19082a68d3f1a7c38386a29c17118c02e85e89c13268437a4e07846e16f26fec4bf0c8937ee42e882b0bb137e628d8df58dd21b1a6f9c5c30bb137c637485548d4f37c43d185db0d4e1ab4378915f073937c63e48863073a1aa4378461d8b9618726f7c6e90aa1348e691839a9bdb197c699c5c31a6619126f5c38d027e0eb23d0c5c310521e843224de98cba171c322445b87ba196405d83108897112c22d80369bcf0f9c2014de59fae3f943208fee909f1f8c4274de38dbe378638d86f89bbf170c2ed8d299a5220c26eec09b013e195c14883129bb70a0c1d74db59bb6242c6e288a39b6a228a6edc57b1209187630e85e492a316342c589509baf10a48dd4dd58516179a6e9c651265137462ed8dcf8f461f226e6c85d0de1372e1bf81330735372604d809d03cd37161eb809b013a37126e3c5c30bb5371611781e48dbb1b7489948b7916e15f44af4dc387b20a0c18943b98da20ee26e0d12b10e90ee61dc86f30e82219a6b5c03b1ad601f26dfc09b013a08a40f24dbd813602740f24db9805605ac6da88a3227a05ca6a5c3d51a9536de22b83ce9b6b15f44824db18dc21df20add1a502b536be35386ab0a7536b6380825f84ba097c3634dab812e0c649214219885608626d4c18102c1369e6d290a90b5a3eaa6d2c5a90b663eb26d0c6d30e25367e08180e09b3b13ec2474d9b80a60242437c86f10b536662f08d97a1a61bc26cac5c30bbd364e43086469b231a446c7c73d10c536364d090c29b1717042e38be89b0f146c2ab476b8ed611d2051c6410145361625384a31e89358e215852690831d5c0544751808a358a1f9c33107e50b864208754803313ac320832501d602a43a892630f96131c00c82e09b0700ec0544d818caa17926bdc04b026d35e604f833701c135de077807a9aeb04948bc4d6f8d8a14a26b6c7290e8d35ae3a392470fed35a6033931e9acf018401b4d658ba21b9c36344c386320d4426192b49ac70bcc055920706a9358634683589abf047c0b94d5d89f2123a69dc4f31a75356e1c483db0751356637186fa9aaf0de43ef4d55817607a26a9c4fd21c135462e085da9a9f17dc6a6c79d1051352e1b4841e9a930a0c1d34d4782920ea26a2c71b0e19350e32f87129a83149c69fc6c10bc934f638b8cf49a7710cc2454d398a4e34de35b86fa9a6b1adc2934d338bb21f8c41f4d3181760c52695c6ad0bbd34a63db83989a4f114c2974d238d5a1762690c093012e0bd268fc62d0bc9347637483ca9a37146c2954d198e4216da68bc71d0e19345638e85be9a27146c2944d1188ba14ba687c4550a5d34361c483aa9a1711742f44d09823206da324c65f0c91106611784189a0f1ba40b385549a0b1c2c384869a9a07023c25e4d018e3e0dd420f4cff866e0fda67ec77510152cae595839a99f3052c2964cf78b9e173401b4b2b8d521bca594c099012e19224d0d297080525be0a683ac85eb0d2c17a47b18f620bda48ac45d0a4d244612882e2917f026404b884490c3)))) (q (q (ReplayFast.packedGroup 6 0x12fc21e84d2a24b144c2c29124a5c7197c8c152e186961a42748c1f11d214b7e32f834b2549347e3278d1ea5bb0aac30a47ad848e1cb43d692b4a5b3193c2f552d78cbe1a3a96ac62f25a30a342f54d939b261bc2966d1170aa142d61bf86d1076d42be8578fb90b5a42d2963c5cf04f617a2962c6d10d9e2cd269fc5270e0e34fa960c58b0b122dca657ccaf135e159c5ba4caf8ada157c4d54a15942a158465749ef8ada157c2b489ee9b7b03441208dbc9f4b3e942b3856f19093e964f9856314013e867d090890b663e927d0c5ab0b523e827d1cfa3210e16b484652bf8da21b3c5d452bd83c6079c07d8240a5730cb417152b38d9e1b445e352b18cbe3a928aac6e70562172c30f86129c67144435791548e2738cc389505f8b1a417a957c5110a4d4ab632f885d10b620f486486490ae63a92955c58d1d494a966c89172a547199434752a1a2e6216c8648573242d4a7e30a8613253713ec24452978caa187294ac58d0e2145568aa852ca527146c48a4de38c52378a948c62921e14a3e93c84b8a51337ec593528788da3c6a940c5050da619942c5884aa4f71b2c93d494d869609ac4a6515fa2be0e7a93dd17321aa21743568e8c8d4f09ac353812b24f649fe21e852ea4f709ac6cc8e810d5234a290ec0570179330e661857f2439330e661857d156549d60a1852ea4e32b8c6e5899ca4df2fa46e58a22a35b0d941664fad8b1246b221cc4391f5949b61f3928aa4d704cc1069132a4cf133c29752658dce174c3634cc780ae03f405e4aad955a331c2be8ab6955b15ec2bf8aac94a702dc22f84da94a32944529857d16f929462bd857f14a1498e633857b18e14986541857b150949768608526a4b7163465852598ac632c292ac43d1b2d494e86986eea4a3210c8f8524b825644da922c5cf04f6179a30cc64f0b9618642f25239887a04ac91a52378dca1b1a91ad2071b2948ce21e812b0a5948c66e8839ea45f13dc34f4e9181e63a422d7c3e70b4e16bc2d184031c6245122d3c3e72186467c42d85a721924512916c0612457017429647d38e3e1f4a874c65321d11cee39d86f0a44b196c1a186a0a4430f9c4a64d979b2e37ca8fdc34323f548762bd8aa8a43321cc90bc66d0da61c42760c37f1d81485607d80bca42711b42b186f310c61ea42fa52118b821b3486a520f86fe1b6c358520d8b8e19b4880520b8cb64634350520986ea105a903cdcf073d481696286a4a40718bc35251ffa5aa1a928fec6e7079947568ea90c2a29b1c5c8a64e1786ea385a8fdc1ff08094536371914ca3f31b3437851f78cb61a828fac26b23e70dfc1cc4e0d887238328f8c5c70cda19128f7c1ff221947b627b8616a3bf0dfc8ef51e58562185a1cecdcf0739478e3368b5ea2670f9c899443b887617528efc2630731476e27b8688907320e443c49399dea24e28eac37f2535474e19f86a0a3a314749e251cf8ac627d2821d0430ab1473606a93c4a38f0e6c1bf8b9ca387084c1068a16a3831b9430b4e9f87aa3a7a8dec6f510ba1f141cd837f174146de89586f2a2bf457c37a50e1a1c22a1a8dac213130946ce01993c4a35b162c65351ab841a467a8d4c45f19f1211e36588469a8b0f546a251a7907e1f8c6f949439dea250a492cef51249467e1f38d8ca33300c401982e901be4f128cac7190e19464e2908036a31b0d0c202518ba5821bca8c4c71d0b6d461e0ff8d54a30b0db418a51838dae0f9c389516f88764f1275dc5c70d9a3aea80ac035278937a636690151bd1458689790efa1de21d230ec4550c3944ce3e39136a26313dc34248438d96210c41f4f2b8c363caa897c6d30cca1c42650c65f0cda3282670c65f0cda3382895ceb310b9447629186c699671634659510d8e3a16f2884c4f71c2d3fc67f881a290df21bc379510188da17d2326c5c70cda193274fc3690629328e74f8ca2a1fb187c2f350fb8cbe457287bc7b707353b8e77190c2a1eb1edc89b446188c20a4c2f450ef90be45ca6d0c6651b4143a61b78e16a1cb21748b948d19dea2342871c2870bd5438610789e48f171e2c1cf486190c219220cec08f0339437e1b58314a17b28a42368a06a17319b45c7487181e221c216ec09305b919ce07386728c0f07d4303437183ea0dc23aec0f10eb921a608b88689e371b4c78d4e2b81e238aa70cc4251c31358607b8d60825b03b4096458783f2161a40ac0f110291f0607787c09fab026c7ea5085808a49627d3c0eb01513d461988d9e9ccf194435242d983060b62401c0f5100520060798800898b137c2624d8981fa3e9a6bfc0431ea135f638f8e669a8f0f4c6a34d7387ce45123fbc0e50fed009e01390fa9ae3025404c8d7f222e35f404b8d73258635c49c08d890d761acc8424ddd87b2377244ec7190ec51ec60498097116222743d888a8a153016414b50a18c4a18ec245509b8c7612e284ac4fd06720382842c5f30c2e244a17bc26b05ed210e42f86f08f6322fc13587b11085418e31e90f2a0bf1b5438850439bde1d92817c6b70ded21ae07d886aa02b21843794ffd8d8618527fcc6931b1e1bd27fac6c507993fc60b88ccd03493c5619c8682854f20349de424b84960a9a764d06120ea19048064ea38dd21b9c2464e9f8cca197c64f47f19d923a7c3f88ea29d933c547644fdd8dd215341e64fd98a8a45da7eac06d01f2) (q (ReplayFast.packedGroup 6 0x176a9e3c65f278e106c1a192a4a59b43e4966540980c24eeaa03c5791ead50162f990569b831b5c6e09144a807104c11c402583aa06dc01287d8a77b03dc9de535580ca4d52a00c1fb0a6a4ee29ffc4e7085211d2207c40f08121c329fec423092e110a9fdcfe9076640e29fcc2eb014d20be072882ea7ef0f9c77c429d853a17da71ccf3b1c7239e29fac4530a594fce2d2868ea7e3115c68f53ef8d22363e6c786f0a7db1b0c35a83cc9adb35b403f53eba602098c16b830ca7d30d0c20b4fd18cae3cbc2f4461d8c9e18726a7c25f05d1045612281151fa11b4e3698d4e9c5713847154d61863e35829f1c17727c50d9631283648e5702ec395538f87b64e3a9f3c3d31a0111f6315847ca7cb18ec3e9519b8e42466a230c65908c1342e32a8d0aa10b03a484253d58cae4f52351c1170d45479e03391e6801f019c00753e383da4ee29f0c4a3008201f23b5c17d1c56127430287ff002e00143b5534180a202426a4c3d91a9148162369052a3ff1794922844aa3b70f64386436786ce4d0438586a0a2c70f7486749a193421bc2890c13322c537561998d9e92df47fc34d493d8b963752468cf071cee05e479c4827a04a3f2c76a88271fd101be327862f00de0f6c14585e70d8625ba037c62f00de036e22e864f0e3a481434d861923b6134a037c93d0c9e18bc922912108ba250c2f585e504c61b0436186b50a5a04f426c803700de036c1fb83cb11a1136604d80a109b14f7e0b493dd8aae4eb42aa53db8e121a929ecc169079944769bd911ca5ab05941e6529f82ce341c3628d1c86cb0d9433e869ea24318bc327871f224245f28f5c6e705624a7a4a1c5cd23d524f6327846325a9223e44785690ada221a447c88f0ade24f249ac5670ade24d249cc3cd07960ab41fb49258b0616ea472c6e70c292346468892512863bd4472893907ce4c341bf91d50b561f1a9ebcdc9028636f29eac5cf04fe179a8ebd1d701014f4e0698240a5cf1ba4973436186260c541b082e89c7f0e246b24e3b9c76397c71f8e48a7a3114401453cf86120902826d009204a0bbc76a5049a0624124387904ca79b384434f53bb81424eea9e5c3e715a94f2619682e4a78f0f848664fa7808e3e9a9e1c25105cd4efe08f816aa4ef079493b81e8a77710b401b53b9821205729dbc36f06294ed619b82e8a7674f1404053b182da0f323e3c7c707314ebe19f8688a75b13e42454df5871237d2410c821078d4eae81c906b0e1e41ba3fecf391cee40947f487fd1f314ea6373937b0d8d4e1e9c38c04a74f30dc2c58c20a74b00f403e4fa588564e7a4f7c9ef1f494e8e1e693a182461b1a88ec6e922394e7e1c5838d006d4dee1c7939e80e301c406d937aa73f0e4401b47118e221b4c622539d9fd639e48138f3b0ffa3e6a9cdd06520ba3fa481c90531cee41bc7b683290be607d440a51e39bd60eb41c5803696c3478c5b053998dd2148c1c886c6a72f430401b813d0a514e5605d84d6a727059c1e3538f82820eba9c6c6c507914e2e1f38b96a71340e481283ff1f314c169828a0b0b1a28029c3c3e717494e163e888748237046c08e86c6a7070354120537f87220f229bec37f17354dee03783f7078d43be8778ea49097197c425537983fe16fa918c26b24614dde27c84ba8f5f1ebc26b5375a6ea2c0c2b78992a6eb158c2b3899089ff1b4427f53738a22454a9b8c16b0aad4dbe31d84b4a6db2ec44f4815918c14dae22991570a5e14749b5870709b6134c0ed90f90b714dae2df85b703b643e426a464b85ae192a9b4c68d1e494d9e38c8d588c9712fc325536581a60fe29b1c2a907994d7e215848ca6bb170c322531d89ee4c729adc2d31b360b3a1e8c6d507a1448e2c69122a6b3056479c53578b0635ca9a9d32f074d4d461f384009b23197c6c8914aa247144c891534f887a37ea880c65d22012e46596826b17214d363718748a6930d2c38947af89ea1eba8b6c6df0e3245b29a3c0d50b3d47be2c191eea68b285c2b38cb0a687157c2b68a02a6831c7c1b3841ea67f1b0428e929ea67b1b943638fc78ba23f1a99dc65108a6134a96ec5d325b914f6932803687a3205c86485130b1a14f438a815307a14abe21e92aea67343bc958528b8f261e52437c6cb10dd1f4e32887d2a4131c7c9044847a516211c43a44ff84d613fc288826b06fe0e643e487a3244e177a694cd291b2916c61a590bf0b621012989c7e306f20e7c1cc812b0d5a4c4c29653358a3a14a2999c55f0ada27fa998c44d0a594cbe13c8289006d11f637382b10ba211f430a532d8dd245aa995c65109b514862908d64a5534aa4284532781ee130a8d3d1a726011e063c086f49b570c646d5532581ee1a3418f918e9d831b4476053238dde1e068698dc68b2706a43c0859289ff0dfc27f532187ce2f4298fc58d1ae54c76050933e9bc318e46f05319a49a371a98bc77d0d6e44ea91cc3cf2472344a98ac43d079d4c4e21e85dea6231b148ab530f8b12162c656530d9ae644e48f9530b887a49d2983c44d0a4d4c162c4858b13fd4c062e18646a5f70dfc6efc26b1bbd450e2bd8b589aaf450c6ab839a8ef71f143bd52f9829a349a97bc45324e94bd627a8596a5e713dc70693c4a5e3373c2ef52ef886e1242976c4fd0b2d4bae091816ea5d312fc26952e78a421b1a950c65f254949469509250a5cb) (ReplayFast.packedGroup 6 0x1a92a8cc45f0a59545e1e9941300ba45620a2c389028a0eaa704c20d1c11545637a818b0e7e2192a89c05d00a60682765c3d905060052762c42d27893ade019802302a10bc61788ecb1d6e0bb476244178e0e1c2c20b5511aa164fd2a87cf371e0a05e473a4ca99952162c6604eefa61e3312726d50b0a51392622c806291a323447248eef030e3932724c18102f63922a86d1070b39542e35b86c5079517ee23685fa88331c841eb84189e272c1c2bd8b04909f17044274e5f86423c4a720ce411cbd54261bf9120aa0f1974347524fa49e0fdaa82c4570a561b0468f55038cae17a28c7c0f3231d540638384d2a72b19649ca54738d861ad41e450fd8cae0a1c87e4fff89c607f43eb4fc1936e0f9c4e54fbf839251ca08ac10907660452178cfbf1ffe0bc47e04fbf85e60bbc7df433581ea0cd2a7fc3d322b153f62158488a9f7203428454f98082128ca6e54d1893a5372009c07301c200bc245400f89c207b40bf849b0a6e003c00994d0801f05fc24d81ed0a6e003a470c4e1092a23821b3c71f06cd53de0f794f6a12f10ac84b54f787fe08828d2d1a502b953d61d9829ea9e7182c30786c6a9e31d3c3c98806a59307c496454ef808221c266ac4e119a953b6076818900f9003e0078474805310ac014545987663f4ca2c47998ef21e642b854eb80460242667c495199d46968d292fca9d314e423c54e781e24d52a72c4df084a131a9d0c12127414b2627192c8a9c71a341aa54e183de0c743eb54df812e0c8c9144d67906e359aa6ec0f100fd474627a91d09e27025c789510fa21e0a923f9c2ed0fe5536e07b84e50d1a143284bc4ad0ebd3a6e294913b1a113a2e74d8e8b093a425a74dc49509323a6aa4cc65306da5262a6ccbfd07ce2e729e5cbff07ce2e7a78fd3cb15cd1a0634082d49cbf3e6472f81811e3d34769bd8d1c82c305f40b054d78212479aa5fc097297d35ae0728d6aa9ab142c320880b1a5a131aa69c0f1094e143c99b807ca9a335a4007801708e9533e1f38b9aa99b0f9c5ca54cba65e0eaaa64c51b246d531e15882d2a98b0a2c87e493d8caa24f2a61c6552985370e04d809f1b85079604d809d03c9530e22e84d89b9303dc261495787b605346e448ab92ae15f44554d8f9b1e35caa60c7091b7952fe19191e6a97b251c2be88a4a9773e440be8f30a97305e477f54b78dc61bf26ebc4e71bad503e327940e9ffb1ae47fe54b581ae0fdaa59d3e5220552c60df821aa95f4b4c3b3485987aa21623a6c7090e160db43a654ad8c7a51daa55cd3b09ad52a6158836d0c4a0b3a9c7c283271d3cbe22e8f2f1a1543de6f98d9710621aa487b54a78d9e494e9298df2a947528ca52cc230afe29c2a51c57d0af629ca6f6c4db09ae10f425f8deca4c349842bf857d18c9528622984daa93f050c6aa549d8b9e09fc685549b88ba3a5aa4cc3d905060c32a4bc38302620e6aa4ac4bf26b9524e07f8d9aa9230a64166548fa1a63542746c1bb0ee534ae4158d2b1d19057e084815e849b09141268398a91b1b4492b91f2a9171ab41cc4da39b464ffaa44c63b06da399a8d0d1a10bb1521e122831b03711f9e8df87e6a1cf138487393fe8ee703ac3b993fea90b0adc16653b983f24ee29f0c0f127c1520e36889a0a903375434d53fd80964ff298cd3191a85364e2e3865d1b2551fe1a187aaa8fb046c01b547b8c3e172c8bec65522f9179e14386570bcd51e607f823aa23b447401b4dd589fa3752a3bc6e30df13bce01d935484e30e041cd424781de0c64123803f05da0d447798270843f16b410f547580ca03bc18c81a8a8e70ffc18e881ca8e3146ca37c6e902ce155aa36d3b3085a0202683c51b1a0d51ae3658d96a8d3344ca33c05f0a4d519632f8646a8c7130c980546189fa513a9dec4e52779517e3cf92472109517632a85ea9eef07ac0f881ef1eed516e1d487050d8d516619382a4a71b1adc9c6541f8dca4b74a0f8036a8af039403f476783de03d43b3545586720ba2a29c2b1059d38c6357853e9b1f38c46f346939b1e1a4a3cdc04505e61e6c8425451807e01f2a27c33f0d093906720818902fa3ce2a26c03102a1512e01d80a6822304440ae41e587ae0792a24c2ef06320d42a23c5e328454c0e9818350a88b14dc2b854438852139c23b5441807601f2a1fc12302e5130e12382ed0985464604b831905da46421cec39d1d0150f618c8358a8773f8c1d99032a8731e1c3ad54378dc64522a1acab11306085c5444fa38e3216fa4a4c0f512913e867d08fa2a86745fc17e8260a863047c0b6511380a2444aa17c0ff048150b627984330921277e2c589df042e084c4bd49df93be083c5404cd58936335287ec5cb21f950ae0338069077550a670e82cc8e5f194c3975427822e05ba723c0ef1c8e01faa12c22707ae3402285c4df0a15508e0308296a8431b8437e40c5851650841d3870b0e1203142f354218d721b0c37c87070bcd0abe15780e0908f157c4234d8d8ada3632a0fc5d1090a18526adc14d1ab5507636286b90aa9213e347884f0bb1506e31990f2a833433495293e987c24fa2a0bc3e105320f22a0ac7a910ed504e1e98014a7d707f41f693eaa8230dd41ea871f082e0f84866865b21d1132e1ba871f0995503e1ba871f2405503631c90f2a81736849268d50a7d703dc27191908f57170c3d187ab27d6))) (q (ReplayFast.packedGroup 6 0x6048d25449a97239b26edc3d91bb53f4e0fc83b31fa6512284ac09f212920ce04a8832ab1b14d4088553f97722f7c2368bc696eb16345ba50cba186432c8c142afaa7e3ed42d490ae811301b404482aea8fb01b4028947caa7f16ac857433b87820cea64cc63f20d927f6581899115b22b24a9f8a3880f700f4076818300f51a9629889ef193215844fe4209a0de3f2c832905304123fa22f5c71d0d4a135c07e8f9e8897195c31685eb27aa112a8d9c6c50a3a147c9978602907320e46d04c8d93de2824646856b196d3cfe29985351e7d13d627a91b322f1562e35c86c30c253e7e26b8f9f09a5562632c84daab0f54a430b55858a3e0542ac1c51f29b5560648a86c11a15480e1b69202aaff15f45c155758afa2dfa901c70924054a7e28d852728e24a7c6834ab1956215f466053f7952a15f4647529f88564eb26b1c51b1a2651c46b194b09c5f10148c587dd0d5238ba8e9ca730266274a899c57f169101c61ee807129453e3638485b70b7e160c8e94a6b86da480a038c0710e12227453583d91f1a44cc2db858327ed44ce5a99133226e07fc3e185bb21924d5a038c07107ba55f28e9c1ff1b1d39161fb833123a5309e3849174935b0fdc94f45eb8bd617924b8c9710afa26b2451c02b02a101c61ee88a300e124e62be8c2680e3391437483dd07b20f5403893b71a263adc0a8937b022e24e2722c3dd07b20f5438281670dd24edc68983cf1c8a55d49cc8df902a255fc9bd4a6b87aa0f74535857d17f155e6abc8a4aaaff10aca3845eb99ee0a4c2f54d1d81ae059c9db83cf28e210ac9bd8d1caafb2e642be8a5aa39709dc14280369a3b1ba48e58d1caaf71c242df55798afa2d62abbc2390b7d24960ff89249657100c3ee87df0f8a217c595545983f25162abac6c3127155ce81b901b0d1a40faab8c57f14ad53d631985e6a9d3085c1068a72a9b702e40a851b585824b0c1854ab3864e0c8c7eb49eba36a31cc559820d1435261e50e89eb0426261a53fc97914fe085c54a4d4f8d721afc3628d4ea96304ec0a380368ff707ac3fd52038c9e480aa24c32729e913b627694e8801f03d4007416183da0582074c0e9289151d604b9474a1c719648714ccf89c2333a416c6391059444e0ca9112a8d31944269544181ca5102397c36f0e5d515e01d9456a897065ca17540182f65002932c65324c94ede28d9468818b18cc0624ea58d661aec33f861509f6445ca278080854f03cc15347119d4a1c429d1c39127450d863298360a64b139499253338d9e484a3a8c0e90ea149de3829276a2471b548914a15a66628523aec1890eb921a600f8868a4cb0f549db5147871e4992703c7211c0d44263289108a0bb320c2c58c8e9ac317c426b46818d020b4a470c05d228d1fee07394b0822307cc08847a7aa0216fa23bc2ef28950ca603381f9248508261228e1f0f4e4b4c2f984ef11c2411c3fd8ed50412124c23b842906511fee1228e1f238a1d1402294d11cee41b4a2f82cb204908261228e1f0f4e4b4c2f988e1208e0824194c4cf20b908261228e1f0f4e4b4c2f9957324d21efc3c9879f065213bc035842927221fec73b90251c3a03dc6b094db2ae220641048f98aae7091470f87a725a617cc04980991daa417483288e1099e411aab8d103032e3c1c79c804902121ca23fdc5f31c461e9c96987fb1cee3fd6165906c9de303a4778440d880e1034386433986722442745c6b71fe93a267358e8b093e126c24b8e889cd739ac828556f8e3216daab6c6b50d861aeca8e556b829604f47e355698caa11542694415882a3fc28dad1b5041e085c54551b5a36a27a2ab3c1491a2555961a386690d21558e1fa903ca1b7194c86d502f8c7a40bc8ab4749a2ae1adc3a4556188ba49d2aafc1592a2955761eb83730456107aaadc25128a9556631584bc897712f41da84baaaaf18f48885555a87e333429455538e4216fa8ffc63523fd55462248526aa9f172c685554d892a403a871c4550c6a438aa96c6352a59552e15883c6a6b31b7c37d415582ae05548dd50f18ace4d62814c51d1d6e4cc230cc45d0c31403e2e085f48c4f189c8784edb84d6392a679d00f1db60bbc8144cf1aa9633c43368cf2aa97197c3328ceea97752ec7365549904205aaaa3c1f103de21baaa2c5c1225e505478d55438cca213aa40d4810d4949ce04b9272a46f172c91b52279b421704439882b244e1762aa0c10304814dc62ab811726e154fe0ac877aaa7b1b8ca9dc6330df954e67c38f2902fa398a19dc33b056d4a9633292a4a873011c22194390151522e135882b0f8a522c2ed553780ce01940c755359a6e44eaa99c25907251dae270876aaa6307b410d552f9d6e1754893802102a1500e0819402aa5b1154a2e4daf8db236bc2fc552b89ea3b127d2c0731f4954a621b8488aa4f034c11c55258cbe4c02a91cc0b042e2fd2730d4d109c239826ebc0991bad5486068823ea9970aa49965193823a464a71fc1490a521b1428e851f299514f61c48e3f0a79547e67b82912a051dee099818b0ef644daa8ec43709194b469cf93b30d8d45ae37282b122d64e4c0b386c50d7e1b0c2aa8557061213e424280e127520cc40429513059911ee359847a9a2f194468b51858ca60a148c252458a3614748f551ffa3fe491467b844b25a144e68f991392305546e38f865306de) (q (ReplayFast.packedGroup 6 0x1a8c29455e3a49e4eca67cc45919f15786360956b0a51577e09f8036abbb15f466555db846e0dcc06355d7abae2a72aecc57d1849575e2be8ca68a7b1b9c15892d5028a14f2aeaca870afa319a96ac39125a9574e0a59396aba304f40364847908e3172a91c38929fe548cae7c117079956fe9d193b0828b0a240a25523a65e504a912d183244a4d42a41d0c1260d48ce6e4868ea3df4304919512da496344a85acc1520bb19ac1474e91846a3452604c1711e7119ae3358743981615ec604466b8e8619ac38f912c990b41742c4858d1909363689d8d3b92ae46ca3a1c66b299a2e545fa87431816211c603913d139a548c6c6474397ea1b4438e8e1b139a3a442b38c072282344c5a1812b0b6e0dfc1cd85830e861f0a2a9c5590aa6121469d4e91a33e47bc43740cf87ba033a335cc15051e56fc3358c0d16861a9c93d959915d119aeadf8c0d22e6216c3e690c9299a304c47d8b9516862fd486686d124f642d477c8da129061cec3358e90ab9b255cae0c14d2b8156feadf828eab97197c60855bf972a1b44adf8c0cab930da4a148e9eab7f0534301852f04c656faa3fc65f28fd5336a668bf4ab8f15fc5b455c58afe27caae1d59d1a2d57068d9852889ff170c27f55bf887a3662adec51b267956ee8608528ab7308347ac55b782923432adaca6d0afe302a094c1292a3200da5dbca5d0afa2eda147ca6d0afa302213ec3d90a5a0eb428f851d051e09f401b436b86ba0dac07055b381aa08e264ed17903cd2dc613191fa96cb2dc44d4856716c927d664e89f50ace321aad8d1f3226e098c09591faab5f10f47198ec099271ee48fd4c83992627c42b38c82a3f735548fd80728f031e045a755ad84b20b32acac3dd2b2956ae31f82d1059e56a60808090a57b4efc95e52458d824912ac3c6c10d8a561a70dc2290b7d0d5e1b9835680db01b470d509580da42526b1c06d1ac534760368d1c91c301b447051b380da46ca8e5c06d239552c603694b0889701b4225556b80da55aaa40c06d290138fe0368e3eaa3f01b4a8f519380da464a7e3c06d1f8d4cf6036933ca2d701b48b552d180da4b4229ec06d0a79359e0368d66a81301b4a0453a980da4ea267bc06d19ed0d5e0368356a4bb01b492e541f80da507a1b3c06d06cd37560368dd4a3ff01b48ff53bb80da4eea9cbc06d272d4e7e036939ea3c701b48f1537b80da4dea997c06d265d3f3e0368fce9b6701b46d94d9f80da367a6bcc06d1af13d460368f508fb301b43ec450380da140a86ec06d21b9038603680e0806f01b401b50c180da4302ad3c2c70d41569616b834308b556661319598a92b196ca4a414182823552ad1c2631d3d56861eb8d3cab3f08a47d1559d8ca246242df87af01f621ac7cf802321f1566e32c8d44ab330da40394b058d4e2c12acbc2291aa9565632c80bb062551fe39e947f0d214d4e05d81e695f703f41bd49fd909a4b824c8cafb132227f41068a38991b01b49a946a58d4a3232ac9c06d013600dc860930691bb076c46e815086c302ec0f3928306c1557e08b816ca7434e840b6553b8e8620a2880c5c7220152fe390912ca8fb3a2c29453fb8846110a47cc5672abd01b603688f8a7df098c0394ef59d1614b247ccef511f14b0613191d4a48335bc1d451db8e420f5c92050618b06466a1d6d061075941fe0a6907e8c0705346b78602844735bc1d6421d844602fc10e51818cba4b828bdc4e108e942c601d8870a0ff180c830c6c50a593eee2b3820d2abd3d063668f409e870db40394f418cba4fba79ac12b1e5d3b6683f8f4280e70f7405d8659062901b6039806d08a612da6a6c0ed01de462a6a3d3fb1e7134fe0a683db0a5a1b141d44b7d8a6e3fa2551c5c108da17646a68f1a918f194c8ed48c5a0fe3d0242bccf1212519860a48d6f1a8d183e10a918b01de0642306c6551e69182e31884571a7e1bda223c6e12a750f2e33085010d1d022635b917a810b0b0c04284870c1a0aec15f80890136231a16ecaa30b1a2a6a042c60d057e17c442b806d010a0aac16e809b0c16183c1e5947d1c350bc6223927885bb445c961808505760b0c30682bf118e0aac1e5830b00da00dc08382f120963b648068ec920c23f3483a88c5084a0b72463c09f0142231a5bad2c116ea2df245acfbb0b6642c242bc00d01010f2e1e588b510ad4476a1f852890af12bc02a842b26be122c06a8091032a344a1e5c4af08560b0c1e588b5275a122c42b80df07f641c481e870f20e922d645a84af057e015421582c3057601b488e80d905564304a588528a23b10ac307860d0912146c689813b223a096401b93bb013e026c463c30b05e23b24463511d801a51b245ac4af057e0154215809101a20354882848b0912183430582ab116a51f468948b58bde51b21e5c4af00aa0f2c04884af08560ac49af93ad1a0d0f2e21584af1d46015403680d101aa4dec245848907960acc3059181223922ce459865f116911e62778478854f139415352e7821252fa3a9c6530ea54476973911ca0ff41fc29c853520f941fe83f8537211911160258444835f010c0d7559189ca1a3428754bf83f252faac7d15708a616dc28e8303096d47e631994768c8f1bc442e883d27de0bb43234d938d9a19748fc823324224fbc43184c30e7a03dc34742338d9a364a082c233020952e631f82d4a34b) (ReplayFast.packedGroup 6 0x5160a2862507a60d94a7f837527ce52cca63436587a605141c486e705620f241b283f687a70f4c0a2888f9ba638fa29ec6c50a3e147499783aa87a7051429e83d32c452236b1b85268a7b14f40a2888d2b9a1c7468a85b72b66167a446c71d0dca146c8a08d1307ea4dc488b80812b8521be0498ef08c2f1894a1a453d828a374cae0853d028a189430b83f5047a423c7dc8fc1036a083c1068bfa8c2f50d44f7453d828a189424086ed20ba14f428d86e51c7a344c2939467027e4dc46e98fa48a7b0fd4240851b0dca223c2b78d130a4e519c7e0813f26e2384c7d2451798f628947048abc8987145c8dd4145828a1b2c378885d105630f42618957029a46cc296843d1be6311a261ca7b0afa30aa0a2c4c310de19841c486e705620f241e681451a1a4adc0ca82cc828b1b9c1588389079252d41c486e705620f2492792d5028a14f49978fc7086a45c430b486f89860e2437382b107920f341f0963d111a0f4ca0995f510d24f0c448915d21f621bc32d9179112e02844ae8573000d225ea8b82b10dce548c7e384850c2d2246a09826307121b9c15883c9079a0f4cafa86cb07c2250449f856f112e4c644484941a82609e4a8b94ff232637ba49fc941263224fa6f7d51707121b9c15883c92a463f1c2428def28c24702446c3890dce0ac41e483cd249e4adc18483f701ae037c19f888d0a4257d4ac383a50a5114861c486e705620f340b48521265d223668685afa6820b32261d63d0dda42d426185af0cc222341a6891b923638fa446c5631c7e255ca5e45af898658f444685aea7d30f9cb2090bf148a38244ce533da376145c29f488d8dda42d4446933d07a61c84a5f93e92c5d58ee533857d17ad58be53c857d18514fa687d93e91b214cf61a68ba10d961bbc43387b91802590c57a488d8ac615bc4e745afac7a130c4f785af1b6a58ec294814d294516be36586ef10ce1ee41a68ba1180216bcb218aee90f70f4c6da963b0a4e519c294813f089a58ba261d56710f50d368a5885d107a1b2c87d865f1b22536478f9301069a4c8c1a584c290f758f437291410a36344c9db8527027e4dc424284872caa0fd4a368fa501a236e411c80911c8221ec2be888c9f4b3e9499e565587a636d47d28c8caca70a2402f83aeaca30eac998c6c52662591ab27c57f14895936531857d17a5592e51a857d15d95766aec8a74ac93577c99783ae95bb28cc2bf8adcac8f0e2caef9519273d59160aa818cac870d2c9a852338da21bbc431873d10ba20f499185c30cbe36449199464ac834d4434690ca9c63056471886dcac7f4bf426f82a0ac7b4be4b1c563b87a61b1428f851d191958e63158453096a12f488b927909a958de22c84492bbe56eab1acfc705560b3c1688261065a02341bd5345825e14529a1d34326894b8e53a857f185d172651192e313c914563e681590dba0eec122832703721e7c39485c90a2a1ac2b19c65f21950a565a792e316bd0a060a6907f0a5a0a54140563199da33ac33690caa17342e45a74be397c615fc534562fa73e3232b16c721253158ae52a857f170d58a655a857d1989536e229865922ae349c28f94db09b5478e79881811cd909f60a6827d08b2112414191e2a5b3115c96c555180ba14ba92dd0c124b6054401b844900d9496e294955129613eb67d6925aa4e746143db88670de61b443668be6a30b47cc5ce40b587ba02d48c24cb38c8249ca575cc1b15d647d45cb4bcb8d9a2f2a654cca90b1232ca947c65119c6114c99d84db285a4a3a8bfc05922fd120637284810a364dc46895627a3aa2d6ab12cb4f04d647545d05623a4120d941fd5621841a2702a1ac453286a4ceab0fc45d28b92f2e36786d11795477e8ef8072ac3b29942bf8bde85030a04860561b85564302301c14d27a2180c294851f21b95866376905cac2f3b8c5a85615a68e16f2b09c1990a51231e463949927020202b08ce1d05a9583e28d93072c1b52c468945a7950e169c557560b8afe31c2b04ca630afe2f72b03c3e71a8519d61f390cb0cea21ba8c7c3f529b240e233ac6752186219c3dc90cb09e2467c9a881f1231d113e2e6844eac0b56cc2dc4d8181aa0dea227c44f1b01148e2919398ac070a2cac04d418caa3502b00c4570a4e517428e94898a3e09ea8ffc60d027a47fa146d42d09a509ee146827b006d50d688b84b4a7bf17342e795dea79b4f7c25c4f4dab6616f2776c08f05a920be72093051dda3a847a6882f1f0519f622b9274856b1b9c33e82b50c2545fe05e917f27994f7ea1684d4a7331ba49ef5175a86a08341098a189a8311746a050c78b9e52c22f5c0d5047d14eeaf686510a7617aa84dc71d1c350ed638e91351a0645d41da4dfd841a462a357c6512676114ca44942d09b649e484d453b8cb637f2238d12727310fa610690c710ce1ee420183eb07d2219439f885b102e21743e285670d9a04cc89094970322183c8db82710d5e00fc6b6935508e2163c29d55ff88924e5aafec25f061957ee2298d02a4b7496c65f53db8e164f6aafcd467006d57de028852aabeb0e240b68117075157ce2b3856f180d577e0a795deabe310ac94d55ef8ba614a4293844d2961174e28e90c12962117c29745d18ba61b042e894b10a51519ea338528abdb1c74328869aabd71c74733475386da1d4aaf4c57d1949579e2be8a0aabcb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ea41858ddd05290c2e2e382330cba3d0416b85f706860c2c14c94289f572f2c37788630f522d3c6ee8bbf14ce2fb45f889c7179a11b489086ad1e35377679a8ee288c737f4228c2871bba0f6436c845108c64e7c1d346d987b237ac36c814f07593de655d8a231b962d3a74dc46d20ad399e55f8133145139865508133140d38be5f58be717d2192c5e44e2397da2fc45e68e138b824a1a52aca55238643846384dfd8022375e3768c989b23123421a85269adb31ec3258c5c9a431974aa6950699ab04ac1d64c938d8a591a1b0c3dd06c12ca638e86a0835f03ac0d74a6181ee564223bc0e508ed25ae07a8cd4843f03d410f476b81da1daa140c957050125a631692d88c07255c301494b8c761d4a499c71b10b124c6382870306b904560348114925b137ca6a48d380ca35b2465c06b1bad22e624e8e6090331b44a8447b381e6538219ac1f106691da60938e9a8e6f158ca53421f83e2087a36ccddd2a3d192e36c91008a2f1a9c56a401191720042280d42702de147c29643978d4e2bd2139d4272579099642e883d1056170c6f982499b8e06e621e817784c60ee2008ce2f002104be5f486a715c50046a3d81b90dea219c3dc88630e7a21743e2851704921404095839700222fac5d6873723f6098c8c240118a2e06e437690b5049214041cb86f510b617b436891d5025e004449689e50a2a3172008c5ed002209941bf88670f72216c3e690c910c61cf442e87b302ee09cc28a85c98b92289228ac0490f9a0dfca15934484e734844b541779406252c65e83cb223e4b847ac8663040a05dc40c83ba802326640088b10825f475436883970dea0bac09789e500223172097d1d504c604ac37a8c9310cd0046024885b0f9a0dfca15885d107a04bc0ac8515077600445948e231f5609ca1cbc12b0dea219c3dc885d0f8a20ac42d85c31be6371c3538b8d087a098c1cb8e330d621b3c95f91fb15b5140612486ed216a06e437a88650e7e218c39e885d0f8a145c771827107361ab4354850117d62eb44e183cb0c1e192c39bcadf0e67197c970464b91d62eb437a885d107a0bac87d8d9128ca0fac6d545018dea21743e2839b0d5a457c1318ee3107a20ac6f986a7087a2b541dcd5950c961caa124c14503721bb485a86f50a2e4b141dc8dfd021b04ac42d881710ba20f441581bb0b8637cc6e388bf0b8a10f4026852d0a221ac4124810d02721da4392806700d614fc46943b9828a06e41dc8b6316ba48cc59843b98dda42d40dc86f510ba20ac28083b91b8d14060a28dfc877306e40a286f510ce1ee4432873f10c61cf442e883d105637cc45f85c5009a0ee45a28501167e232c56289a307964b8485f8267223e198c25196448a031bd4b0b89a510ca1cfc431873d02b22b1c0c684a3217d0ee637a885d105606e46f9843d1d2e145a0dcd47b0dda42d40a28b4f0dea219c3dc885b0f9a218c39e885d0f8a17b470983b918f232ec4b48be9144633b4367837f23aa056488f81350dba0eec1f183e5049a06e440c879f0a021cdc85f82728773051428b86ed216a384c0958b4f0dea219c3dc885d105617b4353927b04de098c13483970b8a0ee48fd8af487731bd442d87cd257e4db44f48bb1126624c41dc83bb025e1ccc1938f788b8b10fc2e285d894ab2a1c4c08217155d145e28b88b98c5641b23d8c7b10afe58823d8ca61042e25ca28bc1450dda17b428b87b120da189430f90b514a241748ae81552c111ec6a3d90df0a2e17b445c862514aa1bd442e883d0f622b3c4e18bc914c61b3c89086ad0a751ec65c691d51dc61b4437a88670f72216c38e87b10266072c4f2918d1ccd29560a292c50dde217441e851721be22e43128a55159e2cea52ac1450a2e437c96286ef10ba20f445c8625159e26c452a91ab16b92b3e2e1853a9173437c28b86ed216a05142f686f510ce1ee4567915d02aa2fac56f89c3175a56e453141558dea219c3dc88630e7a217441e882b0d4e371c6f988bf04d22b9456b898b146622e456d826f087e0f2c88f8e09041a04cc0aa515d8dea219c3dc885d0f8a216c3688ee323e62e343d88133039628944f28f5913311ec602487cd06fe50ac4c08a9d0f624d125c6c6f510ba1f1441585c32b5e37ca567c6f510ce1ee48d9915d159e26c452a8b8d2b722d728d9cb31167e2b144d195b9148d45768ae91b324662d8a8d9d1ab2c6626d28aeca4b2c66296282ec6f510ba1f1482e50df828a2d3c28b86f510ba1f14a3d905d9f721a9c9378aba9f7349c45224ef19de204ac4f595d91f4b49fc6f94ef194a23b8c52d857f1735145e28b8e2f8c4a41b228bc1450a2e04ac7178ee32af938be1fa9039036a24fe2be8b468a2f3bc449f90fd0d9638bca6c90fb0a2d38be37a885d105638ba49fc1451c261bd442d8817127d3bc60a290fd0dea21744158b4f258a2d2c717c659264637cc131843d0a5a136436086c509b602e470e806d055650cc16641559c5e545418e81549c7b55d452a4e13a37a2d3a6fecb3b171a58cc5ae493f927e04cc2be8a109bdf412c82b849520cd370e5a78ee31762271c6fe8a669a9315bc2b18a069553196405990de92834c1caef493f930a299c5509123155124f61068de686bb0c54189835d05d1225e2be8a78828b0514448c6591b860f4e6ed8d49029e0d963629307273d05160a2861f1279) (ReplayFast.packedGroup 6 0x17e4236846b11d21c9a266cae10d4e2f9a231cb390ca22ad20aac01117961bbc43187a9031e099c06d83e50986219c3dc91b308c6055426689bd0c962722266c45d17961bbc432873f10c61cf442e87c5041a04cc1cf819104c6342cab68e65174642fc56a415597961bbc43187a902aa38ba261cbcb0dde219439f88630f5221743e28b4f17da271c5d88bcd177e04cc890820d08da0e7c6e181910d5a17e4131834300ea52421f2cbcb1466291c52f8a6514ce29741f286a708da171c53185f90bea193c317940504db250c24640db831e099c0088bcb0dde218c3d484c31272133413688d716aa26442bf862f01b62d6a4c8cb5716be192c5b1426d899a00445e586ef031e099c261893910c61ea4136823d20da3e6431791750426083450089f30c962872136c4cd00222f2c377818f04ce130c49c826d132228bc431873d145627dc8c089fa9457219c3dc885d0f8a372c1068f5916dd09b626684c3031e099c0088bcb127228bc37788670f72218c3d4826d1456171c52a8a4b936a192c4d54a2b936628ac4cd8ee3146f072c7ac426d8dde219c3dc885b102e218c3d4885d0f8a372c106845d146e29147ac8b7b08da056413688f8948b2b2c3258ad2946f2e3c7ac8ad0899b130c0c7826700222f2c49c84cd148a28dc5aa4a4590322e344f24a3796ba2d5c5af85c316c2484a266c01117961bbc42e818f04ce130c49c882b146e08f42664a3780222f2c37788670f72216c8648dd70e3a27163289224930f26cc5c68a2092732d3c82e88d7a3aa3b8c458c2631e69130e133818f00222f2c377885b1162130c5258a3723aa3b8c1bf8ddf04c604ac7978a86898700445e586ef10b6063c13388b1138a218c49c8a45047a41b47cc862f14fe130c46b8986948b24e40088bcb0dde216c13388b1138a171c5228a4d14ab11745054a45927200445e586ef10b6099c458818f138a171c43184c308ba282c52c8a2f8c5e036a505c85d0f8a216c719920e938b244c52b8a9f130626668ea85151dc524e60088bcb0dde216c1338a75116322c454b4267ac06099a46ccd0b29864f7c79748b1902e1f345458985157e2a8423683e71c61199e8928a8284cf099ca5144cd899a29547cc44cd9f4a15fc095857d194a3eec5054267831e00445e586ef10ba20ac1338ba10cce22c45d38bad175e2ea46f9846d087a4cac266946891632f2c3778ba114b6219c3dc885d107a20ac45896190b8e1c7446c89c317921944106920b266523666f9843d136e1c74106840506861944a3494950d4122c64e293cb1c11199e5e586ef10c61cf43d4885d105658647178df307ca199c5d78d211765199e5e586ef10c61ea439e885d105637cc43387b90afa118c6908bd888c72b844e295b917dd0f965348a5f0c962992133c18f0022099c231961907ca2ff45e58bff0dde21744158df3087a2fdc995946908da133670e85f11cd50f96b0c866707ca46ac4ea43e597961bbc42e88650e7e219c3dc8667107a20ac6e385c50afa274445f820d1c121014a9b83e507c6133478f466794ee58642e38a6f0aeb19b4999446397961bbc43187a92c32118c2ba86671ada171c37788630e7a1ea442e882b1be6348463188af8cda484a333cc7f246631da2bad61917961bbc431873d0afa24e42ba86671332460451246678dde218c39e87a910ba20ac6f98d21142515d65e586ef10ba15f4b0c88670f72219439f88630e7a1ea441e882b041a3824202953707ca0f8c2ba963110ce1ee443187a90c963d6458845759b8e37cc45f85c51a422bdc266c34905da211498084eb0ae9118e2318a871512364c546446397961bbc431846314f6130e39e87a90cba192c9708a3a88c758cc5604267831e00445e586ef10b6205c133846318aa318463e8c7926da11b46fd85410a7e10f42c18511265644348b2852c88c729e44ec8bcb0dde216c40b86ed041a42d46208c3b183e37ec236815911f210f4136c53f025614442964267831e00445e586ef10ce1ee4431873d2c32099c1368463041a2bd47ac8c4688c74fa4517426d90c61ea46308c7d18f2384c64042678dde219c3dc885b102e218c39e885d10562a2c5618985115e22c455f8aa1157629147ac9565223e1704908846d02b24ccc2e2826704da081429f86670985063e231865306da063c90182870c5e584418a418f80222f2c377885d105613340c7823d1de23e620c7c4cd08c60db432980110dda42d40c78ba114b62ad44db871d179644845cf8b970d5a236255ac71d16762cf459a85c311b347dc999418f8dda118c32990b5099a0db40088bcb11b229d40c78263264649cc5a5418f831e20645c689d4831f1bbc42e836d0ca6219439f88630f5220ac5a685c7156a0a6416680751c3a37740c789a49bbb2d748b48df2831f083470483b3031d2ad638e91f70bed29d65248b8d14e9236638e86ef10c61ea442e87c5169e3de47718e611cce11b48fb900e899b118c14183d9002252641b684cd0ca650a418a48c78ca60db438e83f5118e1a8246bca8d042e2ad2231c4631bfa0a1c0088bcb0dde216c40b88630f523eac46b8b9f0b8e0c2c5e08bb3167e29a45e789c908da484c70491210e1e3a9a46bc6ef10ba1f146ee88d706fe236475d845d1c65236651588191581235e17588d916c6235c33a4ddd850e1bbc42d90c910c6)) (q (ReplayFast.packedGroup 6 0x21744158dc71be6013421e883d117e124c293852f0a2204ac75d8387070a043414ec9d10afa25d214dc5c70ce20a720bbcc170afa29ba0aad4db0169036e05a80111796310406d8a890afa31a206dc0db18721bbc42e882b1b8e170c6f9804d087a244c24986ef10ba149c297851102564c241c38385021a260c2be8a0e821b1bbc432873f10b6205c0ac88f90a7e063410a842311a5036e62f8a9f2356281205ac0db00222f2c37788630e7a1ea4376810d016a2e9c5de8bbf2c32055456c918100de2f020aac6ed050e01bc1858bc0816b043406d801117961bbc43187a908d6055405a817705362ea4325846d07762eca14dc01117961bbc43187a901b60434376846b02aa02d40bb83490e7a118c23683bb021a055405a85c700222f2c37788630f521bb439e80db08d605dc1a4846308da17e4999867107ca21743e2824d053e4674337864b15ca23cc22e829a88c72b6c8c0806f179d0f9659a864b08da2cfc1ddc64f0c5e250c24690568693171c5e586ed050e01bc1858575179d05de0bb8b2f06922b5c3538bac8693171c5e586ef10c61ea414a846d0bf201a43d2885d0f8a4ccc3378671049a0a7c934919d0a2e23b44e18adf053610f49af84a9095603c4914815702e23cca14dd33308da1bbc42d881710ba1f14719915b0a7e383c38783490e750a565e486a715b505de2e38bcb0dde21744158295115e05da14ac43d26be37cc9028bc882ef20f44158bc902ee371a133c1b91be502d60aa86ed021a11ac06d801117961bbc431873d17622d3c05a826715c60a540378bf0852b1994970426791e2099a05ac8f117961bbc43187a910ba1f14415812f1b162fa414a80b506da01cc1318277073e47bc2ee42959c462fa20aac6ed021a11ac06d801117961bbc42e883d10562fb459e8baf02aa0a54570829b00de2fba14dc6ef10c61cf4399429591de099e22e8657050e540c7e892c70b9a574a0aacbed17ce13340aa8dc70b8606e20aacbe71be62fb2086c0db021a57340aa8b5518aa47547718b8d04c604ac7978c5082ab1bb400880db02aa0434ae68bcb0dde099c14a961900de171c431873d14aa2b248c08b6e852b2f2c377885d0f8a2c2c5a786a723aa44dc4588c9a84cf118c64f410d81b600445e586ef10b60434133829507ca0a6c13385c71796484c5b085c717961bbc42d920f0a22454c771429b8b8e2d5c2898a0b08ba317214ac6ef10ba20ac69d814d0c0614b421e8df318ee31742e388ae821b036c376810d00de043423583bb052a171c0aa801117961bbc14d933314aa218c3d4864b21710a6e2e38bcb0dde218c52a873d0f522dec8c08a44821b11ac1dd82950b8e055406d801117961bbc42d88630f5221743e2851508da4ccc2fc866f0ce201a414d810d0e4e2d2a086c6ef10b6205c42e883d105637cc45f85c5171a04344d2844111f2056410282152679145642e87c50a262bac5bb4513971a2d12235d5cd01b50a561dd80db00222f2c37786ed08d6130c03784c30dde21743e2829523e622c489b429590b6432414a44c38dde216c28a84c3171a2d32261c913144226645c5446b90ba20ac69d814d0c0614b421e8df318710eee0aa80db00222f2c37786ed2b9a2d3c8ea8ee3072e098c09584c3077601bc61d43bb86fe3cbc42d87cd10c61cf45118cbb164a18fc676815925c211ac1dd44c39e5e33a20aac1550986036a231c91316da27dc2318c888987526cb0c415581b600445e586ef10ba20ac376815504ce5734261836d00de144c2e388af11aa3172289cbcb0dde216c1f2c91307ca2d7a261c01117961bbc06d815504ce573443187a913220dfc33a8ebb0986192c2898c6c8987130c631467580222f2c37788630f52036c0aa82672b9a264442d891307cb279c4cc8c5e84cf2f2c377885b102e1f344f4936d18c231f42368e310a7e1504355870f2425055606d801117961bbc42e882b0dda099c0aa83e506da01bc33a85c7113215d45bb88d5a7de371a44cc85d0f8a216c393d13726e6483a33ac6ed00de261c376806f05d62f2c33a427384e643c233ac9130d161bbc28a846311aa19d228acb79171a32e21f2c01117961bbc42e88630f52216c3e680db04ce055417587c507ca1454525837f23e650ac131830b113219d228ac3e50022036c13381550b8e2f2c37788630f521bb4261851508da4ccc0ac85f908d6526c31f45158b8e2dec5c68a0b08ba32f2261c2332b4a3d02235cf3d280a509c014848c87cb00445e586ef10ba036c0aa88670f721f141f295b113650f961f2801112262f2c377885b01b6099c0aa90c908c60a5614a8b8e88c721743e2885b23e6145489b43e580222f2c377885d01b6055443387b90f8a56c45bc426781b600445e586ef10ce1ee442e87c502aa063ead88b4e82ab05346ed40db80222f2c37788630f5221743e2818f04ce036c1f284c302aa2e9c59889b915ae2ebc5d481330d4e192c1cf8bad1766098c1f4c45d0c5e51720aac01104ce063c06d8bcb0dde218c3d483e502aa2ccc5da89bb11ce2ef447183e882ab0044133818f01b62f2c37788630f520f94261815508c618bc83644638afe118c4e1898b0d4e268a231cbcb0dde217443387b910ca1cfc43187a90f8a0834704840506860c742319497026644841cf860f0322062c356826300ea07e41668299099a) (q (ReplayFast.packedGroup 6 0x43241a4818d028a231c6098f0d181d0d26008856f2c320d2419786d10de2219c3dc893c869300442b381b919c629ba197c10f08a20a46008856f2c32338c008856717ed091e008856d0ade159c0dc832f0da21bc443387b9048e24f454a424799c630620c6c29108ae1b62087c1b90022091c0c6401b8da21bc442e87c5226e5234024885b0f9a0dfca15883d0b8622fc6cb8269021e4c24a4b857d084e1cc400d85190f0e158c221418d8da21bc442e882b031a536c4d4856313560f3c9498386831b1b44378885d10560dfc4ad812b1a2614bc21e8df308ba0632149c97b0ac625e20c6c7c50dda06342b194db13e9091e008856f0ace06e436886ed0de221743e282472526438c5b28dcb1521091e36886f110ba1f144158205079e344c21e812b1be644dca6d8b6a840b1b44378885d0f8a06346cb843d0a5e04ac89b82048373573414983490371043e02486f110ba20f42e188bf1b2e09a4984810f084e245c6bd41b98da21bc443387b910b6432442e87c50dda56c443f81b91362091cb0389b483731bc442e883d03710e1636886f110ba20ac1c289af195e15a428d89a90a4e115c1c3c43d1be626c21c2c6d10de221743e2882b226e04ac2978d1313de3e9422b93428373170c6cb81b921a90d26a4d80110ade1bb414f936b21690a7e2b686d10de221743e2882b053e146c6898527025610f489b8df3170d0a7e2b685670da21bc442e87c5105632bc658913702563e92149c29f134e0dfc368949b0526279214fc0110ada15bc2b386ed0da20d2414f83850de21b4442d90c921c6315ca668d42870b4dac0374349802215bc37690b526d60cbe008856d17f50a7e62d8db7189d0a4e378885d0b86365c957930884fb052c09e8cf6848f01bc31689690896115c9ea82932ba101fe21e812b1a45004603f8011174104361e7843d1be65932008c01125261bd442e882b079e10f46f9918e80ff091c0a2827d00fe043436886ef10b6432414f430b957e24f4514429f988e3c34620429b884622e213ec07f0da21bbc42e87c5105600444f4827d1516372c5a7814518fa0f3c21e8e872c0631e2086c29b0da21bbc42d90c9021a1c749ab85b6821b01fc14d810d00224504123429b80fe091c0a286d10dde2174008829b05160fa214dcc7d105631e498a8e8684fb091c03f814518fa180c69f8273a69e31e2123c6d100fe1bbc42e87c50022055e8968b4e821b27ac8cf407f80fe4a4c00840b596b647d457f407f816a0514008807f2186217441583cf087a37cc865866d187101fe0a2801100fe31dc9288c6681b717bc04040b580221b44377885d0f8a01fc8968b4a80ff1b44377885d10564c546f94025865e0ada008c0b501b600945d0802502ae59340ab807f021a009405a801117961bbc42e882b1b8e37cc131843d048e149c3628267874e099629387090faa47442db424797961bbc42e882b1b8e219c3dc88630e7a20f4b0e824715ba1ec48c0840505da211425f933b17c5091e1ec82eb17961bbc42e882b1be610f46e3804d04c6124c43387b910ca1cfc41e88630f620eb432c8405080604ac1a1831d0c421eac16b865d108a391c25f8191267627220abc07f25f202d203fc10d004a02d4249801117961bbc43387b910ca1cfc43187a910ba1f14123807f1676298c47689c317922f9c1068e090266183c14f840503220e7c0c5831d007e055c9aa407f848e043401280b5092600445e586ef10ce1ee442e882b1b8e37cc026843d0a4e14bc836851f02a2536c31d805100ae46cc73b8ed50d4e353478b807e848f043401280b500222f2c37788630e7a2e74123851720da2cf4562863b23022cfa123c0111796099437741558b86099a086cb93004b02d406d8025016a4be40aa8247021a498c5c68b40848f05540868025016a31e41238b0108a634fcb12424798c227a41ee827282ab043401280b500222f2c377815525f2130c22985c71416088e5a4857b168d080660d8df30a2610f469f4155804a02d40aa84531a7e063e5a78397187505560868025016a00445e586ef10ce1ee442e87c507ba4f5c0c783dd04f90436012936b0169009605a802501b718d48364025816a00445e580db2c5e009408695d50dde21744158df3087a371c026883d117e218c3d4829f0536124c432873f0a5e05c40958d9302aa08042be89e082ab25dc546815904450436540857d18b100960aa8011016a036cb178bcb02ee043437788630e7a05c4123857d141a05c40ac820d11f23c8c0e781c52a4e56cc75480251e39091e52089812302056455e82238c763d3a10ac57d13a1082e31d928e840b293c2be8b72831b2ddc54e8dcb1405055600880b501b658bc0aa8bcb0dde219439f83d9050637ac0b78205042a082c54389e502b2582c14183d9072a231c1118f2718f604ac1198f41048e0632105c28307b2124c5e586ef10ba20f44158dc71be622fc21e804d0616082c4bb857f13c5082e37788630f520a7c14d88650e7e216c40b834919aa08060ac88f9031a080410593548693199c542430b918e364c60142159502317410a857f18b508564638d9318c5081614183d917961bbc43187a9053605dc14f810d13aa37ac0b786ef10ca1cfc0ac849304463c9c09588f9031a08341028215007e22a49aa410d9796043214fc5c70cde11cc2fa410d8dde) (ReplayFast.packedGroup 6 0x6e008801b048e02d41018011075a006a1dacd1522ca4caa0a0c22902810eb61d686d1029214bc21e8d970372118a1d6c2470da21bc442d90c902920eb21c3c8bf26ba211419287ac8407006c05a86d1002205241c385290a5e1af421e8d9708ba080c1da870907b6570c22843b5829214bc22e86d1087a365c29486bd1a2e06e42284387a946006c6c680108403195494b84552ad2136ca169279096d006e00d810f8616004200dc0b5002208041c383b5021e006c71e86d10de221743e291370256118e69396190ac6575a00dc011016a08041c383b5021e05d400d83e4821f1b4437888630e7a050c087844b0a5e586421e85631b2e32f43998b10876b1b44378885d0f8a05d423183b51a4e04ac89b8a5088c71b44378885b2192050c1d6c52f087a365c22983ac870f0e1c10080b52c661b44378885b219232f498f8cca88a358ccaee8abc8897050cacb43878022080436880b50de221743e285c324a60e1c21e852f028658cc1f444278a5e050c0479639096e563ca16950087d355fc52c43e5927e2922100c0b504021c7436886f110ce1ee442d90c913890e1e89b93731d81080610080b5002205d41c383b507ca58ac36886f110ba1f1489b83e9155e072c8cf43e98afe169a1f2c175076a2e3452843bbab8e29321dac6d10de2216c86483ad003629421d6c3ad196215a464343ad8ac649b464a43878c7650d2100c6d100221bb40a183870cd608042b1852f24aa306a100c0b50022426c36886f110ba20ac10083ad0da21bc442d90c924da30ba1d6cb8d04450e1e97b8010870b034406b837a8693530ca4e85d3122902d600880b506171954a61845d122a4b1c2e9424782923442108d42d096d02d610880b50022052429786d1048d0a4e31d83b4850314a4a1f81a0842302d410842738b86176495786b084231b44108812b0a5e091e21e8d972ba9084636886f110ba1f1489b9578840705246ed40b58022558405a419d8e12386a05ac0b5002206740dcc3db1b7e38fa0cec011016a050c0879597048e06742b19618833b1b440a1810f0dde2174431882b0f8a1ea489d909b0a5e586421e8df3125e2d7463d8c671ada0dfc1cc8c7704c6174c1558e2705ae4ab2087c229033a357cabd81e2816b1b4400880b52176043c6e6415799260ea205ac011016a050c0ab845d1e5e0a04131962682af050c22e8f2f0502098c8ea9142816b1b44377885d107a1f14415815718e2170c6f98dc7087a098c83f83b90169055e0ab94d9108d055e3688b8d2646365c131843d0af641fc5ac410fa4ea10f44158df30cfa498a008c011021e055c4e385670ade2f345df83cf090236dc21e8bed1bf62fa20abc2730a621b4408781b913d21bc443387b910b6432442e87c5112622540088157130a0a4c2d08de7230635cc9a88203042213c418f857d0b250a4e50d856919c627e20abd5cd02ad09ce368810f037227a4378885b2192281c98f8a1083730a4c0dc80110ade043c36882730de2219c3dc830b127a2a5a185c3cf087a1b4437888670f7212046db830b1bf624f455d4273821e315424083cf18fa36dc13942938372043c368851b2b9a14a4148cb4f02563b9a0dcc0110ade159c08786d118c2322c0b886f110ba219c3e287b9037224f455042158afa32aa0dcd5cd169e44dc095817b0a5e23442598f3c821f043c9498290821f043c0dc89c305220a4c28d95cd1a26149c10a89a28523043c0dc8291052725cc2be89be852306e40878011137a157c4e0856326d626ea0dcc1b90022043c148929305250a460dc80110ade043c14882938ace099e52f857d178906e6008810f0ace15bc2b681b905264a4c1334293978e36dc5dc41b98022043c2b781b905230f3c21e946b19c62eea0dcc5670ade15b40dc8267a6d62ed210ac12b087a43da0dccbdd178e2ee424083cf269e2f7a0c6d1f304c654b2087c011021e063410a929304ce580c0dc42678da21bc442e87c508ae149c687811d0a3a0a4ca6183ac842b063408780110c060e149b59293037306e4102d48d04c656020dcc9ab0ac626a20c6c10f0da21bc442e882b031a146c293843d1be627520c6c10f00220a4410a8011021e0a440dc86d1031a1bc442d90c910ba20ac8ab845304ca1af468b820504c6371c2e44205a2ae1b14229826683731b44378885d0f8a08142b18293037225e2149cd27025644dc4b84291821e0044ae6838526d60a448e78a028523006c4d2410f85224a4c00895f30022043c2b3856d05220a4c19786d10de2219c3dc885d0f8a343c22b812b0a4e44dc360811d0a3a347c9b58349070e0eec106857d1eb232b21ddc8a5075b437446c4387961a15f451d4349949e2decadc8aca865f4a4c60c429fabd22a6a149c291002215bc2b382931b6e2fd2149c6d1189a343c0958c590de221743e2913716ae57342be8a80852300442b7829119c65862148c011052257342b3817685231b4414886f110b6432442e87c5105600442b78293079e344c21e812b1be644dc5b58481230619b45c54293802215bc2b3810f0dda0a4c5818b6509fe321a149c0110526159c9b5820485270a7c008424796ae2bf497d8c5c842b0a4c0dcc6ed0afa320c2b189fe821f06e408782148373043c0dc8974831b06342bf95e6831b25fc2af897a821f091c008856f021e1b4419786f110b6)))) (q (q (ReplayFast.packedGroup 6 0xa0c4ea887d2ade160ca9d487d9be63a1c5144857a7960ebc7e0880588da1f362b290528f431ccc0ab87091a711cce140873190f60fd439842818a26055c38587370502531485a42818502055c1d2887b0a261cdc15586a48bb310b4a958f4d27890aae00889208503055c38585130e6e0f6c382870910f617641558281071a198e6b783aa871b1c243d0428180224e1c1fa87331a260eac140838d02de198c44d93308e670f64384870b075a135a155c0a1085a1ccc15587a1a20616fa399c0a12ca10aae71f95df0b7e0aaca0182cc8bb3055c3ea8513079e055c385887b0e6e00449c383d907ea0f6c2f888050bb11c9e29e852c8d4b14f429446938cfe1cca289c1570a261c2c994828904f20e94add451382ae144c1d5870b26524cc2289c7cd0f42055c43d83f507b20f6c3858149029e08f4a1388470d2652ec28986a526be1c9a352c3f50d49211e93c8091100a135c06a8ec48d271a4c7e04805a4f2136a3e6c7a110f6055c1fa870911b21d8c3d8c0110cfe1eb69c383a28f43055c38493590f4221ec0ab83f507b605242549427207208f41fa81b5270e0ebc7e090f11c8241b4165857f27122eaa3d0c87b02ae1c249ac87a08d4b1764247848d01be035401a86a48f4300441d087052992053c09f89211f8d1e1e8368f9d02fe3cf239dc67f207d1cde38c935882fb037c1fc415782fa055c69f817c8dd7034c06a86868d630ccc1bd43afa7162fda1d1c63f10ad009616a802505a105f60be814924810e2ead3869a86cb28c4516940b144d0a0e8f19038841f083c1068c7482fb0d941c582790512528c1d480d924820a0c43d83a302fa023411c8ce30e6d0ea6860888c82fb0fd4358809f0136034406b8db9047205f468a8fc110fa0dec1d443a3a9460d94920838b051209e443d862b0c7a0b241d18ce302e21bac1d78e410e764304008889a8e77223406c87378b3e16e21d7d5b3075e58dc0688238875f149c35e92ef096d0ea6809902d05de3b7a1d3c0111559084e50f821313d90e2e1b29311074d0d961c583af010603441b2827907511cce2e3903e87170e2c43d80d1047236e472088828e6319fc008938719e240fa393c473210e3a1424e907c86cb0d941d346b1a906577a1c5c6b1074e37ac362838b260e592236cc0df1b011ac613c82890753520c1d446a586f65212349c23d284e390233ec491096d19d66789072858f0b1c040467183f63dba335c41925b6476a23fc5990cd50b1e33f85ef058e0b1423f466f8c7a396a335d3a720d505f673d8f9d02fa3cf2333c5c719e62ba2331d4491e61188633f86208c8f3cdc81b83b31fcd18862e390748c1f10ac88245d98c1e176424c84a320f5183e83c8e7d093a41da301c19f1c3917e67a58d851ca1055e4ab814d02ad177617282608bb339fc24a8e828ba7594c050842d075114fe239853e8a33146473145c9993212a625486a48b8f328465143a9a73e0ea2254c9ef0951169e7f481811e51164ea73935501ca3b4a2bac5f11d1114fe8298f031ced14667f1849d1fcd145e07391b08a2b407c80e84991cd1144eae2897889ff034c11d44f1867e0fea266c7a11b8d1306076822088df13e4a7e4469898211a424a846e8987419c73d84a320950ebe6cd8091029e0eba0abc44d02ad12a6254856b0aba2822254ca1f0aca32da240d06920b61904803447388e639d424d8e7088e7127c77e4455a61e11521d4d5df075111ae0ac8be488c718fc83a4455996a163477744518b3a109e06f83fa87d3028426a43cb8c6a58021dac8ff0ace220a1a6ccf726f637e214ac9351112158c443405980b23cba148d3470b710166a61845d0caa4f4426d805900da527405e80d5278a446a146d189243651a2133c52723123f649b742658ade158c5014247811e0a320dcc82b107a37cc972935c825f1b2c32f8646821f114c132410d9aca3f1c9d440b5908a4c0421284eb1009006e039845b1d2e4e5412891992811004600d80b52c760044ab08247002206e405a801b048e00441148b4f293e04ba05ac10f048e006c00880b52ace0524297843d037259346938bb70e6e099a05ac01b002202d48b9885d105644f408640b5816a006cb2680110036091c05a8bc90d9e1bc443387b910c61cf447688eb175a16840ba81bb21364dac2258beb17762b7c7ac83cb25c242fc1a5866301ea0a4439d40b5816a0f3c21e946a816b006c14a80b510ba20ac6f9843d048e0044213852f02860ed45db8517172e0fa42b1834c875b45942df42958d96006c12386f11b2e218c21e85270d7a099432c8d1728fe2e8a146cd03096e1964315828c852307bc42a424780362e642bd8b9a831f098c93d40b58de21b3c14a92c4803702d4008824700362d3c36886f110ba1f148f9826306fe256c0958f2f016b006c05a891b002102d600d80b5031d05063538b4e816b006cb17801b0da2004405a86f110ba219c3e287b92b624e3c5a740b5802244f400d86d10022318405a8c73045205041488d54816b157c00d80b519021b44377885d0f8a004497b938f18aa2d3c28286930686477a05ac011227a006c0088c612136006c0088c730abe050c9c7836125822d3a00dc01b2526004400d80b52ace1b44378885d0f8a146c29483cf025610f489b8d971c79092604f809b0625080e2e182491b2d02d600d913d0021) (q (ReplayFast.packedGroup 6 0x4a7c1c643a587ae089c20f427d8d8209f429642e9a586353c174803110410e8630f9452871b344c9db851b1d6e4e640a8438b8b3241ac82990651cee127464242c786d217ba145c10106290a2627e8d1885030ebca66846d279509e6122945f1c3d098638681e904521c8a0abc837018505160a286c6829f135c3ec85be828b098486040c3a1fe030a09fc12b00b1043e44685b6818b03142b6855f132503164cb8567161d005600a929102ae0e2400a82b1021e031437283c910f652d400a838910f61b9415883c923fa493c0b4814f2b79043e43d8015018a1b940ab838905620f2492781451a1a248429040c5802a4a440ab8d5b028a031445b8e3e818b055c00a86e707120ac48fe93b12abe00ac352401584f2055c1c4810f002a1d8c28d813f0e0e1c249839329191900560ab8279021e1b8c1c480c5027e05249d882a90716005415e86fc84f3043c0ab86e322b21c2c9948280841758a42bf857b1555043eae6810f028a082c144892102ae0a2c00a82790f410a2e0a7813f02ae1ba4b01865107121c141c587d5005a11c2144cd1304170b1c0a4828b0512055c765810f0416194443d838d0e3a14f42ec84da871b05240a28377895211fa163c10f111e055c1459159021e0ed413c9603266a175438283891e8a56fa145c1571d96043c10586510712343400a813f029e1c2438283a50d6a0a2c1638377055a19441c686511c224c747cf43778ca20b341bb8cc71f3e4eec26d42c7855217da145c149029e211a087c1570712043c374956719c6146cb01828b058e053cb018389002a2244ad5428bac060e243d6410f8516043c13c814f0292051443d83a107521c1c44c8aac8753114c26c83a888c7390c38643a1ac060514678867f08c5043e0ab8015051605141d0810f15590e860ab9603029e05240a295ab05522484349428b82ae3b2c686828b04c60514678887b074210f461f85df105220ac864884d0e223124266857319a2335c637918116390e961c4814919ea04fc1d293b111b22246154838a8743456438583a08e4f0aec3938090911b4ddc25d482f81a20242238c47102ad0a061c491591a1a1c1413c828b05120a021dac2bd07691eb668682791125177e2ef8d950b8233ba0a2c89102890a5601b9193022e15520d2c4db00ae02f426980d522dd0516b018144833700fca684145828a055c1c4829510f6066c0d2802d005e03642ea95e31bf106960d2813f029e356c3748651071221ec2388035089a0e2c9958015017a45fc15e872786120f22238c6e9071221ec01b8c8d05521c2472283c8834b4cd48ac8d0d0e0a11c4997419b852a19440ab887b1ab6082c0cd87271ab60e2443d89ef0292343429486a50d6e54840d282bb296a0f220cdc29502ae356c328887b03361c9e38e8dd31c7e174cabb419b852a055c6ad820b076221ec0cd823d0e4e027400e802b01360344048816d07551c9e6ad865107121a940a7813f108e1a4c15493b10d6a09e42fbd1ad0bb90e2e0a7813f1135066e0ab8d5b052a052468682630d96066c377885d105622a20cdc1491a1a456438493351ab621ec99781650ca20e2c7088f9f047e13dc0cd82c912dd174e1bb87ac8a7b02f407e87ac8a27493c04043b585724f6a1a0c34119f50eae2cc882e871b1c2435082c11a090a560a2815707120a5437683ab071a0b1e13c83b5005e02842ea82c71bf10ed628d8529074a09e409f86e907120f3c2e982c71acd0e3628d8529029e0e2443d80150e0a37e429384310baa0aa445295ab059e12cc1664295875622341da8295051209e486089410a510a56446887b0756055c37683891a1a053c09f8513071a0a54a5a816d2a16455a289c2a9114a4ec4ad582cd059e1adc90f438d8dda055c44683ab1a1a053c00a870910f6144c393863f13de56ac1c682ad05aa0dec9a385b68757055c6ad888d071221ec0a483ab04c6559c2978529087a1adc29e94b507920a6445586cb0bc220a444a879d0b8217dc4598d270afa171c2b189468da7502ca0b86d2914b4f2495b947304c122360a28157114a21ec1318d5b1119224ea2d852d08621752446c6cb0dde223443195d50e7a224a454c8ab1aa22252449cc39112630f2452c1571ab61bb4a518015021e326244dc7050e161f542ea80370d8e149426c48998b6e4d1cabb42818a7a01b4a2d912705011f562268e0d0fa92256456857d12b1224e33292e115e12236377932310ba20ac6a88c4091134ba46f442118422134a441c011270d21fe7c68d1690fb533c5fd4857a6423192398c3f5211d083e1078731042e2ada3d6ce1116511e8628d93072bbe344a398c9ed041e2a3a393c4492bbd1a6e27e859e8bb317647cf84d701f65852349d5df089a144a109c21313110f6e2948d130d6e4cfa1ecc0550a590e9e6ce869a8743136439342819ace0eaa0abc281105a055c384828107420f641ed959c874321ec0ab83db074d0aae02a809085030aac229828085570a040ab8709205e1cc443d83a105561c9a1d0c87b0502055c1ec83a1074a0aac315887b029e04fcb1a8513829e4972140c87b07ea0a0428994cd0d25198e613848e8a27144c1458157074a0a04384887b0cc61cce69b85288cc719fc00883f50f59144e33185130e660a043d080c510f6055c44e935f087a0fd43848149071a1bec0b886c910ae) (ReplayFast.packedGroup 6 0x92c70e9493104d092e7f49025063639dc16680ef06a20bac48890a9209903a61f883d703760ff438f83751a02557481280e101d239dc70e94931daa3f2c932881d232e0c6480440e989ba409438f868b07fa03a48049163232d03a6077806503760ec404b87c1063250f47f487bd0f76385492387d71e7211dc0f98ed503aa3db2073c5f52412326203dd15109520ff41d8807b1c3a3b541d583f128f23e6407384ff0bda1b9c15884131fd203a41758369204a0c6c2f740e987fa0ec41719009049649a43df80e91fea409227fc4a928f232641ba8d7d11290eae25485f519320dd41d5407ba2a212a403d8c990e3e0dd41d583f109fe352c44a44ff8952441c247838a875740e406384ff220e5434835870f0d1241ba03dc6e7082617d41f88ead05623fa473b83fd07621dc493491c50f7e1d143f78f9900f63c1c446955f1a12054402b83aa8fdf4d8411d80fb204a03a476a46938b3219fc2e38c8520e516260488f8f2bed11862cc8e3b260a39e47cd8f6f05b23c2216ec58905b909fe13f84610a4d173ea1887ee8b131624349427f8cae173c13f85e888c31b0423090c091ab1ba446a48d98b16113a46bc6e723c91a1637191188bcb50b49af84d28b97193c31693f12a0a250c86343a18742173c8be444f8daa485ca0a920c8743113ca58860c86c7235c94f427b8c3e172c8aa82b111ca13ec13d83630d0909ee15885cb0dce187c8aa8ea52746239427d83a104f610ac2f2944f082d1be628e95812912245230dc6e30c361be43838f2b1d6a1c042e582b11c5a4e8c215827a8fdf557c0f140d98dce1fba06bd36701b2035c2cd89ac91af146c8a38d6289ab442426a40299d6e00a246ac39127b1234e9d0912702d9231e37384130562147445290c1006e2234294441f8e0e1c2c20f48c399f2104c1cb48b9846e554a45bc0b7193922ce37188b18d821b14adf48af8c7a5082456c51d272e117c0a5852e87b74914373841305620f6c4528527111a4ec401b842b1ff922a631582b10dce007c043845927620b44362922a911b0e4408b888c914b007ca3386c52761226e9da93929133493474346b18dd61ac244ac6511126384470b48938ca203848848f9e9123389c293488f8c56531a446c2b123f9211e02e8296908b15fc2bd855f15311fbe8fe811727611f9e1c794ca8cfb035433e47a18fce4fea241c0b900d9004e0b3932d1d165074a3793ad0906004a3b4cce3253d0ace15993b08e5f0ac49c994b522d519ae16582c900e517d615886e72a964dfc0b645efa21e0d42278c2bd25861cba20dc65f0371104e018838f05524ec21cbd5ff24b90d4e8ab95851a4d091e00a8ce308a6455c6939589048e560a119d33725f907962ba84d2834f0044006c015001904be70c935c801b45cc42e8233025e10f44158df301b6003432c80bb07ae1b2c0f281e7034e0d4c209807304c636620f2c12b03c908ce06d800d22e621744158d55025604bc21e8df303cb196405d8b4f2b463aca097c0db1d2e003606d83d7001a089c115812f0ca21c7c67a90d92352149c2298091018104be1fe917310ba211409787a0801b003433580da816302c4048400d801a45cc21e885d105637cc422400d879e003406d83d703ca1c7c98d41e5a2e62174006884501b60f5c0978af70cbe106a006c0db07ae0034062c1e3024e14a2006c6cb0bea0314377885d105621146f9843d01b60794119932304c634d4ab5814b027a13c48cb8397001a586ca9986c6872f149c71390c08467109c06d83d7275e08cc38f8cf506ea17ba119c5f50d960314377884707fa37ec36580c50dde21744158233072d17d606d83d705db050c3b481e2846701342e08bcb10c61cf43d4885d108a223432e8f4104663484a8382ed0bea0c6407b93fb06a247a43f7488d90ba2bdca458b50908f21745a6948b15e521165a7948b15e90bb641e948b05da4c045a74671908a19c478c484583e607dc79d4821a2624e5220dc85d105637cc21e88630e7a20f49ae8691097e0d0c269870708351f56359870c872f371c1cb8b4e8f5b523c8b347aba10217cc7f940db81b60042352c4530b6e149c29785bf23a2459426a41c58cb606e206dc6cb038a365c21e86a507aa45cc431865928fe036c105836f87aa1c84868852681b745cc42e882b038a371c13186a507aa196441e88630e3e0dbc39787ab05ae196c42284bf01b633d20e2c01519862d3c53c86a507aa45cc42e87c50e4215f45eb9137038a0d4c86747118e42433a352c01507fa1c44352857d025e2c643d0d17310ba20ac6e385c310c61cf441e8af7158e197c950946504d24c9c347412fa2e6217441586a7169e170c6e3812f16a11a9600a86a48e230054388426788a6099a388c7110d4a1e842bf8aee8f431a9c89947118ca21c4432d8e168e2319448b9885d0f8a43bc0dc8583169e443435382351f711abe357857b0afa28fa357cb150afe28f2352ca350d4e2922349c58b1531031606286a7195d182e27c859a8a4700cc291451d8a3a4c1a044c0890c1517de88b808106621afc91e86b307f64d2c1e6400da6960032094d3350251177e67186ae8bb30054461456d80ae564a08ac049022914f607a92c88a43109449644cd80ae237223fc2bd23690abe2c182ae88e3373c74043b5a95e11d2082c31f26d1022e04581048753))) (q (ReplayFast.packedGroup 6 0x1a820d5c26b03550c4639080dc85b313d42de42c185820c4455b42c1802a2e2428d8527087a344c095929319ba44ec1608be505b20c8e87a8830862314744b3851b28ce0c8c01b80151a2604ac0dd8151062220c43db835317ca4deca654353802a44dc5c443118a360c42191cd130276146c50f82c117ca00545c4813d156e372c3e487a306234a4c293843d19ba0b666f98ce48583344c67182c1111a148a160c0151712146c293843d1a2604ac9498cdd28ce14744b3815119ca0b0459191cb05b2565467382d70cbe469a160c26b05810b661b691cb00e50b0691a8ce4857b152c2a290fe857318046ce42ad89be201a152c7cb09890a26020807d27c203b47c5424b8dd6090211bc9c107ce278a0f4cf3f1db1056e6ae9605091d04a6aa081e8821f123c24680d529d500a6014848c80c7231c06c89ef00c63fa4087906d0762387416582c91daa40947e580878636021a087c3ab0a4e4d7c1c540d980c603641bb80630dc6104c37188a5115a03a675b815126f6573a06cc377116614a2031c06313de41b416182c105620aa403d88ad13de08f47cc954701b23adc24689ef20a608f47cc859920d6321465489df08da306206ccf99204a39dc783815b28620f047b6938905b1018e031914d06ed018e06c82b10b9252dc15482b105820af4039806301d2196426d805724b903a62e486e308be1494074815080c70af416182a9021e120c031410f8552117cadd40d985621724a5b80d90552430422f82b10c7e1b8c362951d05863a2434940d9855222b406c40e9872244a206cc2ad05520b8c158863f0dc60b04161807b205212342ea867f0d8e4dec22f951900ae199c28a926104160d2c357407b8df201ea031c06300d9021ea2f8f2080f701ec04380e8818b495c1cf408780f60314a5f80d9010e0d4a06cc0c500f60ac4a5f80d90e4216fc266810f08fe1a9206cc5290a5e1adc28f84590826496a062c07b018a021c094847d05624dec06c8126825301ec0628129057e03a2094c07b27ca04a411b807b018a19bc1d5921f059e098c093812b11861b242cc82e90de20f6c8384129846e01ec062866f0756487c1678263024e557c9f6808702a2046c3648599155a1bc40949070846f01ec0628127010e0aa48608237077a0f0c36383972a5d08de1548087072e031c351841705760b0c75b950d220e08dc156825727ca1244343824a824f021cadd82a901df0eac29440c580f6031437382b1111e18ac209836905a222a414b40c580f60314074c3ab22ad031607480c505820aa403d82a506e60da490e8453279903a6062807b07fa03a4203840b1c2a03bc14440e9818a0da412b82b905820dd403d866f09260d5c26e80e881df078c09393f481d30d0c2cc82e9207a39ec838900d1f9a3c2c0fe930508aa025c191804929ce061c7fc40c580f619bc06282d30c760b3413180e907e20f8424983ab0a5204acaaf831101de0ec42cc8365273a1b2c37883dba2562dd2077d55f07de08ac0ed80e10b32137433880ef274e32a49088fac81df39e47f590271dae0c6c07780931de50c4613183108253434c09443ab8d6e22c2188c3e1155a1b2c378885d10563be4094cca9025235449a141298f5a3eb2062c2a900f603141528129018a03a403d841f07860ef418843658b324e9c71c8364862354bc36385250421031607481291c2a0c441eb80c486230ff4144d1af08c104a607483c3077a0aa403d828902510ba633f8599274e19d2144c289054b052c1cb4289a20e4bbc144952f0d8d0a2629284b6825303a420483c3077a0aa41f8807b02520aa4294851f116e4302094d1070fb24bbc094847f097504a609482d5284612e2094ce15057a39248d790c1025103a606380e9271a57941e3415b9e7239dc1d888d11e0e35dc084815a84974f1482b90711e7a3b2429c8c1e846f133474f40e980f608dc1ea80e92a160ab420b80c704960a2415281db05d20c42152d10709750a26074951084970af42948e9f03b6441c3ec4237818e03a4a8582a90a52459420b8237027a052c01b844909b508de15691070fb25282074c0c702da048c35193f480f701ec39085bf04960ac4074807b046e102c9ad82a5220602447c7801f05110a96074840b04961b9c20982b100f60b3415284090e210a96205823726b60a5ca23801f00ba0a260b68ef4849701ecaa9807b01d208dc8a8840b04964d6c204863f0e4233d2125c07b046e092c881809100aa14ba125c2a901d201ec204840b0e424544125828909e2546a144c0e907e201ec390840b046e454411784090552224c125d0cf054903a603d87210b7e17d403d95db01d2440c048801f02da3932074c07b0e42216420c915105120dd4208863f207a092c1ab84dd01d246bc0fa8f7085131c8442c95db082e0a241e382cd02da0d46018801f052d0a2615482ad01c20a2470b82a58c7e0b5414b94232aa1092e1e382d110d205b2074ce7b00ca419c0788257057240347e680970646537c01f923b29a2539c82b80e7a6be130a03dd15107fa12a403d81bb07ae039c0748c990bda1b9c158841304960a9470e81e9029602441ed83730592209a152cf9906a23fa473b82a501da0da495c83572012137472f435183da07ac79c94311ed90a961eb83b10b9e1ff2125cfe907e20ff41d8840b204a0c6c15292690f7e) (q (ReplayFast.packedGroup 6 0x47c071874b0eee0c0ca7b8fde860703542ce85bf0e4245c215cc0cb1fc20354215848904a312b47f640cb9fd2002473181bf1d7203ec7c381891fce16cc07e8fdb023e0fec21e825105121d2c3a787770f2629841568fef1fca10cc33a80cb09820ff41ff8fdf26ca3f742f883030c0212f20dfc0091cc63fa408f8fe705723f840df81750b4e061c7128ef71fc61534aaf41bf81a2035406981bf1f0e367c7ed80091cc60fec6b582eb05e60bbc7de89111fad0ae606880d501a606fc7c38d9f1fb6002473183fb057235ac17582f305de3ef47eb806106ca178c7f6437389be3f9215cc0d101aa047c06981bf1f0e367c0048e631fd23f9c6dd81750b4e061c77b955f022e153c2a68547106e23842768fe2837f0024731803b1fd20feca768747248e1312004c0f901fe3ae47c38009037607240df85f91ded002607c8eb91fce0dcc7f080091fc63fa407f8f870b6604047ed811f07f6038c7d387570eb61ddc3c98509277a032c7f789491fda05fc25882b90a9a3ca21b9c0091fc6047c06a8dbb085612bc24483731fd900267f384e101fe3e1c07c8eb91fd20fec4b5880d1016488c9238d7f1dee143c00484750a6214f629b8f29032a557a287c0f91d7203fc2628f8689db3f6c7de819b25764212262c0e31afe19bc0544479899e3f92128c0fd1fb603e47318fe71fc613841fd80e301aa034c020876f00fa17b43a2874f0f260944345868d0d063fba128cfe7237e333c29884e107f6038c285850f1fca168497a411f9fce3fac08f85a91fd1047e7f582511fc6152475c811f1f0e03fc2fe411f812601ac7f384e307f6038c29e811f1fce138c23c8e6302023f6c18c8fd70cea202c92390852ab63ef223ccfe709c60fec07194fb00760fec91d84c4823f3fbc08f8fdb0202398c0818f8700d60fec7f3860909da200c406867908f113b608f8fdb02063e1c0808e631fce138c1fd80e30cd253ec23cc3fb244648ec23c84ed288214c4794817503061752304cf8701263f9c27183fb01c614f619a9248823f024c0358fe709c60fec071831f0d1a298429e880b10123e1c92387d7106603fc0fd8f571cc63ca401d811e8a9309447f1806b1fd60fec7f380fd01f63f6c7c385491fca02643048fef063e1a3429e460981f2398c7f38feb07f6199c3048fe08ccf138ca7746099fca026407d8f8703e203f47ed80f91cc601ac7f383fb0cce3f5c18c88150c1214f2333c05b1fca03f407c8e631fce199c0cd82ff10a60d920cdce6303363ef2333cfe709c60fec07187450e9e46fc3c993910a1e18262f6868b0dd515262a4874f0f260fec7f384e30ce1152607c8e631fce133c33342519fd6152412891171fc9173e91d945684a33f9c27183fb0cea2034405923b1a5a491c1288fdb01fa040c0808eb91f0e398c01d84c5a9da3fa2128c3fb1fce36ec18f83191fde3f5c3438eb9210a3ef412884c51fc20184a2b8e6301fe18242e78f86898b13147d38579037646bc7ab460981aa034421584af006e122c882860902351a1e07c8e631fda3fbc7f390970ccf53e47f045499fce3fac27185491d7203e407d86751cc63e1c7f383fb01c617a4333467587f63f9c338c0e30a11199e032880d101248ec19a800300f915267f38feb09c60fec2a48f8701fe42c473145fd9cc600ec7f384e307f621c22a4cfeb03e2024c7f384e307f6038c96581ff07f60194731808d0b7224da1fdcfe701aa36ec2498fe9094e128424d8e631fc23f8c7f6810101f203fc21590971fb63ae47c384891fde1a342d9831f0ce23fac1fd81f10bfa199c2a480671e5119c67f38fe9094e398c0808fdb09363f8c7f684a11fc2425c7f7831f09ca124c07f8f870b6603e475c80930d1a038c17d8f2900ce07b4792466f8c463bda1fdcfe71fd212847f084a71cc6015424d8fe3085603449bd80ff1f0e16cc08085b907f6031c43e8fde8ccf3f9c271809301c63c92066c1c9019a4f8a1fdc0d301a24dec1fd462d894a127c7f08fed212e3f8a311c1bb037e17e66848f568beb06dc7ab45ef9ad6421417582ef1f7a0ce619c8fd68bd306247f4411f823e02a42f3c1bb036d1756aaf8ef68b9f35fc77b45c99f0e398ca9c818310923bda2dec0bb1bd911de32f93f325610b1e6f18477126619fc16345ab8b560ccc41045ab80e6556c22d44efa6f6207a18ac6570d7a1acc35d86bf0e0a43f453582870bce19fc27785ab0102133c18a82cb018116ae163924e8a973ffc92445458b56338228ac71f21b513fe03784f58c5a47fa278c6d50cbe4a52277c5e90e061b1a246d387034e53620f4c1e9118905be249810f26be1234019816f0bf1130e010944c897300dc9bd9362895318a49d643b78dae0edc9c2914489070dfc1f38d5688ff19fc70244778c72546a230d48b13f9116629985391e9d0f7e00e882e83bb07741ef44499f8240f220fc6c721fe0494a0444118be613bc714440980d602642739228880f0c6c79043db822e20dc47043c3834e1b9c15a43bda4f61e021cbd56b0a590ad60d382b51ba6578215ac6510c4a0ef415882b5072e2394309845308be113427d92451ba64ea41fb946c877b1c7c70190d6872f189415885270d7a1b14922933b25e6188a1c5ce7306ef39e42bc8e5686e715142fe436584a2005414b4357913244ba1a9c3f50101071638e8651038a) (ReplayFast.packedGroup 6 0x235429880451f0e02ac0528fe11d7205d4000805f1fda3e3c07480e3013e02847eb8fe5003206ec11c815108160e24aa440199cc600ec0758d8300321d547f79223212e3f8c28c93fe81d3398c01d805f0a6236ec2178431085a10ac6fa8fe51fc61464746911481c7017c8dc84ee819b14c421c842b1fca1dcc7f140af81423f8c6dd88e109d902ae0528fe102ea000405580ad9f1e3fb2055c0a51fc202ac00a8eb901d601147c38dbb1cc60b34169803b29ba01842f18747248e3fa42d381871dee1a8c3b291150a4a1ba40dd93f90bb102ae0ba800109264d6c7c780a99cc6029e2538fe8814b3ae4075817500020294249849509463f8c7318fed059202441658fbd00463f6c17990850ebe1d647f791e9063e538a052ceb9087a029405383e91cc6011c0228f87011653e44388747248e15fc7d340a7814a398c7ed8eb90b9e1d5440687f7210a4ef417582ef1f7a0ce47f740a59d72029c01180531f7a3fb402380a505963f6c84287550eb61fac3c993bd1fde1d7c9fd8fe2814f3ae40ba800101223fb4052c4b11fd238947f1408b89ca138c7f78dd51fd5011608f80451dee06147f4404582ea17a4731800100a202442298175079e557a01cc527079e0eac97540058eea4fea001c09305c651541758fef014e0cac967400181a2000c35c80a51f0e000475c80f91cc600e40dd800502ea060c2e48ef70712015c074400580023ae407c8e6300ca03f47ed80051fd602947c381f11fce16b4271800307f6038c97f87450e961d3c3bb87931aea08844018f57068e20ca01cc0011d7203f47ed80f91cc600147f580a51f0e07c47f384e307f6038c02287910eee48eca3a8fd71fda022c144945100fa3f847de80390bc60bfc1b2408b8006000475c80f91cc603f47ed8fe7000a3fac27180a51f0e07c4022877728ea3f5c12e808b0242034c0ba81830b923bdc1c4805705c602bc0a8404580023ae404580fd1fb603e40028feb014a3e1c0f88fe70b5a000c071821f04360ffc0ba8fdf077e1722000c0051fd602947c38fe70b5a138c1fd80e3012614244058809101e491c3bb80ab043e02a4000804500760cd47de8e63058a3f6c1a280ac815702ac77b80a50c463e1a055cfe7000a3fac0528f870b5a138c1fd80e30086072495480a8814b000c06a80d30fb2040c75c8fdb014a0bac1778fd704ba0b8a052c0a50eaa034c06a87d91d7203fc731803b01c602aa052c0a51dee034c06a87d91d7203fc73183fb24765104065c1871fd102960028feb07de3d5c0fb8003014a094c06980d50fb23ae404980ff1cc600ec0818fdb1fce00147f584e307f6515c2c987470632491c7eb82e305d61fda052c0d301aa1f6475c80ff1cc600ec0818fdb07f6038c7de80a528ad022e7f380051fd603ec7c385ad01f2038c79495392a621e4491d808a800b00149a3403f8a6e1daa002c0031fce14c401f8fe10196033473193e10e8a1d2c8df91e10eee333c7f1854d1fd23ca400281111fbe3d5c9dc81f9024a3bdc08083ef1f0d04062d985e702590336065803f1fc214c41fd8fe701c603e407f81011d723e1c7f1854d1fd23ca42d981ed019a3bdc0b087550fb615c20b0cfe70c463e9a065c0cb01fe3e1c0808fe30a9a047e7f4817f1e51040601f8fe101f23ae40238fe70a62333c3fa92470a1d032e298803f1fc23f9c73180cb1fc6010414d40cb8a9a169a045ce6307f64bfa01fcfe7007e13847f184e51fde425c7f6403f9fd200fc00180cb1cc6022c0c485a7030e3e1c1df87651ded032e00186b90d8a034402a80cb0aae10ac9bd88508197000c1df8850811700fc29883fb1fce398c0458f870b66032c794854d1fc638ac3bf85708197022c7c383fb000a1814004c74b25fd00160458f8703da14c41fd8fe701c605843ff83b1000a0fd41fe8008811714c400183fb01aa034c3ec8eb928821d148f0808b1e5204447ab84c904560fda045c003077e04840b5823126c900fe29880030d861ae436283fb1fce035406980d11b763f7c01f8eb901163e1c07f8d9f1cc63f6c18e8fe9019607d40fc8f571e5215347f1810128821d148df93ff1fca107c2764101830e0fbc77b40cb9cc600ec04983fb01c64d52045cfdf03fe032c731810100aa031c7f480cb1cc604047ed83ff063a07bc01f8eb9012614c400183fb1fce03442d9808b02ea06140bf8ef71e5215344248fe326f601ac21083b48117024c28b89291246022c44240cb83de00fc75c80930a620fec7f380e300ca00ec7f485b303120024a7687450e9647843eb877707c61fec0968da91eae06ec3b08f28807f3f9c07c80fd01f6398c7ed8f8707fe07bc3ae8fe8801316cc0c4925f29d9000e7f381bf1d72032c7f0800309be11e2001c1bf1d723fa40048e6301f63e1c7f385b307f6038c00182a129d9000e001853101963f840df8eb901f63e1c0048e63023e3f9c0688dbb000a00f401f8ef71f7a0ae47f1876b1e52153c2a383da8573000c29881bf1d7203ec7c380091cc63fa408f83fb01c6153479481ed2349000e7f480091cc606fc75c80fb1f0e06247f385b301fa3f6c03283fb01c60ae47f184e106063fbc18f868d14c2534c4048003007a1f5c77b81eb24fa3d5a181c1bf1d723fa40048e6301f63e1c0c483fb25fe3f9c0df8eb91fd2002473180fb1f0e06242d980fd1fb6))))) (q (q (q (ReplayFast.packedGroup 6 0x398caf78090819b3f9c7f480090b4203c42538046815f000c24984af1cc603c405740ad8856094408b8f2902323d5c0f981071fd200242d0800301c6057490086050f221d2c3fd8f872206398ca2080ab894e3f9a054c0ab101900ee00485a1000653c49f04039800600ec7f380391d72076c7c381d71eae07ac00485a1037603d410d87950f263fa43d3896b222e3f8a01dc0391d72076c7c381d71eae07ac0dd80090b42000c7f380f504361e4491d803b0152398c28c92fe81533f9c01d8fe309c200e475c81db1f0e075c7ab81eb0012168400181bb01ea086c3c887db1fd2126c0668f29032a557c2988570807700e475c8057000200ec08f8e62807700e475c81db1f0e075c7ab81eb0012168400181bb1fce03d410d8791247600ec97f4047899e0dcc284403b814e3f9a01cc0391cc600ec0dd8003020202a47f3403980723f840048001008e3e1c11480ac808f3f9c00480391fc2011c0008fe90376168400181211fc6126c27080cd1e52065405640cd83da54c429b80cd0f19048602f811f895e050c04840398072011e0758fe680733fa421e81bb1b76047c79480471cc6065401c4047808e000c2528100823f047c29885370a6a3f8c8bb8fea823f011c0dd8841037600242d080030c0a1ddc08895311eae074c7c34101a882039441140cda37e478423a801702b902be267963f1fc902ae731800305bd003e6f289f8801304ac0018fe71fd204040078fe300123ca401f80ab1cc603c4057842b019a27cc0a4814303462da454a81ff01c615c440d877f23c21d2c088944128a21e2c0e840e38a6214d424484f91fd503360078fe3015e10ac7f380ab1cc603c47f4810100123ca401f8003000236ec2d985a91f0e3fac27c84890a620fbc7ab81110c0a1d2ca2094511d723ef404d81db057a583411d40af8156398c7f38fe90202003c7f180091e5200fc0018fe127c21d148f080af0b6604b47c38531027102be00193e10e9e1e4c3a5877f0ae20ab4298811e81573f9c7f48101001e3f8c0048f29007e019c8818f8701ea16cc0f6893b1fda1474165875f1fb63fbc53084e5063e1ce201fc0670942129c7f08fed1cc60b24165909722063ef47ed8fef1f0e03dc272831f0d1a16cc0f6886f1d72133c79280991fc900260808fe91fce000400484a1094e3f847f68e630a4a06542c440099fd23f9c080800f1fc6442c7f585a9000627cc0a18195007e398c00485f0807f3f947f58c8f0ec2501a004cfe91fce129c0078fe30202000c298854d1fd616a44f9857103261dfc0048f86801f04047f48fe700060004232849b024214c428d800f022e049c2d985a91f0e3fac88180a503261d942a78e631d72221c11d8125007602ac0dd8fe1019a3f9407180ae801f048428d85311fd23f9c24d84650202000479485590aae160c374803f1cc6440c02880911f0e05242d9800f16d22ee41f6837f076d00fe0018e2b007e18147c3813982220fbc7ab4127824214c47f48fe70936040400189f30ae206543bf8e2b1cc504867f48fe709360404603853702423ca40a186a31f0e16cc9fb41019fd23f9c249810119c6114c7f081391fc612dc29e8125024e3ae209cc0030962398c9f0874f0f2604b41568fe5285a18047f784e5100d049e2298fe119c604042498fe91fce000c0938fe30962398c9f0874b0efe15c4096c5a91fd613e42cb412788a63f842498fe91fce000c2328ccf096e1fe43bf85710b663e1c0cc81db28f1049666780470f410406afd8100824314dcaaf8f288203338c080411f8be23f92080c0030b324c147f540e9a74e069c7d640ab893e02aa05fc1111ead02ae6d19440800b00143a3400380063f9a04fc01500f605c2022c151003304742934003813e00647f184e1000601147c38175000236ec05585a1047203f40748e630a3202fc08081750002027c0228f87015608e407480bf01921c841fe8dbb000603f400c8fe305d61a5c18383051fb64c0c0cd40e98156168404f80191fc6138400180451f0e05d40008dbb01fa398c28c80f101d204068b292151dee007c02d81790a123f84794880d084605b4911853108e903a66dd800102ea01147c38003013e02ac07e8e6301e21c841fe80191fc6138403583070d2e3ef4180830501d103f634e92788157027c0228f8702ea000411d409f800601147c381db1dee02ac04f40e99fb646447eb40ab800601147c381db1dee02ac794817b1fd102ae00180451f0e076c68980aa819701ac0008f8f05923f847de84230096333c3fa877523461ca42228269027102ae00181751c3a01147c381db013636ec09381708033000c0228f8702ea006470e84af002a133429740a580ae076c1af887b2229006600180451f0e027c77b916503b6398c00c8175000202941af836f0475006600180451f0e00046dd801901963bda00cc17503b6459426886968007000c00c80a58b4e398a00cc0a51fc205d400080550359000e0018175008a3e1c6dd817107565792001c0a51fc205d4000801902d6212400f8ef700063fa40c38e63095e0242001ceb9008a3e1c0ba8019015605ac015808b01d63f8c03580451f0e05d44248ef700864efc7ab81c302d6041c01880e91fbe07d43038fd7065a000a074c16b0056102c0be8f5080333fb40528fe100323bdc0ba80011f1e027e0658e628033) (q (ReplayFast.packedGroup 6 0x1a344b190a1105a189431780df12ca4d7c00981a712c100ee0058fe70b5a03d40458fe509d207c404c80051dee000c01d81cb10a900ee0648eb900323f84023800b1fce16b407a808b1fca13a40f8800500060104794804b0076013c7f7831f064a3f6c7eb80a91b121a2c0dd850d2516086a01dcfe71fc600ec055c49b1fd100ee0458fe50852488c7f3803b22f5013e2158d132535012e0058fe70b5a03d40f880051dee000c3c88117043501060058fe70b5a03d40f880051dee000c0208fdb009e1a2c0548fef009648043c88f848097001477b810900323f84023800b0006012a054c31701923ae400c8fe1000236ec19583251fbe3f5c17e84d1081a0dea027c0051dee002c7f385ad01ea022c7f284e90a1a203490094011fd101060028ef7021200647f0804700163f9c2d680f501163f9427481f10132000c0828fef00821434406920100974f8c7af85312be23f8a020c0051dee042400c8fe100163f9c2d680f503e2000c1a38fed0442425c3c88fe324023d7a00cc0c91d72002c7f385ad01163f9427481f1000600247318041087a03d4284880f0eee006410d404780163f9c2d680f501163f9427480051dee124c0238fe10096109467e4047808e3f8c0648eb900163f9c2d680ae808f124c0458fe50852002c7f385ad01ea13a4284880d0076488c8bd403b8076002e0458fe50016137c7f3400b9fd23fac0ff80471fde002c3168e631fce03240808eb88017011c7f780a91fbe07bc7f48feb01163f9404c80051dee00040058e63007a03b405590951565002e0548fdf024a002c027831d00cf04747ed400b9fd607fc0028067001601ac7948fe301923ae4090811f1fc1049607a8fe6809f3fac0238fef09fa02a47ef81ef1fd2022c7f280990002490c8f480c91d72026c0278125037602f417580e10666141c7ed412583de022c7f280990fae1e3400189491fcd011e02380c91d7102ae0328124808f3fa47f581ff008e02ac73181011fcd011e0548fdf065607bc7f4808b1fca02640028ef7008e398c032803d01da04968ee94ec808f02fc7f080a91fbe0cac7f48feb03fe00140908fe300d63f9c0458fe5013203d42d980470ecd048625782fb0c05047e0458fe5084a001477b804b0006110c3f6835b026e045e0dd81bd0ec23d5a072c0050a5d02a67f4808b1fca001477b80031fce032407a85b31d7202a4731803d0012129ca768fe10e9e011e3c980468153032475c8fe91fce16cc07a8feb03fe001477b810101ca3f8c08b8fe101524ff208bcfed0966045c08ec2cb1fd9045e0ff80c91d723fac7f380f51fd216cc08080e51fc6000404d85031fde022c7f28fdb14c20c7c34682a71022304c91191e927fe0d6429883fd1a2a44fa072c0010136140c7f7808b1fca13e407280e11af20c5c1988fd71fb6298434688110a421e147f0867b085612bc62141019fd2001424984a1093638747f08fe305f6067a072c08b00023f546bc8de4819b20043d987ba8193001477b81c9002d02fe002927e81531fac406896a8117022c75c800524cd02860028001032e024400f80551a3605b2045c0051dee073c00b40439b4601f200bc0a9002e0b247f640179fda02a47de80051dee02840858f57013a042479480171fce03ac021800300020b2c7c78fdb032e0bcc1038fe91f0e1d642d986731f7e47a406481f11fbe0d547f58503011502a673180051dee3f9c0758043000625b2050cfe701d6001477b804300060b82045c68d1fdd005e7f38fe1002e01062508fe8802f3f9c7f08003000a3bdc7d387550eda03ac6bd8017287100fe0798676807714cc7f44039854201f200cc1bb05e100269f0933705590016004803f000a3f8c00c8f29079e149c3518fd90b71006601c803f003100e601f8fe11fd200e42508fe68073054c0028fe3007e00e40048dbb01423d5c01d80411cc6014400a8151079e149c35b86c50b7213e4047952880833e1c01f8fe11fd200e400485a10006000403a804103461d2c3bb87fb1d72026c02b921d07a6054201dc03f1fc200e400480011b7602a47f585b51fce02fc731808b00763ae4272921d1fde0c1c84a88910ad902fe0288199002a0542054c0a11eae3fa400485a1000614d43cc958c814300fc01c81b30a4d010602094ec800b00fc7f08fe9007200242d08003092e149c08e80051e5214dca22881b23c204442fa4005807e149c08e83cf1fc23fa424b80030d463e1c0b681951cc60104076800500f900fe7f3803f1fc63fa424d80a1017e398c07880a901e23fa424d84e1254e002205fcfe31fd2126c29e8453180d02867f18fe90936138400485a1000614c42b8881b0fb646fc40693ff01423f92056d0430b7102862678eb901d6142201fc05f1fd200e400485a10006000421580a11cc612bc04881951e52038c7f3803f0ae2206c8f08d09017d02867f380cd1d7202b4045c0031fd2129ca20874f0f261d2c3bb8747248e039401c80090b42142427284df1fde3f940db80a10bde3d5c7ed87fb01163e1a066cfe900063f9c0808e6301e2129c11980cc82033f9c215805f015a026c0008fe9001236ec2578091220606542dc8fa30616149479493ad007e3f1c9d490b4815b10ac02f8fe9001216840018001006200ac083811702323ca47ab81f3015a3ae47f380af01c605743bc8793019a) (ReplayFast.packedGroup 6 0x51ec0508c31015e30d431780ab186e028c36686ef10ba1f14b0f8263002a2d241cf812b0c1902be0558c370146028432a845d111230ca055c0a11816242c31980ab23f21c1c30d942104da30c474d8c188157028431980a321e602ba051c0a3186e028405e8633252202aa05ec0a3186e111c05040a38142302c2b1832e8143302c61780a1186e069c05189d3017a158c60c94710c16341a05ec015185e2d240508c370146274ca5180cb0256038c5fd86a70dea2bbc42e886710561ee48fd82630179038e1138d5501c5032e0658bfb22e61a9c42e8aef2b323aca065d15f0d4e1bd41318aef10ce1ee40a191fa8147005461780a1186e302c5a4856f01462fec35386f515de2174433882b0f8a1ee493d85c504c609bc13480cb00ff3a5c03f91fa81971bd443387b910ca1cfc42e87c50f12241c4848a7329d204cca4b8e09080a062c39681f90afa1d543c1908503620742051c0a3002a30bc0508c371692032c071c6a715dd032e0509411186d028e0508c3702ea005461781a716921a9c577865906d249ec13195c91d3e0ac470e94b8814300545a48c2f0142028c61a80cb13a6038c577826b1bc630c4725837d26fa039637186d2819702843be86e30dbe032c87940e387aa196438d817501c6098c74f8d4b155202ec11d40e39692308c05e8829219230cc2789239183102f66e38c32814730bc8a680bc81434a44617801516922fec60580a1229a30d4618866508c22bbc32c86e31216038c60c851b0ec6344c94f8071071a14742918701115a02ec47080a281c719643328e13106a06e461940a1a522038c4e980eb186a30c45cd801516920284370877d17f621f41fa80e52071038e06580e281d718e407140e59e1a20e443981851dc1038e879887d2ac5032e3198c2f0c7230d4618801516922e6c065843d24ea528a065c90712123a1c41887b723ea0326743882b109a20a486486651b42550c8978f0d27d61a4205fd0630c7a1bfc0549562817b20b40d38c3681471c0412f83128143274c05180a0815f21f439840ab8112302c60c890b186211b405583a113a502ae0ba9057021e039a050c599014102a638d887c814330645cd815902ea028438d887d014f05c479840a198322e6c0ac81750df61adc05094270a51028e4e98b9b183205640b8845101433cec2c68c22813b30844ee81591749022e31a803a80fb11ac65b40678c9e13d202ec4e3063a03dc2a5405b802a2692027d3791071012e02e8044808f1a6c35040438a3a57e2020d60f205100f632c85bc807745f422e94c304f900e6282884a804705c4754401980b2117432a81470a3a0d2426d80bd239a134a00bc4931a2e0f3ca34932b0be238742344013806a008c14b400f87ce1c4a005c4ad26bd002634c82db0619001615788b5215d000e9c38f908003000400980bf04a23f82000c003000a000468d40038026000c244843500020014296400380023f840058e630026022c7f2800309f23f9c7f584a327c2002460387450b0a0a92000c00b1cc6004c21580010a6212247f384dd09f23fac7f484a70b5200e2000c0170016398c7f380f101163f940098fed212e3fbc27580051dee00f400180011fd2129c03e874f0f264ef42848fdb0b523fac2a684f9034236cc00740179fce002c73180a7180d002e7f68fe900260394257842b00163e1c00080550122065c79480e3000a3bdc084808b1fca3f9c26f80990006425c16482cb1fde3ef47ed831f01ee1a346b480a303f607e47eb8feb1fbe13e46bc40138026002c7c380190926028428c40139fce004c07880f700ce398a009c00b1f0e006400180051dee022c7f280131fc64ffc969874f274a398c0cb803b0376005c75c81d51eae042c7f3809901963fb201dc01300323f8c0058f8701163f940028ef700063f9c01d90ed1cc6146401e80f1008500ee7f3801300163e1c00c8fe301163f940008dbb0b4200ec0cb80fd1d7203ac8738493014100ee7f3808b1fca3f8c2738e630a3200e2009cfe700320014298911d1fc63fa400c800b1f0e00ec02090ed1cc6127c0458fe50006001477b803d01e201f43a291bf288617b43a3924709ce00e42af85331fd614c40098fe1000208ec11f8dbb02ca45440238eb900b6134490a840f09960ba2023c0051dee06bc2fa40419fc63fa4298800b1f0e00640458fe509ce36ec2d08fe7093600e4731819702e20eac0234039800a3bdc001803d01e200e201dc0411cc606ec298800b1f0e00647f18fe9093e14cc7f5803b003e05b41148fe3002e3ae47f3805b00263f8201dcfe31fd214cc7f580411cc614c40058f87003200146dd804b045200ea025cfe31fd2127c02380190246001477b803d0376002c7c3808b1fca3f8c214806b0132000c00b8eb9013607547ab8fe7021603c4009807d1fc21d142178725048600da023c0050a510106298800b1f0e00640028dbb032e00ee077817080333f8c7948b7d1fc6022c7f28f2900324ffc0558fe68033001477b810901163f9421484e7000600043fa87f91a5a1814263815f1ebe04449dc83b11fd63d5c7ef809d0a06204c6f2401381163f94273800327c203c43a2874f0ede1f2c3c994e50a1619749768fee8017032475c80191fc2011c0058fe70b5a160c0ff8001007601940358e631fc6387421585b91fda0b2c84b8fdb1fde))) (q (ReplayFast.packedGroup 6 0x378c2c5871b0df61b2435986b722ae2db4ab895a1169e00e45c741798e36378c3b1801516f105de11a871b0b7505b68318b6c82cb157483541618b0634620afc56118110576095871b0e6505163198b3a8273440c07f83d9012104b6606856902b902d600a8b50803302d4096801926d6044409c856f028a10f469f8e97134a1a9c9ba4145825a006405a811126d604e4a358d48827327342b38c06822308a40ce82ec816b04b400c936b021e30342b18265197652fc84d844b18ba32f496f8b10809730342b18ca68033006409681770d9e158c378885b2192012c53c8d97087a02d4549828d09e2304a05ac52f048e0222025c57d185215f436786f110ba20f441585630ace365c6e388bf009a02d416b804b111627c413380e31425012e06d86cf0de221744158dc704c6365c21e852f0ac656dc0258089160a2d9a025c6cf1b2e10f429781470de221744158dc704c6149c36086bd0d6e216c139837d0cb21364af782a902890066025811100322a72088c57d0032329a025c111025a158c025857d003230344a9895504ce038c665404b8096229c54983cb1549012e00c8c0d08a60a3455e858d2671006600c80150095044609c85670ac604442be8abb00322612088cc9119922574088820082730854550412d827204b20aed259181904e600486ed0af615a42af8c0725ee2852096c12d108a0a7c2b193f721de330c336865f1562185c105412d8b460022093c51b26e1018603085d8824b371c5a7411d806200acaf740dda9161f7442685b081b3013c09c40bf8dc61bb4a1b94b70c66036438086fa809f016c06e9063002a272c02d80dd134a02fc4ea804f13b64d348c489b70b06252c986826b1319013e02d80dd22da275c4e58719295a3f0402740bf9396016c8b689d70e3218c451786f713b61ad437189b729ea02fc4c640dd802a03744d2404b88ba0164025958081bb27444ec805b0e3215f44ba80dd13aa04b409389db023a0492093c1271056213432f92e1297e272a06ec65508ba245429784db0d7a078406e412d80b6003c09089da824f371c00a826b1349049630889d680b7016c09289d480b72764093805b025a217441e91f1252e275a093c05b097e55a202dc12d10c6016c4ed89cd13b2049c4e787a90c9651ec4eb405b80b628bc09c405b80b604e6091800880b727544ee89d90272016c4c64139825a21741b681c480b71a9c02d412da2e62772093c12525262752092c015053a27744d286a7131a45cc42e883d10561b2c10189d8824715ec4e84121823e19640908123058e3512091d36707e90486007811f1266227438c8659024218a42f293671f82273481990bd0cbe1cea090d47708910116022852e823f1c6408f87631325047e4e6800f133e1c6439b8d591336262c08f88290f863a1c21e924b0a5d047e3ce8e12801f194431c89cd023e1c642ad8993001e266c1d38e9a801f047c2ad89930dbe1b54af595ed0686196c6f0914d131e003c4c5411f8c721d4a071d1730cbe4a84431857f219a43bc18e873d01c61a3a08ec66d0ca246240dc85832431045e90381aa81531c64054403f83de00fa088c45704fd043ea6186f8820b014c39341018cfe0e8a07ed421082903be380836281d71c0418a40ab981a0174a9e80ab01de03ac14740f1871a01ea075c0eb293603f40758c1322e6218c39e80f081fb304c1eb87211b8a09ec2e3941881e32fd4574834b25c24a9432d9155181d02ae05580ef928a1be2055c0eb28f645cc431873d1826171c877868f0b4a02aa075ca2f229a01bcada40cb8afe29b202ecc0d1a82239c471862f0c66187c6098bc3177a45cc8b088630e7a032c52e917310c61cf433290cd22c24a94951857f00b9038e07b84e30a95032e2c1866529362b6497092a3174e16948cd8bb8818b1704332887310ea21dc41587e90e7a3a1c78d84950d1d02fe36d866507ce4d22057c64f09fd028e051826b06960be405781cf073d02be3e287dd039a3d62051c26b0f6a044c1bc87e1146e0e7a044c45319c61a94796921d22ca0a42004c0090146022461781a7017e30da044c0a3011200245cd80151692028c36886f110ba1f140c64089811230da004c0a3017a18ec05180bd121602bc61780090c9e47fc30e928e801300245fd80bd015e30bc38f8a6a815f028c05e800917f602bc61b8015169249ec0048bfb017a00545a4826b2a362bba057c6371cb5002600a8b49017a028c9a68c37015e031461786a715de45cc42e8eb304c60db406586e70011032e00a8b49014602f49a68c37015e0314617917310ba3acc06580a3017a4d3461b801516921a9c577836d04c60026039836d0c76194c99d85df245e1a7c3a68008819700545a480a3017a4d3461b80af018a30bc8b9885d1d66098c31d86a715de0db477689d30f8a0e6c35488670f72194c1fe890712120ad411e94e91866268420283eb03724c947da40c5814602f49a68c37002a2d2430e89691862098c36680c4815f02f400a8b490146242c0578c2f0b96019c8e940af8256028c05e934d186e00545a4927b04c602ba05ec0bd186e50dc05140bd815630d2057cd1318321b3c37888670f723cbca518c2f002a2d24353927b16e22bba055c6cb0156028c1e78db7087a30bc6cb8c32815745cc42d90c9183202ac9558c228157197c61940a38142) (q (ReplayFast.packedGroup 6 0xf041df83c5059a234c009851b018502ce0b58031003e38547b340838fa618ec1ba8175010602cc06380e110a23e3a070ce1d265502ce3e9863b02ea387407f8f8f2655020e31d8e1d0c4a0dd4059805509aa0b2431d8e1d24ca0dd431280b300420b9c04183df0586040408283f101c104161a083c682030dd431d86250166015470e869509b502ce1ef809101aa03fc06393af06cd02b632886a0814b3904082409ba5260f3c04d91892a56055a04dc6591a260f3c28d809b099e1ebc88b80ac8137009c6718d1302ba029428e809b07ea42d42ca80b306a619640089387020204342e89341023d043637293b71a26146c08d92d106d60432052c3cf1a26338c013851b0b7202942aa814f0dca05f43d8415d8cb2135a0abc02700e20d4c775414f8ab2183c2aa41058a7e2732067c071020a4d4c28e8105004e053c3b280ce829f146c671814f0aa64e520a7d0f92729047e81c8e6d094e40da086c02700e2146c37294c90726094cafe41059a2604f48bc400387ea000a019c02d00560572013cce3023e009c0c4817902de1ba428d8033021a04140b380c302ae10dc28a863f029d059e3808d4b29260302082c10d0066047c013818902de1ba428d81051bf243fc0ab843b0e55053e6f78160821b00cc00a83a8820b04140604033804e0a140b78033029e00ac689810d079d053e019865902de4ca4ade4033804e047c28d922d029e059c017803301820b2415d941e82cf1aec37481692766361c1e08167018105a606a8d9b0181059e1648614829f146c24284870a4e047c0a783df0181053e00a93b3222e053c2cd851b004e48b4374852904ee0a520a7c51b004e48b43808703023e344c0a7817706620cdc22d411f82de51c468384f919c64a7c242811f0e061c042cd93c51a3a053a08fd4710a3653cc9964027823e51c40b3816f0dd2146c6718659079e14a43b4845f089a009c04283cc823f338c6898659276e05a4038815f079e009e038824902de1ba428d85571be210ac2c184f9275a043438085f72766009c1868337029e166a086c51b1bf20434ab5811e82d301c4124816f0dd2146c0b483cf00be057c0608837006e097caca801502ed062687193b702de146c07592371bf217340388657050e0924291834c82f3008c0b786e90a3605e40b3876301ae0f3438082591ac505e6689851b28ce0f3c374801502ee05e422680bb259a475c93b417982de1ba41e788371bf2344c28d946700e200540bb813d004622743b1815d1b7a1c1c12a825f04b613bc95b830c82ef047c0a8416f871e0e4428d86592652010a0b0c63f0c41057e70e828b0121057601b8dbd02a1047e229811e828b083c109411f823e0054446838c823f00c401580332961046629780552b75039e23891f48073039c3f840238e361bfc31c801500721c6c37f9151023e051408c803922a2047c011871b0ec62cd437f815d001218f4599846d02c255120aec03922a2008c38d8763166a4a048318b32823f418c01c871b0ec62d1401c8b430232008c01c811f134a4a0400481770b06113c5a7411fa2a21c6c3b18de302ba008c01c906302de056408f815f001252fc526857d16cd057e0ba815e82df00e438d87631689047e0ba815902dd046600a8119023e00e4011815d1bc61c6c3b19151167e26940ac817902df11b42b2816f1e8e509c78841198072198498b811914b215fc004411f80721c6c3b1801516f500e608f803882f3418c609416d86361d4208fc71b0dfe18e408f816d00461c6c37f8de30ec618f4319935f181a32f423687cd144a046466d88d919d9047e21e816d02ba45440bc940d023e3c3c572417986fe008c2e0843d02ba393c1cd416d8046057401c843d02f205b41918e8682db1c6c37f8763031218cc0b68fad194e52fc2be8a9c82db1c6c3b1803902da062437f863d0c6630346f1935f0046163423687cd141906260c4871b0dfe1d8c3198c1a8313008c89788750fd21f940bc866500721a2c38d86ff0df61b246f187630c7a18cc9af8c0d0bf611b414c8f1b0d56150ca1d905910da41520bcd063007210f40118179031205841ab41898e361d8c6f1803926be05b4011915100ba506c4e18805179105e638d86ff0c6600e421e80230e36378c3b1915102f2170474383572a8620a43ce8f1b0b4a54fa0bcc0ab17924a045ee416d8e361bfc0b682cb074a0464a51416d8e361bfc319863d007205b438d87631bc64d7c0118665068610f4348884d0a7e20ac7438c0c82db1c6c1d294a30e361d8c8a882351fe100e638d8d3880471c6c37d86b70a4e1c6c37f863920c6047c21e80390046057438d86ff0df61b246f1876322a218cc0b68179197233ac606858b0a0a212c674417982f23a046f98b2682f320c43db920704d644dc570416d97be336458f837f04d60e7208fc71b0df61accacd40398e361bec3598119083a00e208cc71b253100e638d86fb0d6e149c21e94bf0046057437f8de30ec6454431e863326be00e40ff8139023e32e45f38ab914420464606411f9e1e2c4c5708a43023e2c2408cc15908e61dea01cc71b0b7d008e00a8de30072008c0b640398e361bec35b85290ec6454466640239bc605e401c9151167a1c6c37d86b70a52149c02f94bf14ae1d8cb1689a502a205642b2811908f63c741d681c7004500e600a800902f2) (ReplayFast.packedGroup 6 0x16842bf82dc8183168400a80c101662942060c5a1004630b400a80e50d5e168401180c118590396566808316fd03862d0801514a216840118c2d0096009c35780b301831a9c97140b3804630b436580c104c60622025c04b004630b2025cb99009600541028b468097036c00a8b7f17a62a9407080b30afe3ba465f812b0266072c6898a0d009608d47cc40b3954a022405940e187aa00545bf8aa51dd204ac2bf8cbf0e42434429440898112349a065ccc30cbe082a063c3b1002102ae2bd8bdc8143128402640959896197c62440938cda4a3202ecce90cbe33aa02cc6651585013600a804d0046017402c8c53012601343a1871900b2025435b86c90dc614a45de812b07ce44dc3e187c521921f7438a809f924a100a04ac04d218a1d0a049c04d00b24a445b6405da522013202cc05d15d2016402e828f013e304c47b809329363032049c095087a3a5a02cc059013e304a02cc05d15d2199434585ed00b2024c05083dd08fe1c32050cbb71ab20132049c04d0e3256d4a4d8c0d007a304202ec05d0142304c049804d01563b6c135837d01ca2e52050c093009a45345ca409f905a0132049c10f181a1704063805c80b3016402ec0151685016602e805917ea1c0c026870b012634f46094093812619645744093ab961182037c66508c1017632a8c0c80b3008c026cc15002a016402e8c0d22e62174415806f024a2d3c6f9804d22e621744158df3087a216c86488630e7a20f41e78c07013e0a34609406f982a017460681a722e6219c3dc885b2192218c39e885d107a1f14415805924f6098c137828f0126033c2258c07139a03840788c1300de027e6f9865f25ae13c4097409380ba059a037c07f18a9017660a805900ba175c10280aa80bb28bc6098015119e2d3c02e80931499017600a8b4f145e304c02e872107ae08bc9e3405d802a526c5648b4f145e304c96f8b5480b3028402c83b1015501660508c0d182a004443d805d0da21bc442e886310b61f1439e90c900b201bc6098205013e002202cc3bb24960162050cc15034e45cc43387b910ba1f1441580150142304c0658659004e006420d83bd192e2d3c131857f152e02ec03f8e9f18a9032e8b9885b2192218c39e8083161611dc58340a1982a020c7898c15034e45cc42e8015004e301c00c86cf077a098c0508c970afe3d0c54b40a1907a20ac2eb820301960282056c65b0159062632a8d0b1e5e11740d241799a2609920bbc1e9183a1eac849416f8c66444201fc1ef063a00fc3bb810c82d7344c0b4d3b702ee0f3a0b3c16715d1018687f8061108e14aa0b3c015182a30343538b4281c7046c7c440938126038a066c0930199058604994d682bb024c208415781260ca20a7c0930f6504560498114827f024c992411f8126479a08dc0930e51044e0498724821b024c0d44105812648a2080c0930e5903c60708c130d4e1bb42eb81750e420584158800100d204040c780f08203024c585865f2832038c1eb8a3881e31964ae440e181e20404070801522e6217441e8b4f0b861894a5483c30a75038608080e101e209ac31294a922e6217441e8b0b07862b3a080d17310b6432442e882b002a04045a78b6d1be6485c21e83cf180e16345b34101a2e62174070826b0ca204045858b090cda06e2080c36d038a3042078c26301c3038487240eba76e05da070c82b1b8e3042064c6bb28da47b404040c784d637448f940c396361a9c66540c18de221743e2813f073d02ce2bf8cbe81331f9c6b1409787aa03ac18840958192024e04a8093123222fc41f885f0fc61bd46f993150031025648c80931086025448e80971226186448640978132025c32640958126026404b886122e5024e049857d1205024e450891f0182030c47a80e10dc602cc06380990126025c07883e1012a3b4480281d504ae3e541e483ff04ba4ae48104095812a02647b540f18132025c0788cff200903c604c903481c302cc06380950132024c04b835307ea038445e88df07ce3dcc8088edd03b234f448e834b20560cb457d40e1925615ec49340b39f62038404b80b32015038607880b3020203840eb8d12820300242c588fc816702cc078c0c701e20b9417380df202903c604a80971eca3d8400485a91ec5031e9ca80bb0202031c1ee8093012e349469e85aa818f031c95b845a818f02ec07880c682034e0467f80b301e202ec04a80931d5e3ac43878eaa81e302ec32c929d0b35038604980971d79031e04980971d8e3b0c3878ebe81871c6406191630132024c04b8d71017634940598d2e81871c6404c8093012e030c6b892851a4a37648e482d88187030400a80c30e321a92061c8cd018622f48ca88f5018e044c3f080e10ca22472070c71926f23d62063c093012e0bdc48682f5145e2472061c7191c36030c38c8d1303ba16fa061c881018623f42b288fa81871cdc47d88fd012a024c489866308da3b940ec8f7a8183008c48f40b3a33245e204fc477169d020e00a86a7044500763e98db502ea020c059801d11a20304689809e803b030400e80c30c4a18bc1ba871f2412132c1eb84c3108e0b3415b833d0159007606086250c760dd438f80c7082e435c078801d1145031e06080c38ca2103a059c0830fa6189431783750e3e05d46808d4b018e0f5c05984c3108e0b3419d8e40816703040ba8e3b0166)))) (q (q (ReplayFast.packedGroup 6 0x52fc0a1812d03c6357c0078fad0b32013c79d8f9b23aa3b8c0248109026e468c3c7857b0439013e00680aa809700345ce40478036002201dc87b001a2d2a00dc57b001f003c5fc80230035003e00780ca8053197c5a7400f803600a40239535001d00a600d803b00961b5c1bf8047001e1c640278029012d013e00d871700de00ec02583e706fe011c0078e35261a0edc1a1826304d60a6458d82cf009e18a458b406f8036012c023800f00de54d438c8143012e461c6c74097801e44f400d9291195101be01d804b0dae0dfc023800f0053170489d802924e9012e00d804b229a006c02594370036011c025936700de003c026913d198a1664656845502c901be023804b0076006c9b3800f227a49d42cc843d286e4a44026806f009e550c55185a5194901be60e8cc119520592025c03b008e006c025882d17b1012e00d804b25222f52025c04b17a2003c027858b227a2f12027d30b06ad012e00d959f001d011e02780d90076011c10b826b0096025c615801b229a2e62025c047009e037401d40478076002400d8719009e09ac023804b229a006c308914f17aa1adc2e085290a4e04ac21e92f1073d012e027801b0e32011c025873700dd011e02391f480df013c5ec806f17a9013e576800f019e013a04bc37f07ce1f1a027c04f07fa0e540078aed07ba36f400d80bf009e025c4a78ca501b20ff45e8885706fe056436e8dc10f9e1d043e881710b221f1443c87df226e460c2008403027e06147a54097809e0ff40078aed07ba036410b809701322f141bf83e709061f1c0958263017604a40394099842e162c6c78b98812f013c1fe8395001e2bb41ee8dbd017e006a03cc56b0099013e576804b00361c6400783fd22c6190c1fa8df680773094027803b001d013e319801a80974d9c00dcc2d0096006c35380ca8037006c0078905015e3092025c00f15da012ca4d8c248097003c5768c29185a45cc42e883d10561b2c101401b801e013ca4d801b009e30b48b9885d107a20ac0078015169e01e40aa8b7e8037003c0278c2d22e6217441e882b0d96006c66982031995006e616804b001e013c8b988670f7221743e2882b17f2006c664927b04c601fa00dcc2d001e013c95083430035013e6158c2d18524a846158aed0696013a03cc12516fd013e5fc804b80963094616800f009e10641f090611df1013e616808315da30b48b9885d1056013c1318dc71851013e1b48073001d012e025940f1855012e616917310b64324431873d0096002423b8c28809730b400783d70e4208bc9e38c288053144421e91a0801f013c61694a526ce2e64a528719001e02f4014804787ce1f0c3e290c90fba027c6b94029a26e04ac04b400f802a52940278b8526ce2cdc00780bd2222555c059804c801f013c007882d12be00a404c804f294a003c416804b12be1c74149804d0ca234548c485e5290214fc16580468097013ca52800f105a00a4025872f056218944af86e70ba2184c34d9188805320b405e94a5009e012c5ed918910fe147487c8352801f00a40078a0d294a05bc02d400fa94a00a402d87190096278400a89a500f226fc0518a13001e09ac9109139068602b2007c0290146284ca52805b132a252c00740a3802a012c01489a513c2529402d897d014601dc0904079805252949b3805a809f5294014804f00f245cc42e80cb29162bb406280790096036c8b9885d0196522c060927b018657bc13782690f8a20ac0638a7117f22404a4b8347048e0aa402680010b8a038a062d4a5009601e48b9885d0196522c06195ef006206dc376809b10ce1ee400c8a7117f210140e08f6c8187230432c9328818301e4025917310ba032ca4588670f7252943768c2b15da2fe438e8651013616fc8c481ff231a011a03ccc2500520c2c06c4029a94a00540ba8029009a01dea6d8088805300a46168a71019604cc365856f0182030c10691b71656462c379881922420c7442e885b10ca0e041c18789102e1cfca9b819103161e6c03b807903f207440d8878323b24804080810d02c6119c2c78ea681875294365804b18ce28bc63691b704c6553c22e865518d2222463540c18ade29c40658133009645cc42e886510561e243e2948b1d661cfca4b827104de03041068bf8818354dc0c8818b0182171408040c18eaa1e0c3fb81d103e606c2014d4a5113a00a454c85650096529424981750182056c9028aa681831cdca5240978e321cca014c0bd294a025c38c8493002a05d439b876300524d9c9358bc5100a2f5205ec04b17f1025e04b93672949025e00a809716e615940ba8b3702b23022059cb830c6618a45bf8b81018a3c3204bc89d2949012e02580c1016602f406080b3004630b404b8b1501961a9ca078cbe816702cc061870b01c2032c04b8023185a45cc42d90c910c61cf442e883d0f8a1b2c1fe92b12542197c6a192d70b0603dc0fe84e31c0e3e7c25f86490c8a240435691910731030e0708721004630b4059865f283102ce06580970166032c04b8023185a005406186511d2222e48148f9f278a13dc70b40e181c2032c04b80b281c3032c04b8023185a2c643538cc8819700545a34097812e032c615409781c2025c6128023185a45cc42e8659083630a2070c0c10011032e0119411185903060118c2d0b42030407090ef0cb643a406540e181c2) (q (ReplayFast.packedGroup 6 0x578400c851b1bf24b34289401980a6043c00d803b22e6216c00c83d1006d014e00d803b0d921ba4373801900a6018c02e810f003600fc0068583227e30e401d917310b6205c43187a9009a11b46d785410532054c1e34063821e00da02ec05d003600ec374801920d50176029801b00761ba435986b7021e00544a8913b00c5014e0298651003600ec027844d1d461b9c35b845f009a44ec2e980910a7d014e00d803b0dd20064373810f1bad0146049805c809f0f3c74b927500360134027932b28d238742ba404f809e0144087800d15e10146087800d007e2ff48b988630e7a4b84087800d0cbe30ea027c10f001a30f201fc047009e52fcb16805100360054006810f007e37fc455807a80a300540b5403f809a0054006801902d205e201bc00d183500ae079803e80532afc2bf8cde802f0e5c363400d8056003c00d804d002e069c8b988670f72216c40b885d107a1f1441583b1001a0bac0138019005200dc0958d091d6609bc13480511be6171421e857d073638cc44f8a6f07060e1c08d85730aee1e7c8ad8ea7054629dc24c82b11ca9014600b917310ba003443387b9005258ba01bc00d22e6217443387b9002e00a4007882b00ce005c99a800d034e45cc42e88670f72009c00c802910b6196429684d909b61adc362851f017200dc013800f0afa29bc15483d0805319641ee80bb0052327426d8031087a0d741318d2a805302ec3e2882b0cb204ac75984db087a37cc014402b8036005c8b9885d001a1964015812b00a23acc131805307ba050c0af4053834e00348b9885d002e00ac0138019001e0e54415805300cf10f46f9889680a7444c836852705863a2a015c053005600c408c405380ea003c00d804d034e45cc43187a510ba20ac0068053087a01546f98067004e00642558035005a006c02681a7001a307c2368c411f8e47ac335889680cf003432c9335265200da029c00d0cb201b4029827700cd01b6006806d017606dc00681a7076245cc42e87c5002e006c0268e1d00de01cc9618001049a01fc00c807707360e0c03e4077800201341d890471eda042c03b407fa5861f9c44d407da08e01de034843f0882038c18d902480e7069c00d800d017245cc42e804d002e1f141d8865905d601cc161800100d2093403b90011df63fec7ae843f08820c6c08580e280ef0c843b8879f247e4ad2039c2cf0552019a037c2fd057e0b2c0008fcd20963c2c7b8900d00d20934137843f02160c84071406dab120032033c4d900d9015e6aa822707ba02ec0f3865906c2098494189308053098c039836900fe300200bd17310ba20ac00a812504c620f45a7800d0b8637cc21e83b907c9003600b8029001a015c0338015003a267459094252c9d019e00a801d1d22267202bc0150282003600b800d22e621744158dc704c6504c014801d00ae020c35794250246265a02bc029002e0dd48b981c510b900a60148af700522bd48b988630e7a4b5c00b802922e6217441e882b07fa2bd46e395251b924a82014d17310ba522c02b8067002a00a2033d17310ba522c05a4057a2e62174a4580b5002e00548b988630e7a1a4434780f710ba522c41e882b07fa2d3ca318124802f00540338057002e1a9c5a8834b25422d3a033c067002a2d02033c6a700af2b9c00a8ac7002e49ec134917310b64324431873d10ba20f457b88bb15ea1b2c950933925ae350ca92834f03fa138c6d5401780ae439441586510036013400a80170106522c0888b4f14a637cc0e2843d2b520f3c0f240178036013432883c321ca20ac023811114a6019c21e932b28d2005c43581e1221a4cd487c40679be64a2202bc06700ae09acb254067802a0f9202bc01522e621743e2882b1b8e176c3568399169d013e00d803a808b369c851403384d6045a008d5570021006e00891570d6e4522008c0150036007c019804f034e0044971401b8caa006c00884530a4e349c02286c11c15006e693812b0066007c671804f00ae006c9be92b312b5015e693814900660044528404f80222ab4019c011048e0222008d36b08a614bc045845324ea0534671801f01d200cc2cc812b0a02003c00880571e75004600c80108067338c2cc8033005a007c03380e927ca0fd4027405780ae016a019c4530066136445640338296053422992750e1622b40178db50065015e2bd807c809f123481d4011834e3eb402740038022051411e8002809f069c37a8c3d10ba216c3e290c9238e4ac45a7401f88a6338c037804f0032007c047906d0c56084200fc01500ee114c02b801f0089015e03b80151a4e01bc0a88057294101de9b58046809f114c03784d900ee023c93a8d27028e04ecaf785270a3a013c26d937b05521b0490e943323960b3203bc015011a01dca1b8aac811b50dc2298ce300de13649b58097011a18ec2cc93a720e1025e00a807b0b324e9c700408d88a614bc9b594370e46338c2cc93a700de023404b80b708a6136409e81e1006e1f54209409780de50dc23e93350cfe33c40f08462811b5284037c00f0cb21c1c352857b0011013e2298ce3011a556433e403b821e00ea025d22d0bb100ee008804f00760034026804b0ade05e44e1812b1dd1012e01d804f001a452c0258ee30256003c42d88171a261bb460d912300b5013eb16800d25c605d401d800d07fa06ec1eb8227227a) (ReplayFast.packedGroup 6 0x41940bf81851e6e3c14001955e806700740ba942f000e00cc1d881752aae1a14a498e1d05860b2c7e48ed30002021c8114033800e03fc0ba8033113a555c0b893411e6e3c140bd9064806f18f48334033803a05d4a17402f80064d7c6c840278c7a001a012c03106a20092011c1d30479005e3148006801b426485680b71d39001e087803b000e011c01381110036005c031800d0ca21c740178a5309a64cac05884bf0e6a1c340ef81e1221a4744296400d8046003402e808d08c100be00e8651005e133c68a871d03be3914040402f8ca2044400d805b000601dc05580171ac2414a013c01b002e003400186590176112c6b0805b00ee02ac0138e211f5d008e00e8074802f005c011800300ee020c00d80a2802f00ec00e80750006005c003888307ea014c01781430066022c986826300ad00ce01d844b002d00be0018089014d009e02e803d006d008e01d804f002e011c22588ad0dce000c018838f0565005e0038465001a000c03180770036028c04180170d82003c011948b10e5005e003800d00c609ac00180770036028c04184652626005c43a800f0047007403a800300ee09ac2c6905f261a196c46b8052802f003401d8063000e09ac98988752352006c0018077008e044402d80ab0b42028c041804d009e06ec03586bb0d861ad47e38017006e041c21e8d29246a36540498381026a20a4089858120be0f4432d808d0bfe57b200ec0c3008d006600793c5071602e482a8f690af2413a003c01500e5000e00a931500064a4c00382631a2600342f088310f6e04ac1cf80728007001c01780070036008c00c80272526005400180c300660074006851b007e10f4296812b2462170c01b403f8066007400480e7016600fa019c06f016601b200ec00901662d42001c0070066001c013801d019e026c001401d9a26009c00383cf2526006402d8023001a006c28d801d0012021444183f50c7e3f0c81c86e500fa02b49b88e6d0596425cab9401d816601e403e8fca8033001c0198007003a009c003805b0d16008c00d851b11060fd481e8fc30c4a0064689871d0b7e21248818282803340f402d80410086387416582c31d9a006480d4041a706010473680b5017240c410c903280873e4473694bb0306212477f4023802a001c949800d1f92008c067806304d601ca017c0cf007500a679b9065030205fc73a91031f2d008e01d80079a26146c01386e1000e008c42485548047147401180270dc2001c30581268047009c3708007024e006c38c9119095216da003c89d0dc2453c948802900e20bac09d851b2276006c00a86e10046009c01783cf0cb24f749948193032a010c3b19421048609dc6d6870106260c3412c84cf06d60fcc26e8d09001e014418790970096017c00380611efe3dd47aa8f830b5a02a2003c007008a3384855406180ca15e47db90b7211a40647fb8f7701da0c9c659405f86ee3a52025c05f0096396472e8e530b6602a2025c065015a012c7ad8f611efa3e047bb80ed064232ca02fc05f00ca02b402580ed00c215e48599089202e19041b84061800e42942a290a680bf017c1bb80071b4a338474c405f9d2615e474e405180361b8428d85511aa64e6c028905100b302b47384051817a02dc73a40298052146c00a92930dc21d8c38080610e0e4a4409d913b003600bc99493dd00860654ad640298ec60f3c21e86e10e0e4a4444e914f0a3644ec00a802300364a4c0138343198e0fcc35894ab09ae12fc028820b0052197c5a780590afe02a45908be1129a31ca014c6911a6621344158e8700510146a6c80512106422c05e909080973ecc7d485791ea5009e9498026806744f401d4027802a344c01983cf00ce03ac013889d004653043b140278066009c3808762804f344c01983cf00ce03ac28d802700be04f401186e9009650dc226804326f612e4154954906120fdc19885ae80cf02746ac9471296e12b407740339a2604ac37480270a36003401d813d029601fc01b85c300ce0f3c21e844d00864dec154807b010601cc019806280f73f3c289924f2bc613cc04f406780ce48c403d407f801e00eca5f857b00fd016602c8abe8187008ca5f803a803b007402d4085a0ce021473d80ad20d90216833911100b60aac07f808520da16e43c380bd0a9a415a042d067010a415c05e906c810b4d7ca7e846f20e203542f684fb0856419c83685b9015a39ec1558085032e05d411a80012b1647f479e817d0a6a516481e404d88ce0132060c495009902f624d804c8173127402640b7893e013205ac4a3009902ce282804c815f125c02640ad894e0132055c5650099028e236804c813f1acc0644041803604e2017c02f0081007600a801c813b36c406b4099a96e03f201dc00f0afa00ea04bc4591e9214d484f4095896a37bc026403980720132049c37f00a5010601a8040801b003461f408d801a0252045c00d274d0226006809c81070034622407f801a0b0203ec00d172101ee00688da80ef00346104075801a3012039c00d16a501be0068b2c80db00345914067801a2322031c00d15f101760068c4a80a700345d2404f801a248201fc00d17e500ee0068a7c806f0034624401982da0002006c10f00320034aec4019821e0034487810f001a30ec00c8c3924a2003a00cc01b0076013c22f844d26f6014c01f82b1001e))) (q (ReplayFast.packedGroup 6 0x16cc0044001800e00cc006935f004203d4005807320a601ac270801720da0b2c02a82c9058640947e5820900020914375809102ea047400788251e2a40e49c4900903de4642007c4fd084e05cc83590391e7214e47e9400d801600cc00690470182414c2478d5d09f6109c9d5400d801600cc05080bd2082123c213800c801700cc00f80030016003c05080bd2082123c06f80470019003e0058033003e411c060800e8017018c019801f0006004c161800105920b2c03980070016008400a80bd0cfe082200ac0f500d2016c1d8901f1f8a0c6c203926928be3b3c267904f09be04140f8859920a9004e0098017001601648294013802602840568e6e8027411c05a8e76801b02f482084fb09f24122003c00d000e004c013801500b6014c038913b0052005c161805f1d15005e05e80b91ced00560038427001a004c0138033005e000c00e802d005100360068013004e005401480ad014200cc017800709ba03548208e710556440c16582c302ea065c7808529203e00047458f33021203dc18d8427023e07e4819400d8026009c00a8029015a00cc01780070762109c0068f331ce20b0ca1d40158026009c019800f805e414a006c0032aa9001e007800702ea004c0138033005200340cb819905960b241618001002a40947e58f391e0e03dc1228017091e14c47e980452071005e79c8029006601cc1049053104a3c5427090391a8e4b9c80440158052004c01380bd006600341618001000e06640cb817500e600544128f15002e00b48018f330b0e3c0200ac013004e02f4019800d0586000416580070332065c0078175008a00bc01683270029005e013803a802b00b479990591e02407c1d981f909ca00c2007c0070026009c019805b0052003402f8199058651f2006c00d1cee02d405c90471076414a006c0a1015a02f4737883b1ce1001e00180070092010a003c049002a00340288061000d00360198013004e123c006801701a222b2006c07f0b2e003c00682ab268214ba006c023001a163403a4013809e006c029807d0066004c01c848f01fe0aac04a40138066013c03e804d0036014c2cb804300c605c4039807b0e0e1c2400984bb272a018ca16801905760afc698401b80fa00cc012801b0071009602086b72c25004e009803300e619fa009c03500c601f4027810f006601cc00a8037007a040c03b93c10b2e009400c848f0922023c00982d0804b005402f802502e500de031807d021e005401b835102e60054087803500821adca898297049e584c1694037806a010435b961305a900d602780330102018c039806f0d0203fc01b403181ee0582016d033017a40e200cc0450031008e0168023015a02f473f402d9d0641ec05b908680473a1405c907c80433e6405e8f92803305dc0328075012e38da00bc0190cb21c1c00b80d3004200fc35c86b505920b0c2ee402180321c1c026401981aa00d400b80f9278a135a00bc017004200d4016937b00960aa402b83c8802f00640018ff1006205cc06a8035002e122c05240178006035401a8489002d003600680231d1e02f47504023815a02e484e401981f6006438384d701aa405200cc03501aa000c2448019004601262cf80668047000c02888512aaa03542cb8051001e15f42bd806d03d22a6a00cc03501aa000c24480ff045a08942cb803f00521adc29480230031005e024801725b9007600e8280810300749e94007817e001a03fc01d279d01f6a10800680f700741254079803a08da03bc01d070901d600e83ae80e720b40034071803a17aa037c01d21d501b600e81b480cf55bc0034065803a4f2a031d4b7000d018600e94c080bf0074a25405d9f46001a02dd367000d015e00e830880a700749c140519ab2001a027d111000d013637f800680971b8c00340498dbe001a023c01d07ed011600e83f48087007411e40418dfa001a01fc6fb000d00f600e86d8804700740114037803a0902015c0070e9222bc00e80070c4e023c31e9135097650b406f80d50d0202649ca837a8053001c01b8007252200bc832803d20a202dc0578e7520ce41141659023007e0b0c16484cf00023f2482d80290056101c0219037067e0cdc8349007090217cc3f9402ba0a2419405b8e75007a419c16182c91f9202bc82284cf20b600a42148001048a04741659023076200ac7cb8041000605ca020c0f300023cdc32381ed067e0574834402b80020914035819703323cdc3238f0502120cfc024811b20d21e7c70f4029803a419405b8e75007a01141d88029032e00aa014c01d008a0ec48329067016e39d405782cb2046000401e8f97005200ae1fc86468053007407984e7048a0c6c0358029032a0fe478290370092053c02081ef019a00ac4658797290e387c427813104e9011600e906520ce02dc73a82cb2046000401e840700860fdc81b404388520c6c02080f31f2e065c0cc8f37022a3c12020d19d24d2139c204815703de3cdc0cb8f96807f001c8329067016e39d431c906705963b4c81182c91f920b0c000824528be387c33f9068807b001c83280330076414405b80af1cea419c8228e1d05560b2c769882d05860b24375902300023f2413c9068807700bc019d291000d00a6019803d007600a4a87403b800600ec7cb80331cea1a8c782818720c900f601b8006806700cc7cb803b82ea) (q (ReplayFast.packedGroup 2 0x3e50b9227143900360058009001a001c0228fa0801b002c000801108a20024013903c800b002400080270022002c0158171000a114481e40058002002c01580270022001c0198787000a2862004c001004e41b40058001005605c40088027000e3e743c385b300f100060038033001a01749af80210002) (ReplayFast.packedGroup 1 0x290006002c003810f00e6000400880270056010435b8009000a003400781710f0d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39739 : (runProg 6 (evenMask 217) (s39739,get4 s39739 0) p39739).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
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
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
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
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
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
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h46 h52 h63 h64 h79 h84 h92 h93 h102 h104 h106 h108 h109 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s39739 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3661,(R (R Z7644 u28 28) u92 92),(R u1 Z3 1)⟩,⟨Z759,Z4869,Z759,Z759⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5517 u29 29) u93 93) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2645,(R (R Z6560 u28 28) u92 92),Z2645,Z2645⟩⟩,⟨⟨(R Z166 u20 20),(R (R Z3995 u29 29) u93 93),(R Z7780 u52 52),(R Z166 u20 20)⟩,⟨Z899,Z4982,Z899,Z899⟩,⟨Z1799,(R Z5647 u117 117),Z1799,Z1799⟩,⟨(R (R Z2873 u117 117) u127 127),Z6850,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4389 u29 29) u93 93) u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1112,(R Z5243 u117 117),Z1112,Z1112⟩,⟨Z2036,Z5984,Z2036,Z2036⟩,⟨(R u126 Z3195 126),(R (R Z7130 u28 28) u92 92),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z555,Z4745,Z555,Z555⟩,⟨(R u57 Z1244 57),(R Z5392 u109 109),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),(R Z6276 u104 104),(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3443,(R Z7391 u104 104),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3732,(R (R Z7691 u28 28) u92 92),(R u65 Z22 65)⟩,⟨Z783,Z4889,Z783,Z783⟩,⟨Z1659,(R (R Z5557 u29 29) u93 93),Z1659,Z1659⟩,⟨Z2697,(R Z6640 u108 108),Z2697,Z2697⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4067 u29 29) u93 93),(R Z7830 u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z940 u20 20),(R Z5025 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1829,Z5699,Z1829,Z1829⟩,⟨(R Z2928 u104 104),(R Z6878 u108 108),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4416 u29 29) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1141 7),(R Z5294 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2123 121),Z6048,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3306 126),Z7196,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4782,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨Z1320,(R (R (R Z5427 u29 29) u93 93) u117 117),Z1320,Z1320⟩,⟨Z2454,Z6348,Z2454,Z2454⟩,⟨Z3501,(R Z7456 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3806,(R (R Z7741 u28 28) u92 92),(R u1 Z39 1)⟩,⟨(R Z809 u79 79),Z4931,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1728,(R (R (R Z5577 u29 29) u93 93) u117 117),Z1728,Z1728⟩,⟨Z2735,(R Z6704 u52 52),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z306 7),(R Z4224 u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1003 84),Z5048,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1885,(R Z5818 u109 109),Z1885,Z1885⟩,⟨(R u121 Z2961 121),Z6976,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z478,(R Z4500 u117 117),Z478,Z478⟩,⟨Z1177,(R (R Z5327 u29 29) u93 93),Z1177,Z1177⟩,⟨Z2214,Z6136,Z2214,Z2214⟩,⟨Z3339,(R Z7261 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u46 Z656 46),Z4806,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1384,Z5451,Z1384,Z1384⟩,⟨(R u57 Z2509 57),Z6424,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3550,(R Z7520 u52 52),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R (R (R Z7757 u28 28) u52 52) u92 92),(R u65 Z71 65)⟩,⟨Z859,Z4959,Z859,Z859⟩,⟨(R u102 Z1757 102),(R Z5621 u117 117),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2828,Z6787,Z2828,Z2828⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4316 u29 29) u93 93),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R Z1049 u29 29),Z5217,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1984 7),Z5844,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3047 121),Z7010,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z518,Z4649,Z518,Z518⟩,⟨Z1212,(R Z5348 u117 117),Z1212,Z1212⟩,⟨Z2249,Z6212,Z2249,Z2249⟩,⟨Z3385,(R Z7338 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z695,(R Z4830 u109 109),Z695,Z695⟩,⟨Z1553,(R Z5490 u117 117),Z1553,Z1553⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6488 u52 52),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3617,(R (R Z7589 u28 28) u92 92),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3689,(R (R (R Z7648 u28 28) u92 92) u108 108),(R u1 Z7 1)⟩,⟨Z768,Z4874,Z768,Z768⟩,⟨Z1635,(R (R (R Z5524 u29 29) u93 93) u109 109),Z1635,Z1635⟩,⟨Z2651,Z6576,Z2651,Z2651⟩⟩,⟨⟨(R u84 Z184 84),Z4016,(R Z7788 u104 104),(R u84 Z184 84)⟩,⟨(R u84 Z904 84),Z4986,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1813,Z5675,Z1813,Z1813⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6858 u104 104),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4395 u29 29) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1121,Z5253,Z1121,Z1121⟩,⟨(R Z2052 u38 38),Z6000,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 Z3203 126),(R (R Z7134 u28 28) u92 92),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z564,Z4749,Z564,Z564⟩,⟨(R u121 Z1265 121),Z5401,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u63 Z2404 63),Z6292,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3452,Z7417,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3775,(R (R Z7696 u28 28) u92 92),(R u65 Z27 65)⟩,⟨Z797,(R Z4894 u117 117),Z797,Z797⟩,⟨(R u1 Z1672 1),(R (R (R (R Z5562 u29 29) u93 93) u109 109) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u84 Z2701 84),(R Z6656 u104 104),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R Z269 u38 38),Z4099,(R Z7837 u108 108),(R Z269 u38 38)⟩,⟨(R u84 Z945 84),(R (R Z5032 u109 109) u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1839 u52 52),(R Z5791 u109 109),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u57 Z2941 57),(R Z6913 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z436,Z4441,Z436,Z436⟩,⟨(R u7 Z1148 7),Z5304,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R Z6064 u28 28) u92 92),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3319,(R (R Z7217 u28 28) u92 92),Z3319,Z3319⟩⟩,⟨⟨Z606,Z4787,Z606,Z606⟩,⟨(R (R Z1337 u92 92) u122 122),Z5434,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨Z2459,(R (R Z6364 u28 28) u92 92),Z2459,Z2459⟩,⟨Z3517,(R Z7474 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3824,(R (R Z7745 u28 28) u92 92),(R u1 Z43 1)⟩,⟨(R u1 Z819 1),(R (R Z4938 u29 29) u93 93),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u106 Z1740 106),(R (R (R Z5582 u29 29) u93 93) u117 117),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6738 u28 28) u92 92),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),Z4248,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1012 84),Z5196,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1895 u38 38),(R (R Z5824 u109 109) u117 117),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z3018,Z6986,Z3018,Z3018⟩⟩,⟨⟨(R u106 Z482 106),Z4595,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1196,(R (R Z5333 u29 29) u93 93),Z1196,Z1196⟩,⟨Z2230,Z6160,Z2230,Z2230⟩,⟨Z3353,(R Z7276 u52 52),Z3353,Z3353⟩⟩,⟨⟨Z663,Z4810,Z663,Z663⟩,⟨(R Z1389 u92 92),Z5475,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u57 Z2524 57),Z6440,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3568,(R (R (R Z7526 u28 28) u92 92) u104 104),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3866,(R (R (R Z7762 u28 28) u92 92) u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨Z873,Z4963,Z873,Z873⟩,⟨Z1768,(R Z5627 u109 109),Z1768,Z1768⟩,⟨Z2832,(R (R Z6829 u28 28) u92 92),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z337 7),Z4335,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5223 u29 29) u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1992 7),(R Z5853 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3060 121),(R Z7025 u52 52),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z535,(R Z4679 u117 117),Z535,Z535⟩,⟨(R u84 Z1219 84),Z5356,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2259,(R Z6228 u52 52),Z2259,Z2259⟩,⟨Z3412,(R (R Z7355 u28 28) u92 92),Z3412,Z3412⟩⟩,⟨⟨(R Z704 u110 110),(R Z4834 u117 117),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u63 Z1562 63),(R Z5495 u117 117),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R Z2611 u122 122),Z6508,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3633,(R (R (R Z7593 u28 28) u92 92) u108 108),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3694,Z7654,(R u1 Z13 1)⟩,⟨Z772,(R (R Z4879 u109 109) u117 117),Z772,Z772⟩,⟨Z1646,(R (R (R Z5528 u29 29) u93 93) u117 117),Z1646,Z1646⟩,⟨Z2660,Z6592,Z2660,Z2660⟩⟩,⟨⟨Z189,Z4028,(R Z7793 u108 108),Z189⟩,⟨Z908,Z4993,Z908,Z908⟩,⟨Z1817,(R (R Z5683 u109 109) u117 117),Z1817,Z1817⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6867 u52 52),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4402 u29 29) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1126,Z5279,Z1126,Z1126⟩,⟨Z2083,(R Z6016 u108 108),Z2083,Z2083⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7154 u108 108),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z572 u28 28),Z4772,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u121 Z1277 121),Z5415,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u63 Z2420 63),Z6308,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3471,(R (R Z7444 u28 28) u92 92),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3783,(R (R Z7733 u28 28) u92 92),(R u65 Z31 65)⟩,⟨Z801,Z4901,Z801,Z801⟩,⟨(R u65 Z1695 65),(R (R Z5567 u29 29) u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2706,Z6672,Z2706,Z2706⟩⟩,⟨⟨(R u102 Z288 102),(R Z4107 u117 117),(R (R Z7846 u52 52) u104 104),(R u102 Z288 102)⟩,⟨(R u84 Z952 84),Z5037,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1854,Z5796,Z1854,Z1854⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6931,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z446,(R Z4453 u117 117),Z446,Z446⟩,⟨(R u71 Z1163 71),Z5314,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2189,(R Z6084 u104 104),Z2189,Z2189⟩,⟨Z3323,(R (R Z7248 u28 28) u92 92),Z3323,Z3323⟩⟩,⟨⟨(R Z625 u29 29),Z4793,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1341,(R Z5439 u117 117),Z1341,Z1341⟩,⟨(R u46 Z2469 46),(R Z6384 u104 104),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3524,Z7478,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R (R (R Z7749 u28 28) u92 92) u104 104),(R u65 Z63 65)⟩,⟨(R u65 Z843 65),(R Z4944 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1746 106),Z5592,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z6760 u108 108),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4266,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5203,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u102 Z1969 102),(R Z5830 u109 109),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u57 Z3022 57),(R (R Z6995 u28 28) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z487,(R Z4624 u109 109),Z487,Z487⟩,⟨(R Z1203 u20 20),(R (R Z5337 u29 29) u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2236 u108 108),Z6180,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3372,Z7301,Z3372,Z3372⟩⟩,⟨⟨(R Z673 u30 30),(R (R (R Z4818 u29 29) u93 93) u109 109),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1393,(R Z5481 u109 109),Z1393,Z1393⟩,⟨(R u121 Z2547 121),(R (R Z6456 u28 28) u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3575,Z7540,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,(R (R (R Z7766 u28 28) u52 52) u92 92),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z885 u20 20),(R (R (R Z4971 u29 29) u93 93) u109 109),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1779,Z5632,Z1779,Z1779⟩,⟨Z2838,(R (R Z6841 u28 28) u92 92),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z341 7),(R Z4356 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1082,(R (R Z5229 u29 29) u93 93),Z1082,Z1082⟩,⟨(R u7 Z1997 7),Z5866,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7062,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z544 u79 79),Z4735,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1224,Z5361,Z1224,Z1224⟩,⟨(R Z2264 u42 42),Z6244,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3422,(R (R (R Z7360 u28 28) u52 52) u92 92),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z714 7),(R Z4841 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1584,(R Z5503 u117 117),Z1584,Z1584⟩,⟨Z2626,Z6524,Z2626,Z2626⟩,⟨Z3641,Z7599,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3719,(R Z7682 u108 108),(R u1 Z17 1)⟩,⟨Z779,Z4884,Z779,Z779⟩,⟨(R Z1655 u92 92),(R (R Z5552 u29 29) u93 93),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2693,(R Z6616 u108 108),Z2693,Z2693⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4039,(R Z7824 u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨Z917,(R Z5021 u109 109),Z917,Z917⟩,⟨Z1822,Z5691,Z1822,Z1822⟩,⟨Z2913,Z6873,Z2913,Z2913⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4407 u29 29) u93 93) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1132 7),(R (R Z5288 u109 109) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2105 u42 42),Z6032,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u126 Z3302 126),(R (R Z7178 u28 28) u92 92),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z583,Z4778,Z583,Z583⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5423 u29 29) u93 93) u109 109),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6328,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3489,(R (R (R Z7449 u28 28) u92 92) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z35,Z3789,(R (R (R Z7737 u28 28) u92 92) u108 108),Z35⟩,⟨(R Z805 u79 79),Z4925,(R Z805 u79 79),(R Z805 u79 79)⟩,⟨(R u65 Z1703 65),(R (R Z5572 u29 29) u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u84 Z2710 84),(R Z6688 u104 104),(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u102 Z292 102),Z4193,(R Z7852 u52 52),(R u102 Z292 102)⟩,⟨(R u84 Z997 84),Z5042,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1867 u104 104),Z5802,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u121 Z2957 121),(R (R Z6961 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z465 u42 42),Z4486,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R u71 Z1171 71),Z5320,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2207,Z6120,Z2207,Z2207⟩,⟨Z3328,(R (R (R Z7253 u28 28) u92 92) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),Z4800,(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R Z1364 u28 28),Z5447,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2502 u104 104) u108 108) u110 110),Z6408,(R (R (R Z2502 u104 104) u108 108) u110 110),(R (R (R Z2502 u104 104) u108 108) u110 110)⟩,⟨Z3534,(R (R Z7484 u52 52) u108 108),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R (R Z7753 u28 28) u92 92),(R u65 Z67 65)⟩,⟨(R u65 Z851 65),Z4949,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z1753 106),(R Z5617 u109 109),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6770,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4303,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1027,Z5210,Z1027,Z1027⟩,⟨(R (R u102 Z1975 102) u110 110),Z5838,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u57 Z3032 57),(R (R (R Z6999 u28 28) u52 52) u92 92),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z503,(R Z4632 u109 109),Z503,Z503⟩,⟨(R Z1207 u20 20),(R Z5344 u109 109),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2240 u108 108),(R (R Z6196 u28 28) u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3378,Z7326,Z3378,Z3378⟩⟩,⟨⟨Z686,(R (R (R Z4822 u29 29) u93 93) u117 117),Z686,Z686⟩,⟨(R u126 Z1544 126),(R Z5485 u109 109),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6472,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3610,Z7572,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z159,Z3886,(R Z7771 u104 104),Z159⟩,⟨(R u84 Z892 84),(R (R (R Z4975 u29 29) u93 93) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1790,(R Z5639 u117 117),Z1790,Z1790⟩,⟨(R u63 Z2843 63),(R (R Z6845 u28 28) u92 92),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4374 u29 29) u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5233 u29 29) u93 93),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),Z5968,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3119 u92 92) u122 122),Z7101,(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩⟩,⟨⟨Z548,Z4739,Z548,Z548⟩,⟨Z1228,Z5385,Z1228,Z1228⟩,⟨Z2310,Z6260,Z2310,Z2310⟩,⟨Z3430,Z7377,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z722 7),(R Z4845 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R (R Z5513 u29 29) u93 93) u109 109),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R Z2637 u52 52),(R (R Z6544 u28 28) u92 92),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3647,(R Z7630 u52 52),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3663,(R (R Z7645 u28 28) u92 92),(R u1 Z4 1)⟩,⟨Z761,Z4870,Z761,Z761⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5518 u29 29) u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2646,(R (R (R Z6564 u28 28) u52 52) u92 92),Z2646,Z2646⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z3996 u29 29) u93 93),Z7781,(R u84 Z179 84)⟩,⟨(R u84 Z901 84),(R Z4983 u109 109),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1802,(R Z5672 u109 109),Z1802,Z1802⟩,⟨(R Z2874 u117 117),(R Z6851 u104 104),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4391 u29 29) u93 93) u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1114,Z5249,Z1114,Z1114⟩,⟨Z2038,Z5988,Z2038,Z2038⟩,⟨(R u126 Z3197 126),(R (R Z7131 u28 28) u92 92),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z557,Z4746,Z557,Z557⟩,⟨(R u57 Z1245 57),(R Z5394 u109 109),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2401,(R Z6280 u108 108),Z2401,Z2401⟩,⟨Z3445,(R Z7392 u108 108),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3742,(R (R (R Z7692 u28 28) u92 92) u104 104),(R u65 Z23 65)⟩,⟨Z784,(R Z4890 u117 117),Z784,Z784⟩,⟨(R u1 Z1663 1),(R (R (R Z5559 u29 29) u93 93) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2698,Z6644,Z2698,Z2698⟩⟩,⟨⟨Z247,(R (R Z4068 u29 29) u93 93),(R (R Z7833 u104 104) u108 108),Z247⟩,⟨(R Z941 u20 20),(R Z5029 u109 109),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1831,(R Z5702 u117 117),Z1831,Z1831⟩,⟨(R Z2929 u104 104),(R (R Z6879 u52 52) u108 108),(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨(R u65 Z428 65),Z4421,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1143 7),Z5296,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2125 121),Z6052,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3315 u127 127),(R Z7198 u108 108),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4784,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨Z1322,(R (R Z5428 u29 29) u93 93),Z1322,Z1322⟩,⟨(R u46 Z2455 46),Z6352,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3503,(R Z7457 u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3809,(R (R Z7742 u28 28) u92 92),(R u1 Z40 1)⟩,⟨Z811,Z4932,Z811,Z811⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5578 u29 29) u93 93),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2738,Z6708,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z308 7),Z4236,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1006 84),(R Z5051 u117 117),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1888,(R (R Z5819 u109 109) u117 117),Z1888,Z1888⟩,⟨(R u121 Z2962 121),Z6979,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u106 Z479 106),Z4506,(R u106 Z479 106),(R u106 Z479 106)⟩,⟨Z1182,(R (R Z5328 u29 29) u93 93),Z1182,Z1182⟩,⟨Z2215,Z6144,Z2215,Z2215⟩,⟨Z3341,Z7262,Z3341,Z3341⟩⟩,⟨⟨Z657,Z4807,Z657,Z657⟩,⟨Z1385,Z5452,Z1385,Z1385⟩,⟨(R u57 Z2512 57),Z6428,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3563,(R (R Z7522 u28 28) u92 92),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z87,Z3862,(R (R Z7758 u28 28) u92 92),Z87⟩,⟨Z864,Z4960,Z864,Z864⟩,⟨(R u106 Z1758 106),Z5622,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2829,(R (R Z6808 u28 28) u92 92),Z2829,Z2829⟩⟩,⟨⟨Z334,Z4321,Z334,Z334⟩,⟨(R Z1072 u117 117),(R Z5218 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1986 7),(R Z5847 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3048 121),Z7016,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z519,Z4661,Z519,Z519⟩,⟨(R u84 Z1213 84),Z5349,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2250,(R Z6216 u104 104),Z2250,Z2250⟩,⟨Z3386,(R Z7339 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R Z701 u110 110),Z4831,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1558,Z5491,Z1558,Z1558⟩,⟨Z2602,Z6492,Z2602,Z2602⟩,⟨Z3619,(R (R Z7590 u28 28) u92 92),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3690,(R (R Z7649 u28 28) u92 92),(R u1 Z9 1)⟩,⟨Z769,(R Z4876 u109 109),Z769,Z769⟩,⟨Z1640,(R (R Z5525 u29 29) u93 93),Z1640,Z1640⟩,⟨Z2655,Z6580,Z2655,Z2655⟩⟩,⟨⟨Z185,(R Z4017 u109 109),(R Z7790 u104 104),Z185⟩,⟨(R u84 Z905 84),(R Z4987 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1814,(R Z5676 u117 117),Z1814,Z1814⟩,⟨Z2878,(R Z6859 u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4396 u29 29) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1123,(R Z5254 u117 117),Z1123,Z1123⟩,⟨(R Z2053 u38 38),Z6004,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u126 Z3208 126),(R (R (R Z7135 u28 28) u52 52) u92 92),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z569 u28 28),Z4769,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u121 Z1270 121),Z5403,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u63 Z2407 63),Z6296,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3454,(R Z7418 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3776,Z7699,(R u65 Z28 65)⟩,⟨Z798,Z4895,Z798,Z798⟩,⟨(R u65 Z1689 65),(R (R (R Z5563 u29 29) u93 93) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u84 Z2702 84),(R Z6660 u108 108),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R Z270 u38 38),Z4100,(R Z7839 u108 108),(R Z270 u38 38)⟩,⟨(R u84 Z947 84),(R Z5033 u109 109),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1842 u52 52),(R (R Z5792 u109 109) u117 117),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u57 Z2945 57),Z6923,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z440,Z4443,Z440,Z440⟩,⟨(R u7 Z1149 7),(R Z5307 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z6068,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨Z3320,Z7221,Z3320,Z3320⟩⟩,⟨⟨(R Z620 u29 29),Z4790,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R Z1338 u92 92) u122 122),Z5436,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2461,Z6368,Z2461,Z2461⟩,⟨Z3519,(R Z7475 u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3826,(R (R (R Z7746 u28 28) u52 52) u92 92),(R u1 Z44 1)⟩,⟨(R u1 Z823 1),Z4939,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1741,(R (R Z5584 u29 29) u93 93),Z1741,Z1741⟩,⟨(R (R Z2744 u54 54) u61 61),Z6742,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),Z4253,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1015 84),Z5199,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1897,(R Z5825 u109 109),Z1897,Z1897⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6990 u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u106 Z484 106),Z4599,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1197,(R (R Z5334 u29 29) u93 93),Z1197,Z1197⟩,⟨Z2232,Z6168,Z2232,Z2232⟩,⟨Z3355,(R (R Z7283 u104 104) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4813 u29 29) u93 93),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R Z1390 u92 92),Z5476,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u121 Z2535 121),(R Z6444 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3570,(R (R (R Z7527 u28 28) u92 92) u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3868,(R (R (R Z7763 u28 28) u92 92) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z882,(R (R Z4966 u29 29) u93 93),Z882,Z882⟩,⟨Z1771,(R (R Z5628 u109 109) u117 117),Z1771,Z1771⟩,⟨(R u63 Z2833 63),Z6833,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 Z338 7),Z4345,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1076,(R (R Z5226 u29 29) u93 93),Z1076,Z1076⟩,⟨(R u7 Z1993 7),Z5854,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3069 u127 127),Z7026,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z540 u79 79),Z4683,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u84 Z1220 84),Z5357,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2260,Z6232,Z2260,Z2260⟩,⟨Z3413,(R (R Z7356 u28 28) u92 92),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z707 7),Z4835,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u63 Z1563 63),Z5496,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R Z2612 u122 122),Z6512,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3635,(R (R Z7594 u28 28) u92 92),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3696,(R Z7658 u52 52),(R u1 Z14 1)⟩,⟨Z774,(R Z4880 u109 109),Z774,Z774⟩,⟨Z1652,(R (R Z5529 u29 29) u93 93),Z1652,Z1652⟩,⟨Z2661,(R Z6596 u52 52),Z2661,Z2661⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4033 u117 117),(R Z7796 u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨Z909,(R Z4994 u109 109),Z909,Z909⟩,⟨Z1818,(R Z5685 u109 109),Z1818,Z1818⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6869 u104 104),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4403 u29 29) u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1127,Z5280,Z1127,Z1127⟩,⟨(R u57 Z2095 57),Z6020,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7158 u104 104),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z573,Z4775,Z573,Z573⟩,⟨(R Z1282 u93 93),(R (R Z5418 u29 29) u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2423,(R (R Z6312 u28 28) u92 92),Z2423,Z2423⟩,⟨Z3472,(R (R Z7446 u28 28) u92 92),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3784,(R (R Z7734 u28 28) u92 92),(R u65 Z32 65)⟩,⟨Z802,Z4922,Z802,Z802⟩,⟨(R u65 Z1698 65),(R (R (R Z5568 u29 29) u93 93) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u84 Z2707 84),(R (R Z6676 u104 104) u108 108),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4108 u117 117),(R Z7847 u104 104),(R u102 Z289 102)⟩,⟨Z958,(R Z5038 u117 117),Z958,Z958⟩,⟨Z1860,Z5797,Z1860,Z1860⟩,⟨(R u121 Z2954 121),Z6940,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z452,(R Z4455 u117 117),Z452,Z452⟩,⟨(R u71 Z1165 71),Z5315,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2194,Z6100,Z2194,Z2194⟩,⟨Z3325,(R (R Z7250 u28 28) u92 92),Z3325,Z3325⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z4794,(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨Z1358,Z5440,Z1358,Z1358⟩,⟨Z2472,Z6392,Z2472,Z2472⟩,⟨Z3528,(R Z7480 u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R (R (R Z7750 u28 28) u92 92) u108 108),(R u65 Z64 65)⟩,⟨(R u65 Z845 65),Z4945,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5593,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u126 Z2813 126),Z6764,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4277,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5205,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R Z5832 u109 109) u117 117),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R (R Z6996 u28 28) u92 92) u104 104),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z493,(R Z4625 u109 109),Z493,Z493⟩,⟨(R Z1204 u20 20),(R (R Z5338 u29 29) u93 93),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R Z2237 u108 108),Z6184,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3373,(R Z7302 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z679,(R (R Z4819 u29 29) u93 93),Z679,Z679⟩,⟨(R u126 Z1539 126),(R Z5482 u109 109),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2548 121),Z6460,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3579,Z7546,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3882,(R (R Z7767 u28 28) u92 92),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z887 u20 20),(R (R Z4972 u29 29) u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1782,(R Z5634 u117 117),Z1782,Z1782⟩,⟨(R u63 Z2839 63),(R (R Z6842 u28 28) u92 92),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z342 7),Z4359,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1088,(R (R Z5230 u29 29) u93 93),Z1088,Z1088⟩,⟨(R u71 Z2016 71),(R Z5869 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7072 u28 28) u92 92),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z545 u79 79),Z4736,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u84 Z1225 84),(R Z5382 u109 109),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u46 Z2297 46),Z6248,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3425,Z7364,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z716 7),Z4842,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1600 u79 79) u93 93),Z5506,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2632,(R Z6528 u52 52),Z2632,Z2632⟩,⟨Z3642,(R Z7603 u52 52),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3725,(R (R Z7688 u28 28) u92 92),(R u1 Z18 1)⟩,⟨Z780,(R Z4885 u117 117),Z780,Z780⟩,⟨Z1656,(R (R Z5553 u29 29) u93 93),Z1656,Z1656⟩,⟨Z2694,Z6628,Z2694,Z2694⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4044,(R (R Z7825 u52 52) u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨Z932,Z5022,Z932,Z932⟩,⟨Z1823,(R Z5694 u117 117),Z1823,Z1823⟩,⟨(R Z2925 u104 104),(R (R Z6874 u104 104) u108 108),(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4408 u29 29) u93 93) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1135 7),(R Z5289 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6036,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u126 Z3303 126),Z7182,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z593 u92 92),Z4779,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5424 u29 29) u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R Z6332 u104 104),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3491,(R (R Z7450 u28 28) u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3801,(R (R Z7738 u28 28) u92 92),(R u1 Z36 1)⟩,⟨(R Z806 u79 79),Z4928,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u65 Z1704 65),(R (R (R Z5573 u29 29) u93 93) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u84 Z2711 84),(R Z6692 u108 108),(R u84 Z2711 84),(R u84 Z2711 84)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4197 u29 29) u93 93),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u84 Z999 84),(R Z5043 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5803 u117 117),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u121 Z2958 121),Z6965,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u106 Z470 106),Z4487,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u71 Z1172 71),Z5321,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2210,Z6124,Z2210,Z2210⟩,⟨Z3333,(R (R Z7254 u28 28) u92 92),Z3333,Z3333⟩⟩,⟨⟨Z652,Z4801,Z652,Z652⟩,⟨(R Z1365 u28 28),Z5448,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2503 u108 108) u110 110),(R (R Z6412 u28 28) u92 92),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3545,(R Z7486 u52 52),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,(R (R (R Z7754 u28 28) u92 92) u104 104),(R u65 Z68 65)⟩,⟨(R u65 Z853 65),(R (R Z4952 u29 29) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1754,Z5618,Z1754,Z1754⟩,⟨Z2825,Z6773,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z328 71),Z4308,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1044 u29 29),Z5213,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),Z5840,(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R u57 Z3033 57),(R (R Z7000 u28 28) u92 92),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z514,(R (R Z4633 u109 109) u117 117),Z514,Z514⟩,⟨(R Z1208 u20 20),Z5345,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2241,Z6200,Z2241,Z2241⟩,⟨Z3380,(R Z7327 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z689,(R (R Z4823 u29 29) u93 93),Z689,Z689⟩,⟨(R u126 Z1545 126),(R Z5486 u109 109),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6476 u104 104),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3613,(R (R Z7578 u28 28) u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3976,(R Z7777 u104 104),(R Z162 u20 20)⟩,⟨(R u84 Z894 84),(R (R Z4976 u29 29) u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1791,Z5640,Z1791,Z1791⟩,⟨Z2848,(R (R (R Z6846 u28 28) u52 52) u92 92),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4375 u29 29) u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1103,Z5235,Z1103,Z1103⟩,⟨(R u71 Z2022 71),Z5972,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3120 u92 92) u108 108) u122 122),(R (R Z7108 u28 28) u92 92),(R (R (R Z3120 u92 92) u108 108) u122 122),(R (R (R Z3120 u92 92) u108 108) u122 122)⟩⟩,⟨⟨Z550,Z4742,Z550,Z550⟩,⟨Z1232,Z5387,Z1232,Z1232⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6264,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3433,(R Z7379 u108 108),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z723 7),Z4846,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R Z5514 u29 29) u93 93),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R Z2638 u52 52),(R (R Z6548 u28 28) u92 92),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3649,(R (R Z7633 u28 28) u92 92),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3665,(R (R Z7646 u28 28) u92 92),(R u1 Z5 1)⟩,⟨Z764,Z4871,Z764,Z764⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5519 u29 29) u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2647,(R (R Z6568 u28 28) u92 92),Z2647,Z2647⟩⟩,⟨⟨(R u84 Z181 84),Z3997,(R Z7782 u104 104),(R u84 Z181 84)⟩,⟨(R u84 Z902 84),Z4984,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1805,Z5673,Z1805,Z1805⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6852 u108 108),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R Z386 u104 104),(R (R (R Z4392 u29 29) u93 93) u109 109),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1118,(R Z5250 u109 109),Z1118,Z1118⟩,⟨Z2047,(R (R Z5992 u28 28) u92 92),Z2047,Z2047⟩,⟨(R u126 Z3199 126),(R (R (R Z7132 u28 28) u92 92) u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z559,(R Z4747 u117 117),Z559,Z559⟩,⟨(R u57 Z1250 57),(R Z5395 u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2402,Z6284,Z2402,Z2402⟩,⟨Z3446,Z7405,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3754,(R (R (R Z7693 u28 28) u92 92) u108 108),(R u65 Z25 65)⟩,⟨Z795,Z4891,Z795,Z795⟩,⟨(R u1 Z1666 1),(R (R (R Z5560 u29 29) u93 93) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u84 Z2699 84),(R Z6648 u52 52),(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨Z259,Z4088,(R Z7834 u104 104),Z259⟩,⟨(R Z942 u20 20),(R Z5030 u109 109),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1833,(R Z5789 u109 109),Z1833,Z1833⟩,⟨(R Z2930 u104 104),Z6895,(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨(R u65 Z430 65),Z4422,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1145 7),(R Z5299 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u106 Z2171 106),Z6056,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3317,Z7209,Z3317,Z3317⟩⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R (R Z4785 u29 29) u93 93),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨Z1331,(R (R Z5429 u29 29) u93 93),Z1331,Z1331⟩,⟨(R u46 Z2456 46),Z6356,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3505,Z7458,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3821,(R (R (R Z7743 u28 28) u92 92) u104 104),(R u1 Z41 1)⟩,⟨(R u1 Z814 1),(R Z4933 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1736 u42 42),(R (R Z5579 u29 29) u93 93),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6712 u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4237 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1008 84),Z5193,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1893 u38 38),(R Z5820 u109 109),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2963 121),(R Z6980 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z480,Z4508,Z480,Z480⟩,⟨Z1184,(R (R Z5331 u29 29) u93 93),Z1184,Z1184⟩,⟨Z2226,Z6148,Z2226,Z2226⟩,⟨Z3351,(R Z7268 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u46 Z659 46),Z4808,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1386,(R Z5473 u109 109),Z1386,Z1386⟩,⟨(R u57 Z2515 57),(R Z6432 u104 104),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3564,(R (R Z7524 u28 28) u92 92),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3863,(R (R (R (R Z7759 u28 28) u92 92) u104 104) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z869,Z4961,Z869,Z869⟩,⟨Z1765,(R Z5625 u109 109),Z1765,Z1765⟩,⟨(R u63 Z2830 63),Z6812,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z335 7),Z4322,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5219,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1987 7),(R Z5848 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3058 121),(R Z7018 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z522,Z4665,Z522,Z522⟩,⟨(R u84 Z1215 84),Z5354,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2251,(R Z6220 u108 108),Z2251,Z2251⟩,⟨Z3388,Z7340,Z3388,Z3388⟩⟩,⟨⟨(R Z702 u110 110),Z4832,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1559,Z5492,Z1559,Z1559⟩,⟨(R Z2607 u122 122),(R (R Z6496 u28 28) u92 92),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3620,(R (R Z7591 u28 28) u92 92),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3691,(R (R (R Z7650 u28 28) u52 52) u92 92),(R u1 Z10 1)⟩,⟨Z770,(R Z4877 u109 109),Z770,Z770⟩,⟨Z1641,(R (R Z5526 u29 29) u93 93),Z1641,Z1641⟩,⟨Z2658,(R Z6584 u104 104),Z2658,Z2658⟩⟩,⟨⟨(R u84 Z186 84),(R Z4020 u109 109),(R Z7791 u108 108),(R u84 Z186 84)⟩,⟨(R u84 Z906 84),Z4988,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1815,Z5678,Z1815,Z1815⟩,⟨Z2888,Z6863,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4399 u29 29) u93 93),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1124,(R Z5277 u109 109),Z1124,Z1124⟩,⟨(R Z2054 u38 38),Z6008,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z7139,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4770 u29 29) u93 93),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u121 Z1271 121),Z5405,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u63 Z2413 63),Z6300,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3469,Z7428,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3778,(R Z7703 u52 52),(R u65 Z29 65)⟩,⟨Z799,Z4896,Z799,Z799⟩,⟨(R u65 Z1692 65),(R (R (R Z5564 u29 29) u93 93) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2704,Z6664,Z2704,Z2704⟩⟩,⟨⟨(R Z271 u38 38),Z4104,(R (R Z7843 u104 104) u108 108),(R Z271 u38 38)⟩,⟨(R u84 Z948 84),(R Z5034 u109 109),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1847,(R Z5793 u109 109),Z1847,Z1847⟩,⟨(R u57 Z2946 57),Z6926,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z441,Z4447,Z441,Z441⟩,⟨(R u71 Z1158 71),Z5310,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6076,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3321,Z7232,Z3321,Z3321⟩⟩,⟨⟨Z621,(R Z4791 u109 109),Z621,Z621⟩,⟨(R Z1339 u122 122),Z5437,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2463,Z6376,Z2463,Z2463⟩,⟨Z3521,Z7476,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3827,(R (R Z7747 u28 28) u92 92),(R u1 Z45 1)⟩,⟨(R u1 Z825 1),Z4940,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5589,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R Z2745 u61 61),(R (R Z6754 u28 28) u92 92),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4259 u29 29) u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5200 u109 109),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5828 u109 109) u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z3020 57),(R (R Z6992 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u106 Z485 106),Z4603,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1198,(R (R Z5335 u29 29) u93 93),Z1198,Z1198⟩,⟨Z2233,Z6172,Z2233,Z2233⟩,⟨Z3357,(R Z7287 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4814 u29 29) u93 93),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R Z1391 u92 92),(R Z5477 u117 117),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u121 Z2541 121),Z6448,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3572,(R (R (R Z7529 u28 28) u52 52) u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3875,(R (R (R (R Z7764 u28 28) u52 52) u92 92) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨Z883,(R (R Z4967 u29 29) u93 93),Z883,Z883⟩,⟨Z1773,(R Z5629 u109 109),Z1773,Z1773⟩,⟨(R u63 Z2836 63),(R (R Z6839 u28 28) u92 92),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z339 7),Z4347,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1077,(R (R (R Z5227 u29 29) u93 93) u109 109),Z1077,Z1077⟩,⟨(R u7 Z1995 7),(R Z5857 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3071,(R Z7031 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R Z541 u79 79),(R Z4693 u117 117),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u84 Z1221 84),Z5358,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2261,Z6236,Z2261,Z2261⟩,⟨Z3415,(R (R (R Z7358 u28 28) u92 92) u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z710 7),Z4836,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u63 Z1571 63),(R Z5499 u117 117),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2613,(R Z6516 u104 104),Z2613,Z2613⟩,⟨Z3637,(R (R (R Z7595 u28 28) u52 52) u92 92),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3703,(R Z7674 u108 108),(R u1 Z15 1)⟩,⟨Z775,(R Z4881 u109 109),Z775,Z775⟩,⟨(R Z1653 u92 92),(R (R Z5530 u29 29) u93 93),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2663,Z6600,Z2663,Z2663⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4035 u117 117),(R Z7806 u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨Z910,Z4995,Z910,Z910⟩,⟨Z1819,Z5687,Z1819,Z1819⟩,⟨Z2905,(R Z6870 u108 108),Z2905,Z2905⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4404 u29 29) u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1128,(R Z5285 u109 109),Z1128,Z1128⟩,⟨(R u57 Z2097 57),(R Z6024 u52 52),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7161 u52 52),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z574,(R Z4776 u109 109),Z574,Z574⟩,⟨Z1288,(R (R Z5419 u29 29) u93 93),Z1288,Z1288⟩,⟨Z2432,Z6316,Z2432,Z2432⟩,⟨Z3475,(R (R Z7447 u28 28) u92 92),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3786,(R (R Z7735 u28 28) u92 92),(R u65 Z33 65)⟩,⟨Z803,(R (R Z4923 u29 29) u93 93),Z803,Z803⟩,⟨(R u65 Z1700 65),(R (R Z5569 u29 29) u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u84 Z2708 84),(R Z6680 u104 104),(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨Z290,Z4112,(R (R Z7849 u52 52) u108 108),Z290⟩,⟨Z961,Z5039,Z961,Z961⟩,⟨(R (R Z1865 u104 104) u108 108),Z5799,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u121 Z2955 121),Z6953,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z454,Z4480,Z454,Z454⟩,⟨(R u71 Z1167 71),Z5318,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2196,Z6104,Z2196,Z2196⟩,⟨Z3326,(R (R Z7251 u28 28) u92 92),Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),Z4796,(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨Z1359,Z5445,Z1359,Z1359⟩,⟨Z2490,Z6400,Z2490,Z2490⟩,⟨Z3530,(R (R Z7481 u52 52) u104 104),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3833,(R (R Z7751 u28 28) u92 92),(R u65 Z65 65)⟩,⟨(R u65 Z847 65),Z4946,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1750 102),(R Z5594 u117 117),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6766,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4293,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R u84 Z1022 84) u92 92),(R (R Z5208 u29 29) u93 93),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R Z5833 u109 109) u117 117),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R (R Z6997 u28 28) u92 92) u108 108),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z497,(R Z4627 u109 109),Z497,Z497⟩,⟨(R Z1205 u20 20),Z5340,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2238 u108 108),Z6188,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3375,(R Z7303 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z680,(R (R Z4820 u29 29) u93 93),Z680,Z680⟩,⟨(R u126 Z1541 126),(R Z5483 u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2556 u117 117),Z6464,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3608,(R Z7555 u52 52),Z3608,Z3608⟩⟩⟩,⟨⟨⟨Z141,Z3883,(R (R (R Z7768 u28 28) u52 52) u92 92),Z141⟩,⟨(R Z888 u20 20),(R (R Z4973 u29 29) u93 93),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1787,Z5636,Z1787,Z1787⟩,⟨(R u63 Z2840 63),(R (R (R Z6843 u28 28) u92 92) u104 104),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4371 u29 29) u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z5231 u29 29) u93 93) u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),Z5956,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7076,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z546,(R (R Z4737 u29 29) u93 93),Z546,Z546⟩,⟨(R u84 Z1226 84),Z5383,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u46 Z2299 46),Z6252,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3427,(R Z7366 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z719 7),Z4843,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R Z5509 u29 29) u93 93),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R Z2634 u52 52),Z6532,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3644,(R Z7619 u108 108),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3727,(R (R Z7689 u28 28) u92 92),(R u65 Z20 65)⟩,⟨Z781,Z4886,Z781,Z781⟩,⟨(R Z1657 u92 92),(R (R Z5554 u29 29) u93 93),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨Z2695,Z6632,Z2695,Z2695⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4055,(R Z7827 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z935,Z5023,Z935,Z935⟩,⟨Z1825,Z5696,Z1825,Z1825⟩,⟨Z2926,(R Z6875 u104 104),Z2926,Z2926⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4411 u29 29) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1137 7),(R Z5290 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6040,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 Z3304 126),(R Z7184 u108 108),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4780 u117 117),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5425 u29 29) u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6340,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3498,(R (R (R Z7451 u28 28) u52 52) u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3803,(R (R (R Z7739 u28 28) u52 52) u92 92),(R u1 Z37 1)⟩,⟨(R Z807 u79 79),(R Z4929 u109 109),(R Z807 u79 79),(R Z807 u79 79)⟩,⟨Z1712,(R (R Z5574 u29 29) u93 93),Z1712,Z1712⟩,⟨(R u84 Z2712 84),(R (R Z6696 u52 52) u108 108),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨Z294,(R (R Z4199 u29 29) u93 93),Z294,Z294⟩,⟨(R u84 Z1000 84),Z5044,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5804,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u121 Z2959 121),(R (R Z6972 u28 28) u92 92),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u106 Z473 106),Z4488,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u71 Z1174 71),Z5322,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2212,Z6128,Z2212,Z2212⟩,⟨Z3335,(R (R (R Z7255 u28 28) u52 52) u92 92),Z3335,Z3335⟩⟩,⟨⟨Z653,Z4804,Z653,Z653⟩,⟨Z1378,Z5449,Z1378,Z1378⟩,⟨(R (R Z2504 u104 104) u110 110),Z6416,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3546,(R (R Z7491 u28 28) u92 92),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3859,(R (R (R Z7755 u28 28) u92 92) u108 108),(R u65 Z69 65)⟩,⟨(R u65 Z854 65),Z4954,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5619,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2826,(R Z6774 u104 104),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4313 u29 29) u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1046,Z5215,Z1046,Z1046⟩,⟨Z1977,Z5841,Z1977,Z1977⟩,⟨(R u57 Z3034 57),Z7003,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z515,(R (R Z4636 u109 109) u117 117),Z515,Z515⟩,⟨(R u84 Z1209 84),Z5346,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2247,Z6204,Z2247,Z2247⟩,⟨Z3382,(R (R Z7333 u28 28) u92 92),Z3382,Z3382⟩⟩,⟨⟨Z690,(R (R Z4824 u29 29) u93 93),Z690,Z690⟩,⟨(R u126 Z1546 126),Z5488,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6480 u108 108),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3615,Z7582,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z163,Z3984,(R Z7778 u108 108),Z163⟩,⟨Z895,(R (R Z4977 u29 29) u93 93),Z895,Z895⟩,⟨Z1794,(R Z5643 u117 117),Z1794,Z1794⟩,⟨Z2858,Z6848,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4387 u29 29) u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1105,Z5238,Z1105,Z1105⟩,⟨(R u71 Z2023 71),Z5976,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3121 u92 92) u108 108) u122 122),Z7112,(R (R (R Z3121 u92 92) u108 108) u122 122),(R (R (R Z3121 u92 92) u108 108) u122 122)⟩⟩,⟨⟨Z551,(R Z4743 u109 109),Z551,Z551⟩,⟨Z1235,(R Z5390 u109 109),Z1235,Z1235⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6268,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3437,(R Z7383 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z725 7),Z4847,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1606,(R (R Z5515 u29 29) u93 93),Z1606,Z1606⟩,⟨Z2642,(R (R (R Z6552 u28 28) u92 92) u104 104),Z2642,Z2642⟩,⟨Z3651,Z7637,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3668,(R (R (R Z7647 u28 28) u92 92) u104 104),(R u1 Z6 1)⟩,⟨Z765,(R Z4872 u117 117),Z765,Z765⟩,⟨Z1634,(R (R Z5523 u29 29) u93 93),Z1634,Z1634⟩,⟨Z2649,Z6572,Z2649,Z2649⟩⟩,⟨⟨(R u84 Z183 84),Z4004,(R (R Z7787 u104 104) u108 108),(R u84 Z183 84)⟩,⟨(R u84 Z903 84),Z4985,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1808,Z5674,Z1808,Z1808⟩,⟨(R Z2876 u127 127),Z6857,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z387,(R (R Z4393 u29 29) u93 93),Z387,Z387⟩,⟨Z1119,Z5251,Z1119,Z1119⟩,⟨Z2048,Z5996,Z2048,Z2048⟩,⟨(R u126 Z3201 126),(R (R (R Z7133 u28 28) u92 92) u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z561,Z4748,Z561,Z561⟩,⟨(R u57 Z1251 57),Z5397,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2403,(R Z6288 u52 52),Z2403,Z2403⟩,⟨Z3447,(R (R Z7413 u28 28) u92 92),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3756,(R (R Z7694 u28 28) u92 92),(R u65 Z26 65)⟩,⟨Z796,Z4892,Z796,Z796⟩,⟨(R u1 Z1668 1),(R (R (R Z5561 u29 29) u93 93) u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2700,Z6652,Z2700,Z2700⟩⟩,⟨⟨Z268,(R Z4092 u109 109),(R Z7836 u104 104),Z268⟩,⟨Z943,(R Z5031 u109 109),Z943,Z943⟩,⟨Z1836,(R Z5790 u109 109),Z1836,Z1836⟩,⟨(R u57 Z2939 57),Z6911,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4439 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1146 7),(R Z5303 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z6060,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3318,(R Z7211 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z599,Z4786,Z599,Z599⟩,⟨(R (R Z1336 u92 92) u122 122),Z5431,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R u46 Z2458 46),Z6360,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3506,Z7468,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R (R (R Z7744 u28 28) u92 92) u108 108),(R u1 Z42 1)⟩,⟨(R u1 Z817 1),Z4937,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1739 102),(R (R (R Z5581 u29 29) u93 93) u117 117),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6725,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4240 u117 117),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u84 Z1009 84),(R (R Z5194 u29 29) u93 93),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1894 u38 38),(R Z5821 u109 109),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6981,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u106 Z481 106),(R Z4592 u109 109),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1191,(R (R (R Z5332 u29 29) u93 93) u109 109),Z1191,Z1191⟩,⟨Z2228,(R Z6152 u104 104),Z2228,Z2228⟩,⟨Z3352,(R Z7274 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u46 Z661 46),(R Z4809 u117 117),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R Z1388 u92 92),Z5474,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u57 Z2518 57),(R Z6436 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3566,(R (R Z7525 u28 28) u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3864,(R (R (R (R Z7761 u28 28) u52 52) u92 92) u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨Z871,(R Z4962 u117 117),Z871,Z871⟩,⟨Z1767,(R Z5626 u109 109),Z1767,Z1767⟩,⟨Z2831,Z6823,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z336 7),Z4323,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5222 u29 29) u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1990 7),Z5850,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3059 121),(R Z7022 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z529,Z4668,Z529,Z529⟩,⟨Z1217,(R Z5355 u109 109),Z1217,Z1217⟩,⟨Z2252,Z6224,Z2252,Z2252⟩,⟨Z3390,Z7347,Z3390,Z3390⟩⟩,⟨⟨(R Z703 u110 110),Z4833,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u63 Z1560 63),Z5494,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2608 u122 122),Z6500,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3632,(R (R (R Z7592 u28 28) u92 92) u104 104),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3692,(R (R Z7651 u28 28) u92 92),(R u1 Z12 1)⟩,⟨Z771,(R Z4878 u109 109),Z771,Z771⟩,⟨Z1642,(R (R Z5527 u29 29) u93 93),Z1642,Z1642⟩,⟨Z2659,(R Z6588 u108 108),Z2659,Z2659⟩⟩,⟨⟨(R u84 Z187 84),Z4024,(R (R Z7792 u52 52) u108 108),(R u84 Z187 84)⟩,⟨Z907,Z4989,Z907,Z907⟩,⟨Z1816,(R Z5680 u109 109),Z1816,Z1816⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6866,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4400 u29 29) u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1125,Z5278,Z1125,Z1125⟩,⟨Z2055,(R Z6012 u104 104),Z2055,Z2055⟩,⟨(R u63 Z3231 63),Z7152,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z571 u28 28),Z4771,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u121 Z1276 121),Z5409,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u63 Z2418 63),Z6304,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3470,Z7438,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3780,Z7712,(R u65 Z30 65)⟩,⟨Z800,(R Z4898 u117 117),Z800,Z800⟩,⟨(R u65 Z1694 65),(R (R Z5566 u29 29) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u84 Z2705 84),(R Z6668 u52 52),(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨Z287,(R Z4105 u117 117),(R (R (R Z7844 u52 52) u104 104) u108 108),Z287⟩,⟨(R u84 Z950 84),Z5036,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1848,(R Z5794 u109 109),Z1848,Z1848⟩,⟨(R u57 Z2947 57),Z6929,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z443,Z4448,Z443,Z443⟩,⟨(R u71 Z1161 71),(R (R Z5313 u29 29) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z6080,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3322,Z7242,Z3322,Z3322⟩⟩,⟨⟨(R Z623 u29 29),Z4792,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R (R Z1340 u92 92) u122 122),Z5438,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨(R u46 Z2467 46),Z6380,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3522,(R Z7477 u52 52),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3828,(R (R Z7748 u28 28) u92 92),(R u65 Z62 65)⟩,⟨(R u65 Z840 65),Z4943,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1744 102),Z5591,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u126 Z2809 126),Z6758,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4265,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R u84 Z1018 84) u92 92),Z5202,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u102 Z1957 102),(R Z5829 u109 109),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z3021 57),(R (R Z6994 u28 28) u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u106 Z486 106),(R Z4621 u109 109),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1202,(R (R (R Z5336 u29 29) u93 93) u117 117),Z1202,Z1202⟩,⟨Z2234,Z6176,Z2234,Z2234⟩,⟨Z3359,(R (R Z7288 u52 52) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4817 u29 29) u93 93),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1392 u92 92),Z5478,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u121 Z2542 121),Z6452,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3574,Z7533,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3880,(R (R (R Z7765 u28 28) u92 92) u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨Z884,(R (R Z4970 u29 29) u93 93),Z884,Z884⟩,⟨Z1777,(R Z5630 u109 109),Z1777,Z1777⟩,⟨Z2837,(R (R Z6840 u28 28) u92 92),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z340 7),Z4352,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1079,(R (R Z5228 u29 29) u93 93),Z1079,Z1079⟩,⟨(R u7 Z1996 7),(R Z5864 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7043 u28 28) u92 92),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z543,(R Z4709 u117 117),Z543,Z543⟩,⟨Z1223,Z5360,Z1223,Z1223⟩,⟨Z2262,Z6240,Z2262,Z2262⟩,⟨Z3417,(R (R Z7359 u28 28) u92 92),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z713 7),Z4840,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1574 u29 29),Z5500,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2625,(R Z6520 u108 108),Z2625,Z2625⟩,⟨Z3639,(R (R Z7596 u28 28) u92 92),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3716,(R Z7679 u104 104),(R u1 Z16 1)⟩,⟨Z777,Z4883,Z777,Z777⟩,⟨(R Z1654 u92 92),(R (R (R Z5551 u29 29) u93 93) u109 109),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2665,Z6604,Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4036 u117 117),(R (R Z7808 u104 104) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z915,(R Z4998 u117 117),Z915,Z915⟩,⟨Z1820,(R Z5689 u117 117),Z1820,Z1820⟩,⟨Z2911,Z6871,Z2911,Z2911⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4406 u29 29) u93 93) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1129,(R Z5287 u109 109),Z1129,Z1129⟩,⟨(R u57 Z2099 57),Z6028,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3301 126),Z7162,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z577,Z4777,Z577,Z577⟩,⟨Z1296,(R (R Z5422 u29 29) u93 93),Z1296,Z1296⟩,⟨(R (R Z2449 u79 79) u109 109),Z6324,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3488,(R (R (R Z7448 u28 28) u92 92) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3787,(R (R (R Z7736 u28 28) u92 92) u104 104),(R u65 Z34 65)⟩,⟨Z804,Z4924,Z804,Z804⟩,⟨(R u65 Z1701 65),(R (R Z5570 u29 29) u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2709,(R (R Z6684 u52 52) u104 104),Z2709,Z2709⟩⟩,⟨⟨(R u102 Z291 102),Z4116,(R Z7850 u108 108),(R u102 Z291 102)⟩,⟨Z969,Z5040,Z969,Z969⟩,⟨(R (R Z1866 u104 104) u108 108),Z5800,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u121 Z2956 121),(R Z6957 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z462 u42 42),Z4485,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u71 Z1169 71),(R Z5319 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2198,Z6112,Z2198,Z2198⟩,⟨Z3327,(R (R (R Z7252 u28 28) u92 92) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z4799 u29 29) u93 93),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R Z1363 u28 28),(R Z5446 u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u110 110),Z6404,(R (R (R Z2501 u104 104) u108 108) u110 110),(R (R (R Z2501 u104 104) u108 108) u110 110)⟩,⟨Z3531,(R Z7483 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3835,(R (R (R Z7752 u28 28) u52 52) u92 92),(R u65 Z66 65)⟩,⟨(R u65 Z849 65),Z4947,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1752 106),Z5595,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u126 Z2816 126),(R (R Z6769 u28 28) u92 92),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4301,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1023,Z5209,Z1023,Z1023⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),(R Z5835 u109 109),(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z6998 u28 28) u92 92),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z500,(R Z4628 u109 109),Z500,Z500⟩,⟨Z1206,Z5343,Z1206,Z1206⟩,⟨(R Z2239 u108 108),Z6192,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3376,(R (R Z7322 u28 28) u92 92),Z3376,Z3376⟩⟩,⟨⟨Z683,(R (R Z4821 u29 29) u93 93),Z683,Z683⟩,⟨(R u126 Z1542 126),(R (R Z5484 u109 109) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2560,Z6468,Z2560,Z2560⟩,⟨Z3609,(R (R Z7568 u28 28) u92 92),Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z156,Z3884,Z7769,Z156⟩,⟨(R u84 Z891 84),(R (R Z4974 u29 29) u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1788,Z5638,Z1788,Z1788⟩,⟨(R u63 Z2842 63),(R (R (R Z6844 u28 28) u92 92) u108 108),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4373 u29 29) u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5232 u29 29) u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),Z5964,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3118 u108 108) u122 122),(R (R Z7097 u28 28) u92 92),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z547,Z4738,Z547,Z547⟩,⟨(R u84 Z1227 84),Z5384,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u46 Z2304 46),(R (R Z6256 u28 28) u92 92),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3428,Z7367,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z720 7),Z4844,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R Z5512 u29 29) u93 93),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R Z2635 u52 52),(R (R Z6536 u28 28) u92 92),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3645,(R Z7627 u108 108),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,(R (R Z7690 u28 28) u92 92),(R u65 Z21 65)⟩,⟨Z782,Z4887,Z782,Z782⟩,⟨(R Z1658 u92 92),(R (R (R Z5555 u29 29) u93 93) u117 117),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R u84 Z2696 84),(R Z6636 u104 104),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4065 u29 29) u93 93),(R (R Z7828 u52 52) u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z938 u20 20),Z5024,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1827,(R Z5698 u117 117),Z1827,Z1827⟩,⟨(R Z2927 u104 104),(R (R Z6876 u52 52) u104 104),(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4415 u29 29) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1139 7),Z5293,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6044,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u126 Z3305 126),(R (R Z7192 u28 28) u92 92),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z4781,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5426 u29 29) u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R Z6344 u52 52),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3500,Z7455,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3805,(R (R Z7740 u28 28) u92 92),(R u1 Z38 1)⟩,⟨(R Z808 u79 79),Z4930,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1715,(R (R Z5575 u29 29) u93 93),Z1715,Z1715⟩,⟨Z2713,(R Z6700 u108 108),Z2713,Z2713⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4200 u29 29) u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1002 84),(R Z5047 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1871,(R Z5817 u109 109),Z1871,Z1871⟩,⟨(R u121 Z2960 121),Z6973,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4492,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u71 Z1175 71),Z5324,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2213,(R (R Z6132 u28 28) u92 92),Z2213,Z2213⟩,⟨Z3337,Z7258,Z3337,Z3337⟩⟩,⟨⟨Z654,(R Z4805 u109 109),Z654,Z654⟩,⟨Z1379,(R Z5450 u117 117),Z1379,Z1379⟩,⟨(R (R (R Z2506 u104 104) u108 108) u110 110),Z6420,(R (R (R Z2506 u104 104) u108 108) u110 110),(R (R (R Z2506 u104 104) u108 108) u110 110)⟩,⟨Z3547,(R Z7510 u52 52),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,(R (R Z7756 u28 28) u92 92),(R u65 Z70 65)⟩,⟨(R u65 Z856 65),Z4957,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5620,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u63 Z2827 63),(R (R Z6783 u28 28) u92 92),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4315 u29 29) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1047 u29 29),Z5216,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u7 Z1981 7),(R Z5843 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3046 121),(R Z7007 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z517,(R Z4644 u109 109),Z517,Z517⟩,⟨Z1210,Z5347,Z1210,Z1210⟩,⟨Z2248,Z6208,Z2248,Z2248⟩,⟨Z3384,Z7337,Z3384,Z3384⟩⟩,⟨⟨Z692,Z4829,Z692,Z692⟩,⟨(R Z1547 u93 93),Z5489,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6484,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3616,(R (R Z7588 u28 28) u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3988,Z7779,(R Z164 u20 20)⟩,⟨Z897,Z4979,Z897,Z897⟩,⟨Z1796,Z5644,Z1796,Z1796⟩,⟨(R (R Z2872 u117 117) u127 127),Z6849,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4388 u29 29) u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1108,Z5240,Z1108,Z1108⟩,⟨(R Z2024 u104 104),Z5980,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R (R Z3123 u92 92) u108 108) u122 122),(R (R Z7128 u28 28) u92 92),(R (R (R Z3123 u92 92) u108 108) u122 122),(R (R (R Z3123 u92 92) u108 108) u122 122)⟩⟩,⟨⟨Z553,Z4744,Z553,Z553⟩,⟨(R u57 Z1239 57),(R Z5391 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6272,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3441,(R (R Z7388 u104 104) u108 108),Z3441,Z3441⟩⟩,⟨⟨Z758,(R Z4868 u109 109),Z758,Z758⟩,⟨Z1614,(R (R Z5516 u29 29) u93 93),Z1614,Z1614⟩,⟨Z2643,(R (R (R Z6556 u28 28) u92 92) u108 108),Z2643,Z2643⟩,⟨Z3656,(R Z7641 u52 52),Z3656,Z3656⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39739 ok39739)
