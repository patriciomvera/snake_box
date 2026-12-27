import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s36392 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12214255623) (lf 57349) (lf 57349)) (node (lf 3288670245) (lf 981890283963367476) (lf 3288670245) (lf 3288670245)) (node (lf 62128917192781) (lf 1080980466318524500) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056419) (lf 7674755336560062316552) (lf 2056419) (lf 2056419))) (node (node (lf 112711552835717) (lf 85768618328092) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719399) (lf 112162400469046) (lf 3288719399) (lf 3288719399)) (node (lf 9076798002144061472918) (lf 1130512367248523272) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3350935) (lf 738675003700281370) (lf 3350935) (lf 3350935))) (node (node (lf 10256777044239291965446) (lf 918826688061063208) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1107986125593821334) (lf 117654858416186) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1585320401054597152) (lf 137999849668640) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326257) (lf 8781695110963702595632) (lf 3326257) (lf 3326257))) (node (node (lf 2885984291) (lf 100067101294636) (lf 2885984291) (lf 2885984291)) (node (lf 55531042021381) (lf 123158993305676) (lf 55531042021381) (lf 55531042021381)) (node (lf 136905372803241) (lf 1130517868967493702) (lf 136905372803241) (lf 136905372803241)) (lf 3391845))) (node (node (node (lf 1597603) (lf 14227767303) (lf 1597603) (lf 1597603)) (node (lf 128104447402121) (lf 136351522422836) (lf 128104447402121) (lf 128104447402121)) (node (lf 5839151123) (lf 1117010363385987158) (lf 5839151123) (lf 5839151123)) (node (lf 8121147495) (lf 7305577262904345001996) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731785) (lf 117658213859356) (lf 2214731785) (lf 2214731785)) (node (lf 106114751766697) (lf 8043744286519220420662) (lf 106114751766697) (lf 106114751766697)) (node (lf 1117015867454570708) (lf 1130496974353940492) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3211535) (lf 909818389160312864) (lf 3211535) (lf 3211535))) (node (node (lf 14496727176) (lf 116559507521576) (lf 14496727176) (lf 14496727176)) (node (lf 34638576115739) (lf 1117024657037197370) (lf 34638576115739) (lf 34638576115739)) (node (lf 57731139018789) (lf 1130512369127571492) (lf 57731139018789) (lf 57731139018789)) (node (lf 3350935) (lf 8781695128555888640080) (lf 3350935) (lf 3350935))) (node (node (lf 29140078370853) (lf 112161729380396) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503777987) (lf 14362116182) (lf 15503777987) (lf 15503777987)) (node (lf 15906480301) (lf 1130534363923857512) (lf 15906480301) (lf 15906480301)) (lf 3285391))) (node (node (node (lf 13221568645) (lf 756690506016423964) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532267570048622602) (lf 963869283418030132) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12544308434414017740820) (lf 9150621011627589025888) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121147497) (lf 7231871351402665394188) (lf 8121147497) (lf 8121147497))) (node (node (lf 10403111059) (lf 8486484144393913319452) (lf 10403111059) (lf 10403111059)) (node (lf 12148170899) (lf 117660629778490) (lf 12148170899) (lf 12148170899)) (node (lf 15101305051) (lf 1130514567077117972) (lf 15101305051) (lf 15101305051)) (node (lf 3195163) (lf 8560172045895129923620) (lf 3195163) (lf 3195163))) (node (node (lf 14631010459) (lf 8486457129393218813992) (lf 14631010459) (lf 14631010459)) (node (lf 4228341791) (lf 1008922877649223764) (lf 4228341791) (lf 4228341791)) (node (lf 108203214782563847118798886) (lf 1130525563401519142) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375437)) (node (node (lf 774711505958748292) (lf 963864885371519020) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 119860459299010) (lf 868452) (lf 119860459299010) (lf 119860459299010)) (node (lf 62129856716849) (lf 738665108095631368) (lf 62129856716849) (lf 62129856716849)) (lf 3408249))) (node (node (node (lf 1188972292462395396) (lf 7896017197248293535772) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11068316686594672508964) (lf 9150666023434607001652) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 65427317907527) (lf 138000118751274) (lf 65427317907527) (lf 65427317907527)) (node (lf 7986864223) (lf 7674755343157132083220) (lf 7986864223) (lf 7986864223))) (node (node (lf 99516339626131) (lf 7822194198753371848744) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499191) (lf 16107044922) (lf 1499191) (lf 1499191)) (node (lf 6376087639) (lf 1130534358420930582) (lf 6376087639) (lf 6376087639)) (node (lf 3260711) (lf 7969930279830390702118) (lf 3260711) (lf 3260711))) (node (node (lf 990878240020267148) (lf 8855446054063609479208) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6644359235) (lf 1080983770222166106) (lf 6644359235) (lf 6644359235)) (node (lf 9076870067985174806694) (lf 1130522265537675312) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408215)) (node (node (lf 100066833784994) (lf 819754095341912116) (lf 100066833784994) (lf 100066833784994)) (node (lf 8707800064226900869260) (lf 1080976068271964236) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974947) (lf 7453232278088559411208) (lf 974947) (lf 974947)) (lf 3408255)))) (node (node (node (node (lf 155659) (lf 119852807700487) (lf 155659) (lf 155659)) (node (lf 7046766629) (lf 105565196730420) (lf 7046766629) (lf 7046766629)) (node (lf 12396716473473078755344) (lf 981902373222563926) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1859763) (lf 8781623031379431981064) (lf 1859763) (lf 1859763))) (node (node (lf 112161729912964) (lf 12886179868) (lf 112161729912964) (lf 112161729912964)) (node (lf 4228243499) (lf 123157516910646) (lf 4228243499) (lf 4228243499)) (node (lf 66526426882133) (lf 1130525561388253192) (lf 66526426882133) (lf 66526426882133)) (node (lf 3547567) (lf 6272640667264605274138) (lf 3547567) (lf 3547567))) (node (node (lf 14429905047) (lf 92365688094760) (lf 14429905047) (lf 14429905047)) (node (lf 8120623157) (lf 119853881704506) (lf 8120623157) (lf 8120623157)) (node (lf 123709958095064) (lf 138001997414432) (lf 123709958095064) (lf 123709958095064)) (node (lf 3473719) (lf 8191291221909447508030) (lf 3473719) (lf 3473719))) (node (node (lf 11208532131) (lf 11543199788) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289221) (lf 131955086458956) (lf 117111747289221) (lf 117111747289221)) (node (lf 136355080093864) (lf 1130517869235929162) (lf 136355080093864) (lf 136355080093864)) (lf 3539301))) (node (node (node (lf 1409359877) (lf 1008923970718318603) (lf 1409359877) (lf 1409359877)) (node (lf 128104984289417) (lf 8486421107193269551156) (lf 128104984289417) (lf 128104984289417)) (node (lf 14295916691) (lf 9150593986731289870426) (lf 14295916691) (lf 14295916691)) (node (lf 974935) (lf 8191020978444014092300) (lf 974935) (lf 974935))) (node (node (lf 5436088337) (lf 10469851164) (lf 5436088337) (lf 5436088337)) (node (lf 105564995944616) (lf 981884781439172662) (lf 105564995944616) (lf 105564995944616)) (node (lf 50033349713947) (lf 1130514566540247052) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326223) (lf 1071947978161569824) (lf 3326223) (lf 3326223))) (node (node (lf 50029725442067) (lf 11275108392) (lf 50029725442067) (lf 50029725442067)) (node (lf 11584834534455804051482) (lf 14631305306) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 13134604255219358924836) (lf 1130525563267301412) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3293509)) (node (node (lf 55528357404677) (lf 11543543852) (lf 55528357404677) (lf 55528357404677)) (node (lf 1663051) (lf 136353804124246) (lf 1663051) (lf 1663051)) (node (lf 7584211051) (lf 6051162634893771505672) (lf 7584211051) (lf 7584211051)) (lf 3408241))) (node (node (node (lf 11074183301) (lf 9150341751067296202780) (lf 11074183301) (lf 11074183301)) (node (lf 1409195) (lf 1008905279289163828) (lf 1409195) (lf 1409195)) (node (lf 119311307415701) (lf 1117019159478976612) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905775456473) (lf 8781505939988143390732) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14161240211) (lf 9150593952646429409308) (lf 14161240211) (lf 14161240211)) (node (lf 3557187621) (lf 126456722931770) (lf 3557187621) (lf 3557187621)) (node (lf 15101305045) (lf 137998775877654) (lf 15101305045) (lf 15101305045)) (node (lf 3178785) (lf 8781695104366632828964) (lf 3178785) (lf 3178785))) (node (node (lf 18143888236565) (lf 8265105207707556298792) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564854) (lf 1080980471687282772) (lf 1564854) (lf 1564854)) (node (lf 135805324288167) (lf 855777395541000234) (lf 135805324288167) (lf 135805324288167)) (lf 3178833)) (node (node (lf 1368103) (lf 9150566939844758159404) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 131956831289446) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657386792259289136) (lf 6493992579054663139336) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 3506553))) (node (node (node (lf 106507) (lf 810733701947621404) (lf 106507) (lf 106507)) (node (lf 97318390292645) (lf 963870381587251254) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311441748167) (lf 138002668888144) (lf 119311441748167) (lf 119311441748167)) (node (lf 210014640652382) (lf 6125012669280108625942) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 12147925125) (lf 864790095776350248) (lf 12147925125) (lf 12147925125)) (node (lf 3691307031) (lf 112156897542202) (lf 3691307031) (lf 3691307031)) (node (lf 123710025195735) (lf 1130496975293464602) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162411) (lf 8560262118987189125158) (lf 3162411) (lf 3162411))) (node (node (lf 4228128799) (lf 1080956277062664232) (lf 4228128799) (lf 4228128799)) (node (lf 13624713411) (lf 1080987068757049440) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498665) (lf 1130512370872401982) (lf 57731273498665) (lf 57731273498665)) (lf 3391835)) (node (node (lf 126456052375714) (lf 954862082686664756) (lf 126456052375714) (lf 126456052375714)) (node (lf 1712331) (lf 1117004865827848268) (lf 1712331) (lf 1712331)) (node (lf 811059) (lf 8560036922513145774088) (lf 811059) (lf 811059)) (lf 3539327)))) (node (node (node (node (lf 548883) (lf 1572871) (lf 548883) (lf 548883)) (node (lf 57727649128457) (lf 116560312827956) (lf 57727649128457) (lf 57727649128457)) (node (lf 16175079633) (lf 1008923970986836054) (lf 16175079633) (lf 16175079633)) (node (lf 958565) (lf 5682263784414951669772) (lf 958565) (lf 958565))) (node (node (lf 385041) (lf 981890282352754716) (lf 385041) (lf 385041)) (node (lf 7449600047) (lf 131953610063926) (lf 7449600047) (lf 7449600047)) (node (lf 136903762043093) (lf 666609718516678668) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227913) (lf 8781397861293667696666) (lf 3227913) (lf 3227913))) (node (node (lf 14563860629) (lf 1116985074618155048) (lf 14563860629) (lf 14563860629)) (node (lf 171531867439156) (lf 1080987063388209210) (lf 171531867439156) (lf 171531867439156)) (node (lf 6913040483) (lf 134705744511008) (lf 6913040483) (lf 6913040483)) (node (lf 3227961) (lf 8781695118660283990078) (lf 3227961) (lf 3227961))) (node (node (lf 11476983971) (lf 1116987273641410604) (lf 11476983971) (lf 11476983971)) (node (lf 116561454579844) (lf 123159530176596) (lf 116561454579844) (lf 116561454579844)) (node (lf 61030076801067) (lf 1130525566220091472) (lf 61030076801067) (lf 61030076801067)) (lf 3457383))) (node (node (node (lf 2483134469) (lf 756690503197851676) (lf 2483134469) (lf 2483134469)) (node (lf 1044931881915957384) (lf 8265096207105371308084) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14698569923) (lf 8855473103149164445786) (lf 14698569923) (lf 14698569923)) (node (lf 7986667575) (lf 6125012663782550487052) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812111379) (lf 8486421093999130017820) (lf 1812111379) (lf 1812111379)) (node (lf 131954281685160) (lf 1035927976967716918) (lf 131954281685160) (lf 131954281685160)) (node (lf 122610379350171) (lf 1130485979774369812) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277077) (lf 6494001601647080685604) (lf 3277077) (lf 3277077))) (node (node (lf 50031738707987) (lf 136350717116456) (lf 50031738707987) (lf 50031738707987)) (node (lf 4094124077) (lf 1572970) (lf 4094124077) (lf 4094124077)) (node (lf 61029942616103) (lf 1130534359360454692) (lf 61029942616103) (lf 61029942616103)) (lf 3260743)) (node (node (lf 95119098552483) (lf 136350985551916) (lf 95119098552483) (lf 95119098552483)) (node (lf 12175256454401242972170) (lf 131956025983066) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 7449960551) (lf 7674476113383164837896) (lf 7449960551) (lf 7449960551)) (lf 3506545))) (node (node (node (lf 73735) (lf 774704904525938716) (lf 73735) (lf 73735)) (node (lf 26941055131685) (lf 9150593965840568942644) (lf 26941055131685) (lf 26941055131685)) (node (lf 9003002017000365523092) (lf 1117019159479009382) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905574121688) (lf 6051225691885624573972) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 46732801122323) (lf 1035913683316555804) (lf 46732801122323) (lf 46732801122323)) (node (lf 3557072917) (lf 13690830906) (lf 3557072917) (lf 3557072917)) (node (lf 14832803997) (lf 1130500273559961622) (lf 14832803997) (lf 14832803997)) (node (lf 3293473) (lf 7969849215037097885734) (lf 3293473) (lf 3293473))) (node (node (lf 33537319477269) (lf 9150548923247225389096) (lf 33537319477269) (lf 33537319477269)) (node (lf 12953567408) (lf 117660629893206) (lf 12953567408) (lf 12953567408)) (node (lf 135805726941351) (lf 1130517867088445482) (lf 135805726941351) (lf 135805726941351)) (lf 3342673)) (node (node (lf 88859811084653856798556166) (lf 1080958476085919788) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1495237412451287052) (lf 136355548954736) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507057856689) (lf 8191093033839028895752) (lf 132507057856689) (lf 132507057856689)) (lf 3391869))) (node (node (node (lf 1155085) (lf 100066027552796) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 1080963973643714614) (lf 97318390243469) (lf 97318390243469)) (node (lf 118211661586583) (lf 1130485978969063432) (lf 118211661586583) (lf 118211661586583)) (node (lf 3187075) (lf 7969741119849947774998) (lf 3187075) (lf 3187075))) (node (node (lf 117108525670533) (lf 8486313014205142695976) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642841239) (lf 1117004865827602490) (lf 105015642841239) (lf 105015642841239)) (node (lf 123160269373654) (lf 1130512368456482842) (lf 123160269373654) (lf 123160269373654)) (node (lf 3375405) (lf 7674728333653995716650) (lf 3375405) (lf 3375405))) (node (node (lf 6375596059) (lf 9150666016837537234984) (lf 6375596059) (lf 6375596059)) (node (lf 14161600707) (lf 1080990367291932774) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642341) (lf 1130525565012131902) (lf 66528037642341) (lf 66528037642341)) (lf 3244383)) (node (node (lf 22542605918217) (lf 1035926877187293236) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663175) (lf 9150566961834990714964) (lf 1663175) (lf 1663175)) (node (lf 2056437) (lf 8560081958509419560968) (lf 2056437) (lf 2056437)) (lf 85769020735495)))) (node (node (node (node (lf 1335429) (lf 123158187999239) (lf 1335429) (lf 1335429)) (node (lf 92919941079177) (lf 12080414772) (lf 92919941079177) (lf 92919941079177)) (node (lf 5839167571) (lf 117654858530902) (lf 5839167571) (lf 5839167571)) (node (lf 2007253) (lf 6272559594774731063308) (lf 2007253) (lf 2007253))) (node (node (lf 1140957193) (lf 1080969474155085852) (lf 1140957193) (lf 1140957193)) (node (lf 91882494582086001678942224) (lf 918834386253217846) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 136904298930389) (lf 1130488178260787212) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178765) (lf 8781695098869074690074) (lf 3178765) (lf 3178765))) (node (node (lf 118757323341960) (lf 963875884648546344) (lf 118757323341960) (lf 118757323341960)) (node (lf 34638710399019) (lf 126450951569466) (lf 34638710399019) (lf 34638710399019)) (node (lf 7181492323) (lf 1103475378200330276) (lf 7181492323) (lf 7181492323)) (node (lf 3391803) (lf 8560262136579375169606) (lf 3391803) (lf 3391803))) (node (node (lf 15235113123) (lf 1008911881190768684) (lf 15235113123) (lf 15235113123)) (node (lf 1468220762288046086) (lf 131955623329876) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 1630363545429098538) (lf 1130531064315183192) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3441003))) (node (node (node (lf 4630814725) (lf 7822176177757792567324) (lf 4630814725) (lf 4630814725)) (node (lf 58827831877675) (lf 8043744285419708792884) (lf 58827831877675) (lf 58827831877675)) (node (lf 46734814781461) (lf 1035951066443448416) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 747674506507845644) (lf 16577781975) (lf 16577781975))) (node (node (lf 82814444134824463330082835) (lf 8855392004271011168284) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3959873587) (lf 1116992771199942710) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956933029675162) (lf 1130496974890811412) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227927) (lf 8560036937906308562980) (lf 3227927) (lf 3227927))) (node (node (lf 85232590957989897410068490) (lf 9150503887250951602216) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4094009373) (lf 1008918479602712652) (lf 4094009373) (lf 4094009373)) (node (lf 65428391780423) (lf 1130512369261789222) (lf 65428391780423) (lf 65428391780423)) (lf 3195211)) (node (node (lf 95119098552453) (lf 9150539918246993887276) (lf 95119098552453) (lf 95119098552453)) (node (lf 13758980291) (lf 15033253984) (lf 13758980291) (lf 13758980291)) (node (lf 16108085478) (lf 6124994647185017716744) (lf 16108085478) (lf 16108085478)) (lf 3473779))) (node (node (node (lf 1122313) (lf 864790094971043868) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 8855473082258443518004) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232775720983) (lf 137999045009434) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056429) (lf 747678904554356756) (lf 2056429) (lf 2056429))) (node (node (lf 10182981059645553156100) (lf 6641602578033813061672) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 134152566751396) (lf 15033172026) (lf 134152566751396) (lf 134152566751396)) (node (lf 6510338139) (lf 1130517865746268182) (lf 6510338139) (lf 6510338139)) (node (lf 3309861) (lf 7969876236634862157862) (lf 3309861) (lf 3309861))) (node (node (lf 121506572181645) (lf 9150566937645734903848) (lf 121506572181645) (lf 121506572181645)) (node (lf 5033730115) (lf 1117010368217940054) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266394278) (lf 1130507971886301232) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473749)) (node (node (lf 100616656707747) (lf 1080958476085968940) (lf 100616656707747) (lf 100616656707747)) (node (lf 114912724033677) (lf 9150566957436944203852) (lf 114912724033677) (lf 114912724033677)) (node (lf 1085498367919587504) (lf 6494001586253917896712) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 3506557))) (node (node (node (lf 81000834017446539126980612) (lf 918820090991296540) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693907596) (lf 981890284097585206) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9076798002144061571270) (lf 1130494775062216712) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3252619) (lf 8191210135125922136086) (lf 3252619) (lf 3252619))) (node (node (lf 47832447049751) (lf 864791195287994408) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968320663) (lf 1117009263874179130) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332689952801) (lf 1130525562596212762) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211569) (lf 7969849220534656024624) (lf 3211569) (lf 3211569))) (node (node (lf 1297054836638056464) (lf 8264952087519248678956) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 8338874188302428700867) (lf 1117024661869101168) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13282196226605860028456) (lf 1130525565414785092) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3440993)) (node (node (lf 57727649128487) (lf 12886376500) (lf 57727649128487) (lf 57727649128487)) (node (lf 1958087) (lf 116555346903124) (lf 1958087) (lf 1958087)) (node (lf 2056439) (lf 8781505937789120135176) (lf 2056439) (lf 2056439)) (lf 92366090600455))))) (node (node (node (node (node (lf 155653) (lf 12214255627) (lf 155653) (lf 155653)) (node (lf 26940786647049) (lf 1008911881727639604) (lf 26940786647049) (lf 26940786647049)) (node (lf 62128917192721) (lf 1117009263874359380) (lf 62128917192721) (lf 62128917192721)) (node (lf 2056403) (lf 7969903241739952013320) (lf 2056403) (lf 2056403))) (node (node (lf 112711552966797) (lf 85769020981276) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228259887) (lf 116560447045686) (lf 4228259887) (lf 4228259887)) (node (lf 9076798001593970114710) (lf 1130514566271811592) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3416479) (lf 747682203089240090) (lf 3416479) (lf 3416479))) (node (node (lf 84023517546408279781031942) (lf 954855485616898088) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1107989974220062870) (lf 1117010363385823290) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123710025212121) (lf 138000118136864) (lf 123710025212121) (lf 123710025212121)) (node (lf 3424565) (lf 8781532989073698357310) (lf 3424565) (lf 3424565))) (node (node (lf 2886000675) (lf 819749697295401004) (lf 2886000675) (lf 2886000675)) (node (lf 11953868503918561476612) (lf 13691027532) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 136355549880550) (lf 1130525565549002822) (lf 136355549880550) (lf 136355549880550)) (lf 3424613))) (node (node (node (lf 106663500726404) (lf 14227767307) (lf 106663500726404) (lf 106663500726404)) (node (lf 97318121808009) (lf 7896125296833490157620) (lf 97318121808009) (lf 97318121808009)) (node (lf 14430150867) (lf 1008926170010091610) (lf 14430150867) (lf 14430150867)) (node (lf 8121147479) (lf 7453151215494289850380) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288473609) (lf 123155772080156) (lf 3288473609) (lf 3288473609)) (node (lf 132503030833321) (lf 8265105215404137693238) (lf 132503030833321) (lf 132503030833321)) (node (lf 1794139) (lf 1130500272888872972) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 936839987327189024) (lf 3244303) (lf 3244303))) (node (node (lf 1269787) (lf 117659019165736) (lf 1269787) (lf 1269787)) (node (lf 34638576050203) (lf 13691781196) (lf 34638576050203) (lf 34638576050203)) (node (lf 13134604255219359170628) (lf 1103492970386636836) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3547567) (lf 8560289168072744091736) (lf 3547567) (lf 3547567))) (node (node (lf 55528357437477) (lf 116559775957036) (lf 55528357437477) (lf 55528357437477)) (node (lf 127008023044291) (lf 126458199326806) (lf 127008023044291) (lf 127008023044291)) (node (lf 131957301805228) (lf 5460866824533992112136) (lf 131957301805228) (lf 131957301805228)) (lf 3309935))) (node (node (node (lf 10000375941) (lf 8486258964412544385052) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532267569981440010) (lf 8265123228703135580212) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12544308436063486509076) (lf 1117015860944126048) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8121147481) (lf 7453250294686092181516) (lf 8121147481) (lf 8121147481))) (node (node (lf 12013723795) (lf 981870487788011548) (lf 12013723795) (lf 12013723795)) (node (lf 12282388643) (lf 119859653066810) (lf 12282388643) (lf 12282388643)) (node (lf 14832853205) (lf 1130517865612050452) (lf 14832853205) (lf 14832853205)) (node (lf 3277083) (lf 8560226089090658467876) (lf 3277083) (lf 3277083))) (node (node (lf 119857237680274) (lf 954855487093506088) (lf 119857237680274) (lf 119857237680274)) (node (lf 11732412989545260630046) (lf 116561118265428) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 108203214755541699262988326) (lf 1130531060959739942) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3391821)) (node (node (lf 810740302977712260) (lf 9150548925446248644652) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1679437) (lf 16107044964) (lf 1679437) (lf 1679437)) (node (lf 62129454063665) (lf 747672307484590088) (lf 62129454063665) (lf 62129454063665)) (lf 3424633))) (node (node (node (lf 1188972292932182022) (lf 8264952078723155656732) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 11068316686594672508940) (lf 105565330554934) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 52232641372183) (lf 138001460928574) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986864191) (lf 8560226080294565445652) (lf 7986864191) (lf 7986864191))) (node (node (lf 10537312389) (lf 8264916056523206393896) (lf 10537312389) (lf 10537312389)) (node (lf 3691405335) (lf 16643981370) (lf 3691405335) (lf 3691405335)) (node (lf 6376087583) (lf 137999044313114) (lf 6376087583) (lf 6376087583)) (node (lf 3309863) (lf 8191291208715307974694) (lf 3309863) (lf 3309863))) (node (node (lf 120956816359564) (lf 9150593959243499175976) (lf 120956816359564) (lf 120956816359564)) (node (lf 5570650179) (lf 1117012567241195610) (lf 5570650179) (lf 5570650179)) (node (lf 1908841) (lf 1130525564072607792) (lf 1908841) (lf 1908841)) (lf 3424599)) (node (node (lf 126455112851618) (lf 105565196337204) (lf 126455112851618) (lf 126455112851618)) (node (lf 8707854109071898132620) (lf 1117004865827799116) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974931) (lf 7674593206973476683784) (lf 974931) (lf 974931)) (lf 3441023)))) (node (node (node (node (lf 286731) (lf 123151745236999) (lf 286731) (lf 286731)) (node (lf 57727112224777) (lf 1080969475765698612) (lf 57727112224777) (lf 57727112224777)) (node (lf 1513271053890756624) (lf 8486484176279750525014) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1728691) (lf 8560289124092278980616) (lf 1728691) (lf 1728691))) (node (node (lf 112161730035853) (lf 918839887569453084) (lf 112161730035853) (lf 112161730035853)) (node (lf 7449468971) (lf 12214632502) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769431) (lf 1103509461182251016) (lf 66526963769431) (lf 66526963769431)) (node (lf 3383707) (lf 7231871359099246788634) (lf 3383707) (lf 3383707))) (node (node (lf 118209782145171) (lf 1035920280117526568) (lf 118209782145171) (lf 118209782145171)) (node (lf 8120623145) (lf 1080983764853276730) (lf 8120623145) (lf 8120623145)) (node (lf 123709958095056) (lf 138002265882656) (lf 123709958095056) (lf 123709958095056)) (node (lf 3522871) (lf 8781587032269226901566) (lf 3522871) (lf 3522871))) (node (node (lf 11476967587) (lf 1008900880973905964) (lf 11476967587) (lf 11476967587)) (node (lf 116561924366530) (lf 136353133035596) (lf 116561924366530) (lf 116561924366530)) (node (lf 1117024664621465768) (lf 1130525565817438282) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3359079))) (node (node (node (lf 2483101701) (lf 119853881704455) (lf 2483101701) (lf 2483101701)) (node (lf 792726454291169416) (lf 8855355988668131672116) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14698602707) (lf 1035947767908565082) (lf 14698602707) (lf 14698602707)) (node (lf 974903) (lf 8559955859918876213260) (lf 974903) (lf 974903))) (node (node (lf 5436219409) (lf 131951865233436) (lf 5436219409) (lf 5436219409)) (node (lf 1080969475564863656) (lf 1008906378800791606) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1558297154224275530) (lf 1130517865075179532) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522835) (lf 972881979022753824) (lf 3522835) (lf 3522835))) (node (node (lf 50031738724379) (lf 126455112319016) (lf 50031738724379) (lf 50031738724379)) (node (lf 11584834534455803985946) (lf 15033958496) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1892455) (lf 1103509463061299236) (lf 1892455) (lf 1892455)) (lf 3162439)) (node (node (lf 55528894275589) (lf 126455380754476) (lf 55528894275589) (lf 55528894275589)) (node (lf 50032947060803) (lf 123159932829786) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856929839) (lf 6124949611188743929864) (lf 62129856929839) (lf 62129856929839)) (lf 3441009))) (node (node (node (lf 13221666949) (lf 6641602571436743295004) (lf 13221666949) (lf 13221666949)) (node (lf 11544125602) (lf 8486511179185817124916) (lf 11544125602) (lf 11544125602)) (node (lf 9003002018649834406084) (lf 131948912394340) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905708437736) (lf 7305793435686459179020) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 7748434236364146507923) (lf 1035913683048103964) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187605) (lf 12885770298) (lf 3557187605) (lf 3557187605)) (node (lf 15101305037) (lf 1130493676490096662) (lf 15101305037) (lf 15101305037)) (node (lf 3211553) (lf 8560054953404329705510) (lf 3211553) (lf 3211553))) (node (node (lf 18143888236557) (lf 963862685945610280) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953567408) (lf 1117009268706312276) (lf 12953567408) (lf 12953567408)) (node (lf 128108608413863) (lf 1130507971483648042) (lf 128108608413863) (lf 128108608413863)) (lf 3211601)) (node (node (lf 56628540153895) (lf 1008900881242652716) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388872717) (lf 136354877866086) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192107185) (lf 7231862342004387381256) (lf 132507192107185) (lf 132507192107185)) (lf 3187075))) (node (node (node (lf 221195) (lf 8855247889082935050268) (lf 221195) (lf 221195)) (node (lf 97318390292621) (lf 981884780365168694) (lf 97318390292621) (lf 97318390292621)) (node (lf 135804250415303) (lf 138003608412254) (lf 135804250415303) (lf 135804250415303)) (node (lf 210014640652350) (lf 747680004065984534) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14295408773) (lf 98967321215016) (lf 14295408773) (lf 14295408773)) (node (lf 34638307581975) (lf 1035940071326974010) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101321435) (lf 1130500273828397082) (lf 15101321435) (lf 15101321435)) (node (lf 3195179) (lf 8560289140584953397286) (lf 3195179) (lf 3195179))) (node (node (lf 6375612447) (lf 1116985074618499112) (lf 6375612447) (lf 6375612447)) (node (lf 14161584323) (lf 12885770340) (lf 14161584323) (lf 14161584323)) (node (lf 66528037642343) (lf 1130514569895690302) (lf 66528037642343) (lf 66528037642343)) (lf 3473755)) (node (node (lf 1384489) (lf 963869282075623476) (lf 1384489) (lf 1384489)) (node (lf 1712327) (lf 9150666036628746534988) (lf 1712327) (lf 1712327)) (node (lf 679987) (lf 8781397851398063046664) (lf 679987) (lf 679987)) (lf 85765799510023)))) (node (node (node (node (lf 548899) (lf 1572875) (lf 548899) (lf 548899)) (node (lf 7046766601) (lf 117659824472116) (lf 7046766601) (lf 7046766601)) (node (lf 132506252353741) (lf 8486511197877514797142) (lf 132506252353741) (lf 132506252353741)) (node (lf 958549) (lf 666609712812425228) (lf 958549) (lf 958549))) (node (node (lf 385035) (lf 105563586068508) (lf 385035) (lf 385035)) (node (lf 1450033) (lf 136351656640566) (lf 1450033) (lf 1450033)) (node (lf 14564384981) (lf 1103463281961631756) (lf 14564384981) (lf 14564384981)) (node (lf 3260681) (lf 7969849208440028119066) (lf 3260681) (lf 3260681))) (node (node (lf 14563860617) (lf 12886278184) (lf 14563860617) (lf 14563860617)) (node (lf 1405189058061565992) (lf 1117015860944044090) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 7181475939) (lf 138004279394336) (lf 7181475939) (lf 7181475939)) (node (lf 3277113) (lf 7969930296323065118788) (lf 3277113) (lf 3277113))) (node (node (lf 12013854883) (lf 12886310956) (lf 12013854883) (lf 12013854883)) (node (lf 116561924366468) (lf 14227898452) (lf 116561924366468) (lf 116561924366468)) (node (lf 61030076604459) (lf 1130531063778312272) (lf 61030076604459) (lf 61030076604459)) (lf 3228009))) (node (node (node (lf 4630618117) (lf 864783497901178908) (lf 4630618117) (lf 4630618117)) (node (lf 1044931881915941000) (lf 954862083760619572) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 14698569875) (lf 1080983764853407834) (lf 14698569875) (lf 14698569875)) (node (lf 16712130791) (lf 6272586616372495335436) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812127763) (lf 918820093004709916) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 8855473083357955145782) (lf 1466419) (lf 1466419)) (node (lf 122610245066907) (lf 1130488178797658132) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293461) (lf 7231871364596804927524) (lf 3293461) (lf 3293461))) (node (node (lf 85231410240267290920763402) (lf 8265060171711282511912) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094124061) (lf 16107700336) (lf 4094124061) (lf 4094124061)) (node (lf 57731273252903) (lf 1130496976098770982) (lf 57731273252903) (lf 57731273252903)) (lf 3293511)) (node (node (lf 99517145063587) (lf 918828888695078956) (lf 99517145063587) (lf 99517145063587)) (node (lf 12175328511995280900106) (lf 136354072559706) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7449960495) (lf 8559919828922833928200) (lf 7449960495) (lf 7449960495)) (lf 3359091))) (node (node (node (lf 188423) (lf 8486276978811053899804) (lf 188423) (lf 188423)) (node (lf 33538393350187) (lf 98963160858676) (lf 33538393350187) (lf 33538393350187)) (node (lf 9003002018649834291348) (lf 9150666050922397696102) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056411) (lf 6125012668180596998164) (lf 2056411) (lf 2056411))) (node (node (lf 46732801187861) (lf 8855473069064303984668) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538661720085) (lf 14227767354) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832738461) (lf 1130507970141470742) (lf 14832738461) (lf 14832738461)) (node (lf 3326241) (lf 8191210143922015158310) (lf 3326241) (lf 3326241))) (node (node (lf 10478020867438799912972) (lf 8265123222106065813544) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1581232) (lf 1035945574925123670) (lf 1581232) (lf 1581232)) (node (lf 131407143297191) (lf 1130525563669954602) (lf 131407143297191) (lf 131407143297191)) (lf 3375445)) (node (node (lf 88859811120682653817520134) (lf 1116987273641754668) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912724082829) (lf 8043744298613848326220) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057660081) (lf 8560027915313891016712) (lf 132507057660081) (lf 132507057660081)) (lf 3416479))) (node (node (node (lf 42334217805837) (lf 8486322014807327686684) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577765) (lf 12886392886) (lf 130304007577765) (lf 130304007577765)) (node (lf 135804653068487) (lf 1130488177992351752) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195139) (lf 8191102048734865047574) (lf 3195139) (lf 3195139))) (node (node (lf 117110136348821) (lf 810740299017388072) (lf 117110136348821) (lf 117110136348821)) (node (lf 100617327796375) (lf 963886874261880890) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843297) (lf 1130514567479771162) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 8191291210914331230250) (lf 3457325) (lf 3457325))) (node (node (lf 4228112407) (lf 864790096044785708) (lf 4228112407) (lf 4228112407)) (node (lf 15235342531) (lf 1117019164310962278) (lf 15235342531) (lf 15235342531)) (node (lf 62129454227497) (lf 1130531062570352702) (lf 62129454227497) (lf 62129454227497)) (lf 3277151)) (node (node (lf 57727112241189) (lf 98963160514612) (lf 57727112241189) (lf 57727112241189)) (node (lf 1827019) (lf 1008922871475208276) (lf 1827019) (lf 1827019)) (node (lf 2007267) (lf 7969849198544423469064) (lf 2007267) (lf 2007267)) (lf 105564390883339)))) (node (node (node (node (lf 1597573) (lf 123158187999243) (lf 1597573) (lf 1597573)) (node (lf 128104447402149) (lf 126455917625396) (lf 128104447402149) (lf 128104447402149)) (node (lf 6107603027) (lf 1080981565830103126) (lf 6107603027) (lf 6107603027)) (node (lf 2007221) (lf 6493920523659648335884) (lf 2007221) (lf 2007221))) (node (node (lf 2214731789) (lf 1116998271174115356) (lf 2214731789) (lf 2214731789)) (node (lf 11216124826914795126800) (lf 8486421108292781178934) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15101272277) (lf 137998104789004) (lf 15101272277) (lf 15101272277)) (node (lf 3195149) (lf 747687700647411744) (lf 3195149) (lf 3195149))) (node (node (lf 14496743572) (lf 105564391424040) (lf 14496743572) (lf 14496743572)) (node (lf 34638710399003) (lf 1080990361923141690) (lf 34638710399003) (lf 34638710399003)) (node (lf 15504007363) (lf 1130496975964553252) (lf 15504007363) (lf 15504007363)) (node (lf 3522875) (lf 8781695123058330501190) (lf 3522875) (lf 3522875))) (node (node (lf 8338730055520019054755) (lf 1035933478955040812) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1468229558381068294) (lf 136353669906516) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 1630361895557480490) (lf 1130534362850115672) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3457387))) (node (node (node (lf 9463472261) (lf 7895963154052764991516) (lf 9463472261) (lf 9463472261)) (node (lf 58827831894059) (lf 8265105214304626065460) (lf 58827831894059) (lf 58827831894059)) (node (lf 48933972254741) (lf 123152416669792) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781943) (lf 882782497342226444) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 9150539909450900865052) (lf 10134659219) (lf 10134659219)) (node (lf 3959840787) (lf 1572922) (lf 3959840787) (lf 3959840787)) (node (lf 9224371956933029609626) (lf 1130500273425743892) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277079) (lf 8560081973902582349860) (lf 3277079) (lf 3277079))) (node (node (lf 120407060603027) (lf 7896161319033439420456) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564735) (lf 1035940077366984780) (lf 1564735) (lf 1564735)) (node (lf 61029808136231) (lf 1130514568285077542) (lf 61029808136231) (lf 61029808136231)) (lf 3244363)) (node (node (lf 99517145063557) (lf 8043744281021662281772) (lf 99517145063557) (lf 99517145063557)) (node (lf 14698520779) (lf 131956428636256) (lf 14698520779) (lf 14698520779)) (node (lf 1974385) (lf 8559964864919107715080) (lf 1974385) (lf 1974385)) (lf 3539315))) (node (node (node (lf 9740061023700435124228) (lf 98966515908636) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 33538393350181) (lf 9150620987438333214772) (lf 33538393350181) (lf 33538393350181)) (node (lf 48934106488855) (lf 16845283360) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056413) (lf 882786895388737556) (lf 2056413) (lf 2056413))) (node (node (lf 10537312403) (lf 774711498777133096) (lf 10537312403) (lf 10537312403)) (node (lf 134152566751380) (lf 819258) (lf 134152566751380) (lf 134152566751380)) (node (lf 6510338135) (lf 1130525562327777302) (lf 6510338135) (lf 6510338135)) (node (lf 3162407) (lf 8560181054193896308774) (lf 3162407) (lf 3162407))) (node (node (lf 86321998758028) (lf 1008898682219397160) (lf 86321998758028) (lf 86321998758028)) (node (lf 6644342851) (lf 1008926176184107098) (lf 6644342851) (lf 6644342851)) (node (lf 8781695141208057757862) (lf 1130512369932877872) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3490133)) (node (node (lf 127004935774371) (lf 1116987273641803820) (lf 127004935774371) (lf 127004935774371)) (node (lf 130305886822541) (lf 9150593979034708475980) (lf 130305886822541) (lf 130305886822541)) (node (lf 1085498367919390896) (lf 7010510420318724866056) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 3539325))) (node (node (node (lf 81000834017453136398098442) (lf 954848888547131420) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1062944631225090188) (lf 105565330898998) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8191327264458147414166) (lf 1130496974085505032) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3285391) (lf 8781505945485701529622) (lf 3285391) (lf 3285391))) (node (node (lf 10256632915856606773254) (lf 100066832859176) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 855784546461073558) (lf 981902372551442490) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332287299617) (lf 1130531060154433562) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244337) (lf 8191291214212866113584) (lf 3244337) (lf 3244337))) (node (node (lf 1297089471455674384) (lf 810742497637990444) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1613893) (lf 116561923440716) (lf 1613893) (lf 1613893)) (node (lf 136905372803303) (lf 1103509465208782916) (lf 136905372803303) (lf 136905372803303)) (lf 3490145)) (node (node (lf 2751782921) (lf 918839889180065844) (lf 2751782921) (lf 2751782921)) (node (lf 1958111) (lf 1080980466318475348) (lf 1958111) (lf 1958111)) (node (lf 2023651) (lf 7453367386077380771848) (lf 2023651) (lf 2023651)) (lf 1116985074618007559))))) (node (node (node (node (node (lf 286725) (lf 12885377031) (lf 286725) (lf 286725)) (node (lf 57727649128485) (lf 105565196681268) (lf 57727649128485) (lf 57727649128485)) (node (lf 1513262256791060496) (lf 9150666041026793046100) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 2056371) (lf 8560199052099731406856) (lf 2056371) (lf 2056371))) (node (node (lf 94568470126724) (lf 1080949679992553500) (lf 94568470126724) (lf 94568470126724)) (node (lf 7449485359) (lf 117659958689846) (lf 7449485359) (lf 7449485359)) (node (lf 1777753) (lf 1130517864806744072) (lf 1777753) (lf 1777753)) (node (lf 3482023) (lf 882790193923620890) (lf 3482023) (lf 3482023))) (node (node (lf 12282159251) (lf 963862685005856808) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 1008926169741606970) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709890961617) (lf 138000520839200) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522869) (lf 8191246185913173721150) (lf 3522869) (lf 3522869))) (node (node (lf 3422904355) (lf 8855256905078282829868) (lf 3422904355) (lf 3422904355)) (node (lf 11953940561512599404548) (lf 126457528238156) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1117024664621465768) (lf 1130531063107223622) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3457381))) (node (node (node (lf 1089541) (lf 15033171979) (lf 1089541) (lf 1089541)) (node (lf 128104984289445) (lf 8265060178308352278580) (lf 128104984289445) (lf 128104984289445)) (node (lf 14698586323) (lf 8486511200076538052698) (lf 14698586323) (lf 14698586323)) (node (lf 8121147447) (lf 7674512144379207122956) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957257) (lf 10469802012) (lf 5435957257) (lf 5435957257)) (node (lf 132504104607917) (lf 9150548930943806783542) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232909905995) (lf 1130507969470382092) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260687) (lf 972868784883023904) (lf 3260687) (lf 3260687))) (node (node (lf 32437673631771) (lf 119858042454056) (lf 32437673631771) (lf 32437673631771)) (node (lf 32439015923739) (lf 14228652116) (lf 32439015923739) (lf 32439015923739)) (node (lf 13134604255219359170596) (lf 1130514568150859812) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3178821) (lf 8781695132953935151192) (lf 3178821) (lf 3178821))) (node (node (lf 55528894308389) (lf 117659287601196) (lf 55528894308389) (lf 55528894308389)) (node (lf 15503909063) (lf 14362165334) (lf 15503909063) (lf 15503909063)) (node (lf 1957999) (lf 5682227753418909384712) (lf 1957999) (lf 1957999)) (lf 3342703))) (node (node (node (lf 11074117765) (lf 756690506419077148) (lf 11074117765) (lf 11074117765)) (node (lf 11544125602) (lf 8486484157588052852788) (lf 11544125602) (lf 11544125602)) (node (lf 119311307530437) (lf 126450951569508) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121032793) (lf 7674638245168773726220) (lf 8121032793) (lf 8121032793))) (node (node (lf 14161207443) (lf 1008892085149630492) (lf 14161207443) (lf 14161207443)) (node (lf 12282388627) (lf 123158187999290) (lf 12282388627) (lf 12282388627)) (node (lf 14832853197) (lf 1130534358286712852) (lf 14832853197) (lf 14832853197)) (node (lf 3490077) (lf 8560262117887677497380) (lf 3490077) (lf 3490077))) (node (node (lf 14631002258) (lf 8855392010868080934952) (lf 14631002258) (lf 14631002258)) (node (lf 12886466742) (lf 1035944475413495892) (lf 12886466742) (lf 12886466742)) (node (lf 128108608643239) (lf 1130534359494672422) (lf 128108608643239) (lf 128108608643239)) (lf 3457357)) (node (node (lf 810742502000967812) (lf 8265123224305089069100) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535388921925) (lf 16643981412) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657386792662138960) (lf 1044909887320227848) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3449251))) (node (node (node (lf 11342520453) (lf 810733701544968220) (lf 11342520453) (lf 11342520453)) (node (lf 11068316684945203691532) (lf 12214288438) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 103367511432038939215151174) (lf 138001997799494) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986733119) (lf 8560289130689348747284) (lf 7986733119) (lf 7986733119))) (node (node (lf 12147990677) (lf 9150359772062875484200) (lf 12147990677) (lf 12147990677)) (node (lf 4228309031) (lf 963882476215304250) (lf 4228309031) (lf 4228309031)) (node (lf 6376054815) (lf 1130493676758532122) (lf 6376054815) (lf 6376054815)) (node (lf 3326247) (lf 8560226090190170095654) (lf 3326247) (lf 3326247))) (node (node (lf 2214846491) (lf 1035920280117870632) (lf 2214846491) (lf 2214846491)) (node (lf 6644392003) (lf 123158188032096) (lf 6644392003) (lf 6644392003)) (node (lf 62129454243941) (lf 1130534360165761072) (lf 62129454243941) (lf 62129454243941)) (lf 3490135)) (node (node (lf 1035927981128999074) (lf 12080070708) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8707854107422429315212) (lf 8855473095452583051340) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974899) (lf 7969741112153366380552) (lf 974899) (lf 974899)) (lf 3473791)))) (node (node (node (node (lf 548875) (lf 7114014727) (lf 548875) (lf 548875)) (node (lf 3288670217) (lf 1116998272784728116) (lf 3288670217) (lf 3288670217)) (node (lf 15101206733) (lf 981902373625217110) (lf 15101206733) (lf 15101206733)) (node (lf 9224480056518695862450) (lf 8781695088973470040072) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 918828892453707908) (lf 954868684588482588) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4228243495) (lf 126456051843126) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769429) (lf 1130531058946473992) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178761) (lf 7453232287984164061210) (lf 3178761) (lf 3178761))) (node (node (lf 117659959222418) (lf 92366090747944) (lf 117659959222418) (lf 117659959222418)) (node (lf 8120606761) (lf 123152013983802) (lf 8120606761) (lf 8120606761)) (node (lf 123709958062288) (lf 138002668584992) (lf 123709958062288) (lf 123709958062288)) (node (lf 3178809) (lf 8560262132181328658494) (lf 3178809) (lf 3178809))) (node (node (lf 12013838499) (lf 94564711350316) (lf 12013838499) (lf 12013838499)) (node (lf 954875284410613892) (lf 117661971955796) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 136355549880488) (lf 1130531063375659082) (lf 136355549880488) (lf 136355549880488)) (lf 3408231))) (node (node (node (lf 4630585349) (lf 6346436651858344083484) (lf 4630585349) (lf 4630585349)) (node (lf 1044931881915957412) (lf 9150503893848021368884) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14430134467) (lf 119853881786458) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 8781316788803793485836) (lf 7986798679) (lf 7986798679))) (node (node (lf 1204243) (lf 136349911810076) (lf 1204243) (lf 1204243)) (node (lf 131953275011240) (lf 100062672486454) (lf 131953275011240) (lf 131953275011240)) (node (lf 1558297154224275482) (lf 1130525561656688652) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178773) (lf 1044953867785797664) (lf 3178773) (lf 3178773))) (node (node (lf 50029859659795) (lf 11275157544) (lf 50029859659795) (lf 50029859659795)) (node (lf 11584825526706189451290) (lf 1572964) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 57731273482311) (lf 1130531060825522212) (lf 57731273482311) (lf 57731273482311)) (lf 3211591)) (node (node (lf 88253503491431971867082756) (lf 11543593004) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 58829979623499) (lf 14630551642) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584211047) (lf 7231754255613330292744) (lf 7584211047) (lf 7584211047)) (lf 3457393))) (node (node (node (lf 13221798021) (lf 864785696924467228) (lf 13221798021) (lf 13221798021)) (node (lf 1400994) (lf 1008905279691817012) (lf 1400994) (lf 1400994)) (node (lf 9003002018649834406036) (lf 136347495776356) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905708437720) (lf 8560262104693537964044) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1220629) (lf 85769021325340) (lf 1220629) (lf 1220629)) (node (lf 4094074917) (lf 131954281152570) (lf 4094074917) (lf 4094074917)) (node (lf 15101304989) (lf 1130494776001740822) (lf 15101304989) (lf 15101304989)) (node (lf 3244321) (lf 8191147093527231856678) (lf 3244321) (lf 3244321))) (node (node (lf 15944730714125) (lf 963862686348263464) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953567408) (lf 981902379396579414) (lf 12953567408) (lf 12953567408)) (node (lf 131407143526567) (lf 1130512369530224682) (lf 131407143526567) (lf 131407143526567)) (lf 3244369)) (node (node (lf 56628540203047) (lf 1008900881645305900) (lf 56628540203047) (lf 56628540203047)) (node (lf 1495239061920104516) (lf 16107044970) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507192074417) (lf 7305649318299359805448) (lf 132507192074417) (lf 132507192074417)) (lf 3219847))) (node (node (node (lf 352267) (lf 9150395794262824747036) (lf 352267) (lf 352267)) (node (lf 130304007577771) (lf 1035927976698921014) (lf 130304007577771) (lf 130304007577771)) (node (lf 119311441649815) (lf 138004682154094) (lf 119311441649815) (lf 119311441649815)) (node (lf 210014640521278) (lf 1044917583901622294) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 14295670933) (lf 8264952085320225423400) (lf 14295670933) (lf 14295670933)) (node (lf 93696104730988573316399126) (lf 112157300195386) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101321431) (lf 1130507970409906202) (lf 15101321431) (lf 15101321431)) (node (lf 3244331) (lf 8781695105466144456742) (lf 3244331) (lf 3244331))) (node (node (lf 2080595991) (lf 8855473075661373751336) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 136352327729252) (lf 15235326147) (lf 15235326147)) (node (lf 62129454243881) (lf 1130517868430622782) (lf 62129454243881) (lf 62129454243881)) (lf 3490139)) (node (node (lf 26940786663461) (lf 1008905279020417076) (lf 26940786663461) (lf 26940786663461)) (node (lf 1827025) (lf 963886875201421396) (lf 1827025) (lf 1827025)) (node (lf 13651122103079349665842) (lf 7969759126551875895304) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 954848888546885639)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112163071557639) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 89464347790445215167578120) (lf 119858847760436) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 131956429430988) (lf 9150593984532266614870) (lf 131956429430988) (lf 131956429430988)) (node (lf 958517) (lf 6051198665889813790732) (lf 958517) (lf 958517))) (node (node (lf 385055) (lf 1035933477881298972) (lf 385055) (lf 385055)) (node (lf 62125695672361) (lf 7896125297933001785398) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101272279) (lf 1130484879725854732) (lf 15101272279) (lf 15101272279)) (node (lf 3293449) (lf 7674728324857902694426) (lf 3293449) (lf 3293449))) (node (node (lf 14563844233) (lf 918839888374759464) (lf 14563844233) (lf 14563844233)) (node (lf 171531867439144) (lf 7114358842) (lf 171531867439144) (lf 171531867439144)) (node (lf 6778806339) (lf 138004682096672) (lf 6778806339) (lf 6778806339)) (node (lf 3309881) (lf 8560226106682844512324) (lf 3309881) (lf 3309881))) (node (node (lf 15235080355) (lf 954868685662224428) (lf 15235080355) (lf 15235080355)) (node (lf 1630279) (lf 126458065109076) (lf 1630279) (lf 1630279)) (node (lf 58830516477995) (lf 1130534362313244752) (lf 58830516477995) (lf 58830516477995)) (lf 3359083))) (node (node (node (lf 2483200005) (lf 92369446043676) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 8486457135990288580660) (lf 1400875) (lf 1400875)) (node (lf 8043744303020015894674) (lf 1117012562409242714) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130775) (lf 7231817308207136849932) (lf 16712130775) (lf 16712130775))) (node (node (lf 3422773267) (lf 9150503880653881835548) (lf 3422773267) (lf 3422773267)) (node (lf 3691421747) (lf 9150620988537844842550) (lf 3691421747) (lf 3691421747)) (node (lf 122610245001371) (lf 137998641659924) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162391) (lf 7674593222366639472676) (lf 3162391) (lf 3162391))) (node (node (lf 85232590831888008332066826) (lf 8486421100596199784488) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4094074925) (lf 16644571256) (lf 4094074925) (lf 4094074925)) (node (lf 61029808365639) (lf 1130500274633703462) (lf 61029808365639) (lf 61029808365639)) (lf 3342663)) (node (node (lf 99517413499043) (lf 954857685714108460) (lf 99517413499043) (lf 99517413499043)) (node (lf 12175328519691929477130) (lf 15033204832) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 13503521126143666995246) (lf 5682263782215928414216) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3391859))) (node (node (node (lf 319495) (lf 774704904928591900) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 1080962874132430900) (lf 26941055131661) (lf 26941055131661)) (node (lf 1761367) (lf 1117024657037197418) (lf 1761367) (lf 1761367)) (node (lf 958525) (lf 7231817312605183361044) (lf 958525) (lf 958525))) (node (node (lf 46732801122309) (lf 1116978477548781596) (lf 46732801122309) (lf 46732801122309)) (node (lf 93091568025196665124454420) (lf 14362001466) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1826911) (lf 1130512368188047382) (lf 1826911) (lf 1826911)) (node (lf 3178789) (lf 8560145025396877279270) (lf 3178789) (lf 3178789))) (node (node (lf 86322065875085) (lf 8486484150990983086120) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 117660629942358) (lf 1597507) (lf 1597507)) (node (lf 135805189808295) (lf 1130531061228175402) (lf 135805189808295) (lf 135805189808295)) (lf 3391829)) (node (node (lf 88859811120685952419553286) (lf 1035922479409578028) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 112713566560397) (lf 9150548943038434689100) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789224625) (lf 8781388844198808289288) (lf 132506789224625) (lf 132506789224625)) (lf 3441021))) (node (node (node (lf 80999653353768227677749252) (lf 105563585724444) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 918839889314283574) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609976533143) (lf 137997836353544) (lf 122609976533143) (lf 122609976533143)) (node (lf 3219847) (lf 8560036930209727168534) (lf 3219847) (lf 3219847))) (node (node (lf 7822230220957683957892) (lf 8855247895680004816936) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015642742935) (lf 116554944118842) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690018385) (lf 1130517866014703642) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522861) (lf 8560262121186212380714) (lf 3522861) (lf 3522861))) (node (node (lf 6375596055) (lf 98967589650476) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 131954281152618) (lf 14161633475) (lf 14161633475)) (node (lf 66527500738601) (lf 1130534361105285182) (lf 66527500738601) (lf 66527500738601)) (lf 3318163)) (node (node (lf 3288670247) (lf 1080962874132086836) (lf 3288670247) (lf 3288670247)) (node (lf 1958091) (lf 9150593983432754987092) (lf 1958091) (lf 1958091)) (node (lf 2007251) (lf 8191210127429340741640) (lf 2007251) (lf 2007251)) (lf 11274616839)))) (node (node (node (node (lf 1335443) (lf 12885770247) (lf 1335443) (lf 1335443)) (node (lf 97318121824393) (lf 12080463924) (lf 97318121824393) (lf 97318121824393)) (node (lf 6107619411) (lf 8855473100950141190230) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 7010429357724455305228) (lf 2023543) (lf 2023543))) (node (node (lf 3288473613) (lf 112160655638556) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914795094032) (lf 918834386655871030) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16711885013) (lf 1130493675819008012) (lf 16711885013) (lf 16711885013)) (node (lf 3244301) (lf 765703198936973344) (lf 3244301) (lf 3244301))) (node (node (lf 118757323341960) (lf 1116998271979421736) (lf 118757323341960) (lf 118757323341960)) (node (lf 33539064422427) (lf 131948912394298) (lf 33539064422427) (lf 33539064422427)) (node (lf 15504007331) (lf 1130500274499485732) (lf 15504007331) (lf 15504007331)) (node (lf 3162431) (lf 8781695125257353756746) (lf 3162431) (lf 3162431))) (node (node (lf 1351717) (lf 105564659859500) (lf 1351717) (lf 1351717)) (node (lf 1468229559387742214) (lf 119861129461846) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16175177933) (lf 1130531064717836382) (lf 16175177933) (lf 16175177933)) (lf 3539307))) (node (node (node (lf 10000343173) (lf 8043537106642709839900) (lf 10000343173) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 963869283015376948) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12544308436063486623812) (lf 1080987063388242016) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16577650871) (lf 891789696731185164) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403094675) (lf 8486466129995403804700) (lf 10403094675) (lf 10403094675)) (node (lf 12282405043) (lf 112163071557690) (lf 12282405043) (lf 12282405043)) (node (lf 9224362949183415074970) (lf 1130507970007253012) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293463) (lf 7969849213937586257956) (lf 3293463) (lf 3293463))) (node (node (lf 10470252690) (lf 8265096200508301541416) (lf 10470252690) (lf 10470252690)) (node (lf 4228341815) (lf 1080976073640771660) (lf 4228341815) (lf 4228341815)) (node (lf 65427854647335) (lf 1130517866820010022) (lf 65427854647335) (lf 65427854647335)) (lf 3293515)) (node (node (lf 99517413499013) (lf 8265105209906579554348) (lf 99517413499013) (lf 99517413499013)) (node (lf 120410282221763) (lf 136354475212896) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856913489) (lf 693629111553441800) (lf 62129856913489) (lf 62129856913489)) (lf 3252619))) (node (node (node (lf 1188959098322862084) (lf 7527082315773431414812) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941055082509) (lf 1080962874132480052) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232641470535) (lf 137999716098084) (lf 52232641470535) (lf 52232641470535)) (node (lf 1941725) (lf 8191102047635353419796) (lf 1941725) (lf 1941725))) (node (node (lf 12147925139) (lf 864785697729773608) (lf 12147925139) (lf 12147925139)) (node (lf 1098977826827436180) (lf 15435874362) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332690001951) (lf 1103509462121775126) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211559) (lf 7969903258232626429990) (lf 3211559) (lf 3211559))) (node (node (lf 120956816408724) (lf 8486511172588747358248) (lf 120956816408724) (lf 120956816408724)) (node (lf 5033746499) (lf 1035947773948379226) (lf 5033746499) (lf 5033746499)) (node (lf 9076843046387410583718) (lf 1130514568956166192) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3539285)) (node (node (lf 127005875314855) (lf 864791196093300788) (lf 127005875314855) (lf 127005875314855)) (node (lf 8707854109071898132676) (lf 1035940071327170636) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1085498367650955440) (lf 7231871349203642138632) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 3359103))) (node (node (node (lf 95118293049477) (lf 981870486714007580) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693858444) (lf 105565330948150) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9076798002144061571222) (lf 1130500272620437512) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293443) (lf 7674728322658879438870) (lf 3293443) (lf 3293443))) (node (node (lf 10256777031044682629126) (lf 105564391030824) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1107989974220161190) (lf 1008923970718318650) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1585320401457315920) (lf 1130534358689366042) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260721) (lf 8560262124484747264048) (lf 3260721) (lf 3260721))) (node (node (lf 1335331) (lf 9150395803058917769260) (lf 1335331) (lf 1335331)) (node (lf 55531042021443) (lf 117661435084876) (lf 55531042021443) (lf 55531042021443)) (node (lf 132506789404841) (lf 1130534361507938372) (lf 132506789404841) (lf 132506789404841)) (lf 3514795)) (node (node (lf 7046766631) (lf 954868686199095348) (lf 7046766631) (lf 7046766631)) (node (lf 1071978771065159878) (lf 1117009263874310228) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 2023635) (lf 7674728314962298044424) (lf 2023635) (lf 2023635)) (lf 1116985074618007563))))) (node (node (node (node (node (lf 548869) (lf 112155286781959) (lf 548869) (lf 548869)) (node (lf 2751766537) (lf 1035933479491911732) (lf 2751766537) (lf 2751766537)) (node (lf 1513271052884082704) (lf 8265123247394833252438) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 1859795) (lf 8560262102494514708488) (lf 1859795) (lf 1859795))) (node (node (lf 112160656171140) (lf 1116978477548388380) (lf 112160656171140) (lf 112160656171140)) (node (lf 3154468903) (lf 119858981978166) (lf 3154468903) (lf 3154468903)) (node (lf 53332287348821) (lf 1130522262853320712) (lf 53332287348821) (lf 53332287348821)) (node (lf 3514795) (lf 6125057707475405668378) (lf 3514795) (lf 3514795))) (node (node (lf 14429642899) (lf 1008898681950650408) (lf 14429642899) (lf 14429642899)) (node (lf 3691421737) (lf 1035947767908483130) (lf 3691421737) (lf 3691421737)) (node (lf 1013431976714764496) (lf 138001460477984) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3408183) (lf 8781541996272953114686) (lf 3408183) (lf 3408183))) (node (node (lf 6644129827) (lf 105564659466284) (lf 6644129827) (lf 6644129827)) (node (lf 117111747289283) (lf 13691076684) (lf 117111747289283) (lf 117111747289283)) (node (lf 131957033582760) (lf 1130534361642156102) (lf 131957033582760) (lf 131957033582760)) (lf 3506533))) (node (node (node (lf 872488965) (lf 15435874315) (lf 872488965) (lf 872488965)) (node (lf 128104447385737) (lf 918833286741590068) (lf 128104447385737) (lf 128104447385737)) (node (lf 14295916739) (lf 1008926170412744794) (lf 14295916739) (lf 14295916739)) (node (lf 974951) (lf 7969660049559096819724) (lf 974951) (lf 974951))) (node (node (lf 3288604689) (lf 126454307012636) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607913) (lf 8486484158687564480566) (lf 132504104607913) (lf 132504104607913)) (node (lf 52232909840411) (lf 1130512367516958732) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293455) (lf 1044926379994693664) (lf 3293455) (lf 3293455))) (node (node (lf 32437539397651) (lf 123156577386536) (lf 32437539397651) (lf 32437539397651)) (node (lf 11584834534455804051498) (lf 14362869846) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 13134604253569890156580) (lf 1130517866685792292) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3260741) (lf 8781695136252470034526) (lf 3260741) (lf 3260741))) (node (node (lf 55528894341157) (lf 123156845821996) (lf 55528894341157) (lf 55528894341157)) (node (lf 126458200121538) (lf 131955757547606) (lf 126458200121538) (lf 126458200121538)) (node (lf 62129856929895) (lf 630578716770140168) (lf 62129856929895) (lf 62129856929895)) (lf 3375473))) (node (node (node (lf 13221601413) (lf 8855193845887406506012) (lf 13221601413) (lf 13221601413)) (node (lf 11544125602) (lf 981883681927544884) (lf 11544125602) (lf 11544125602)) (node (lf 121510599237829) (lf 1080990361923141732) (lf 121510599237829) (lf 121510599237829)) (node (lf 13872496543863466164312) (lf 7969849200743446724620) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12013756563) (lf 1008892085552283676) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 12885721146) (lf 1482805) (lf 1482805)) (node (lf 14832853149) (lf 1130488178931875862) (lf 14832853149) (lf 14832853149)) (node (lf 3522845) (lf 8560289139485441769508) (lf 3522845) (lf 3522845))) (node (node (lf 1286173) (lf 9150539916047970631720) (lf 1286173) (lf 1286173)) (node (lf 1573055) (lf 116561118314580) (lf 1573055) (lf 1573055)) (node (lf 131407277777063) (lf 1130500274902138922) (lf 131407277777063) (lf 131407277777063)) (lf 3490125)) (node (node (lf 810742502202318980) (lf 8486484153190006341676) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 44535388921869) (lf 15435907174) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657386792662138928) (lf 6125057697579801018376) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 3473785))) (node (node (node (lf 11275411588) (lf 8486313007608072929308) (lf 11275411588) (lf 11275411588)) (node (lf 11068316686594672459788) (lf 918834384642457654) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 103367511432038939215151126) (lf 138002266234954) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7449862207) (lf 8781695095570539806740) (lf 7449862207) (lf 7449862207))) (node (node (lf 14295474325) (lf 810740295796162600) (lf 14295474325) (lf 14295474325)) (node (lf 4228309015) (lf 981896874993221690) (lf 4228309015) (lf 4228309015)) (node (lf 12913153249393756520478) (lf 1130494776270176282) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3408169) (lf 8191327237512327004198) (lf 3408169) (lf 3408169))) (node (node (lf 2214846487) (lf 92366091092008) (lf 2214846487) (lf 2214846487)) (node (lf 13356277955) (lf 123158188081248) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755045) (lf 1130511271360757822) (lf 66527500755045) (lf 66527500755045)) (lf 3359067)) (node (node (lf 126456052383911) (lf 918833285130829876) (lf 126456052383911) (lf 126456052383911)) (node (lf 8707854109071898083468) (lf 9150621000632472748108) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811091) (lf 8191102041038283653128) (lf 811091) (lf 811091)) (lf 3506559)))) (node (node (node (node (lf 286739) (lf 7114014731) (lf 286739) (lf 286739)) (node (lf 7046832169) (lf 112162266251316) (lf 7046832169) (lf 7046832169)) (node (lf 16174948557) (lf 9150566962934502342742) (lf 16174948557) (lf 16174948557)) (node (lf 991349) (lf 5534689831825006821388) (lf 991349) (lf 991349))) (node (node (lf 253969) (lf 963875883843239964) (lf 253969) (lf 253969)) (node (lf 7449468967) (lf 12214681654) (lf 7449468967) (lf 7449468967)) (node (lf 123709622509781) (lf 1130534357481406472) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211529) (lf 7674593216869081333786) (lf 3211529) (lf 3211529))) (node (node (lf 10134659209) (lf 1080956277062320168) (lf 10134659209) (lf 10134659209)) (node (lf 171527438237736) (lf 1035951066443415610) (lf 171527438237736) (lf 171527438237736)) (node (lf 123709823844560) (lf 138003608223776) (lf 123709823844560) (lf 123709823844560)) (node (lf 3211577) (lf 8781650082664010203198) (lf 3211577) (lf 3211577))) (node (node (lf 15235063971) (lf 94565114003500) (lf 15235063971) (lf 15235063971)) (node (lf 112163408068740) (lf 119860995244116) (lf 112163408068740) (lf 112163408068740)) (node (lf 61030076801099) (lf 1130534361910591562) (lf 61030076801099) (lf 61030076801099)) (lf 3424615))) (node (node (node (lf 1409392645) (lf 6641584557038233780252) (lf 1409392645) (lf 1409392645)) (node (lf 1044928033423917192) (lf 7896161325630509187124) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14430134419) (lf 1035947768177016922) (lf 14430134419) (lf 14430134419)) (node (lf 7986798647) (lf 6051225687487578062860) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675923) (lf 8265060165114212745244) (lf 1543675923) (lf 1543675923)) (node (lf 131954281685164) (lf 1080963973644058678) (lf 131954281685164) (lf 131954281685164)) (node (lf 1558295504352788506) (lf 1130534357749841932) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195157) (lf 1071984262045827104) (lf 3195157) (lf 3195157))) (node (node (lf 50031738740763) (lf 131952670539816) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124085) (lf 15436611686) (lf 4094124085) (lf 4094124085)) (node (lf 61029942616135) (lf 1103512761596231716) (lf 61029942616135) (lf 61029942616135)) (lf 3227975)) (node (node (lf 88255274378863047984037892) (lf 131952938975276) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 58829979607107) (lf 14630600794) (lf 58829979607107) (lf 58829979607107)) (node (lf 7584210991) (lf 7453115184498247565320) (lf 7584210991) (lf 7584210991)) (lf 3482023))) (node (node (node (lf 7231862348606289805445) (lf 94568469331996) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1417261) (lf 8855446060660679245876) (lf 1417261) (lf 1417261)) (node (lf 9002984002601856041108) (lf 1080990361923174502) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1121531563521933528) (lf 8781695091172493295628) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 29139004465171) (lf 1080949679992897564) (lf 29139004465171) (lf 29139004465171)) (node (lf 4094074901) (lf 136352327729210) (lf 4094074901) (lf 4094074901)) (node (lf 14832804045) (lf 1130496975025029142) (lf 14832804045) (lf 14832804045)) (node (lf 3277089) (lf 8560081975002093977638) (lf 3277089) (lf 3277089))) (node (node (lf 18143888187405) (lf 8855401018067335692328) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581246) (lf 1008923977160851542) (lf 1581246) (lf 1581246)) (node (lf 127008828350631) (lf 1130514568553513002) (lf 127008828350631) (lf 127008828350631)) (lf 3293521)) (node (node (lf 88858040197222780681601030) (lf 94565114347564) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1495239061920104460) (lf 16643981418) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507191877809) (lf 7674584199774221926408) (lf 132507191877809) (lf 132507191877809)) (lf 3375485))) (node (node (node (lf 614411) (lf 864791194482688028) (lf 614411) (lf 614411)) (node (lf 95119232770189) (lf 100062672142390) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609976631495) (lf 1130480481410842632) (lf 122609976631495) (lf 122609976631495)) (node (lf 3162371) (lf 7305658333195195957270) (lf 3162371) (lf 3162371))) (node (node (lf 99516339626117) (lf 810740298614734888) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015642841255) (lf 1080976068271767610) (lf 105015642841255) (lf 105015642841255)) (node (lf 14967070935) (lf 1130511268944838682) (lf 14967070935) (lf 14967070935)) (node (lf 3309867) (lf 8781505956480817807402) (lf 3309867) (lf 3309867))) (node (node (lf 4228112411) (lf 1116985074618548264) (lf 4228112411) (lf 4228112411)) (node (lf 13624729795) (lf 126456722964582) (lf 13624729795) (lf 13624729795)) (node (lf 66527500754985) (lf 1130522266477199422) (lf 66527500754985) (lf 66527500754985)) (lf 3539291)) (node (node (lf 2751782949) (lf 98962757861428) (lf 2751782949) (lf 2751782949)) (node (lf 1958097) (lf 9150548947436481200212) (lf 1958097) (lf 1958097)) (node (lf 2023669) (lf 8560054936911655288840) (lf 2023669) (lf 2023669)) (lf 954848888546885643)))) (node (node (node (node (lf 1204357) (lf 112163071557643) (lf 1204357) (lf 1204357)) (node (lf 97318121824421) (lf 123157382692916) (lf 97318121824421) (lf 97318121824421)) (node (lf 1728595) (lf 1035945568885309526) (lf 1728595) (lf 1728595)) (node (lf 2040053) (lf 6124985642184786214924) (lf 2040053) (lf 2040053))) (node (node (lf 9961448981879765155846) (lf 105563586117660) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 11215841098488869093392) (lf 8043699250522946633782) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711885015) (lf 1130485979237498892) (lf 16711885015) (lf 16711885015)) (node (lf 3326217) (lf 8560262112390119358490) (lf 3326217) (lf 3326217))) (node (node (lf 10067542152) (lf 954868685393788968) (lf 10067542152) (lf 10067542152)) (node (lf 171531867422760) (lf 131948912345146) (lf 171531867422760) (lf 171531867422760)) (node (lf 6778806307) (lf 1130494776941264932) (lf 6778806307) (lf 6778806307)) (node (lf 3359035) (lf 8560262135479863541828) (lf 3359035) (lf 3359035))) (node (node (lf 12013887651) (lf 963875884916981804) (lf 12013887651) (lf 12013887651)) (node (lf 56630687883331) (lf 14227947604) (lf 56630687883331) (lf 56630687883331)) (node (lf 1630363545429098570) (lf 1103509466550960216) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3391851))) (node (node (node (lf 4630683653) (lf 7527028272577902870556) (lf 4630683653) (lf 4630683653)) (node (lf 32438747504683) (lf 8855392017465150701620) (lf 32438747504683) (lf 32438747504683)) (node (lf 1744981) (lf 9150666044325327929434) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 738667307118886924) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570256915) (lf 8486457122796149047324) (lf 5570256915) (lf 5570256915)) (node (lf 3959857203) (lf 1080963973644107830) (lf 3959857203) (lf 3959857203)) (node (lf 9224371956933029675210) (lf 1130494775867523092) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211543) (lf 8191102056431446442020) (lf 3211543) (lf 3211543))) (node (node (lf 85232590957989897477251082) (lf 8855355982071061905448) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4094074909) (lf 963882483328925772) (lf 4094074909) (lf 4094074909)) (node (lf 56631493189671) (lf 1130507971215212582) (lf 56631493189671) (lf 56631493189671)) (lf 3162443)) (node (node (lf 99517413531813) (lf 8855392013067104190508) (lf 99517413531813) (lf 99517413531813)) (node (lf 12175328519691862294538) (lf 126458870415456) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194343) (lf 666607513789169672) (lf 16175194343) (lf 16175194343)) (lf 3424627))) (node (node (node (lf 581639) (lf 9150359765465805717532) (lf 581639) (lf 581639)) (node (lf 33538124898341) (lf 1035926877456089140) (lf 33538124898341) (lf 33538124898341)) (node (lf 52232775721031) (lf 137998105485324) (lf 52232775721031) (lf 52232775721031)) (node (lf 25502318652) (lf 738671705165398036) (lf 25502318652) (lf 25502318652))) (node (node (lf 10182836931262867980292) (lf 9150666010240467468316) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 99517816152213) (lf 14630469690) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332690034775) (lf 1130514567211335702) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195173) (lf 7674728331454972461094) (lf 3195173) (lf 3195173))) (node (node (lf 121506572230797) (lf 981877084857778216) (lf 121506572230797) (lf 121506572230797)) (node (lf 4765294659) (lf 1080981571198910550) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394310) (lf 1130534359763107882) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424597)) (node (node (lf 88859811120685952352403462) (lf 9150620983040286703660) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121510062301381) (lf 8265123241897275113548) (lf 121510062301381) (lf 121510062301381)) (node (lf 1085498367919587536) (lf 6272640657369000624136) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3473789))) (node (node (node (lf 81000833945388945089052676) (lf 10469457948) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693907620) (lf 954868686333313078) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 135804116066455) (lf 1130493675550572552) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227907) (lf 7969849206241004863510) (lf 3227907) (lf 3227907))) (node (node (lf 1237015) (lf 9150395800859894513704) (lf 1237015) (lf 1237015)) (node (lf 135802505322647) (lf 1080980466318344250) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690018337) (lf 1130522264061280282) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178801) (lf 8781695107665167712298) (lf 3178801) (lf 3178801))) (node (node (lf 6375858207) (lf 7896017206044386557996) (lf 6375858207) (lf 6375858207)) (node (lf 15235375299) (lf 136352327729258) (lf 15235375299) (lf 15235375299)) (node (lf 66528037642281) (lf 1130512371275055172) (lf 66528037642281) (lf 66528037642281)) (lf 3408225)) (node (node (lf 26940786663433) (lf 1116991671687921716) (lf 26940786663433) (lf 26940786663433)) (node (lf 1827015) (lf 1035944469373681748) (lf 1827015) (lf 1827015)) (node (lf 2007219) (lf 8560145008904202862600) (lf 2007219) (lf 2007219)) (lf 11274616843)))) (node (node (node (node (lf 1597587) (lf 131954281152519) (lf 1597587) (lf 1597587)) (node (lf 128104984289447) (lf 131953475846196) (lf 128104984289447) (lf 128104984289447)) (node (lf 5839151171) (lf 9150621006130030886998) (lf 5839151171) (lf 5839151171)) (node (lf 991351) (lf 7231790286609372577804) (lf 991351) (lf 991351))) (node (node (lf 5435957261) (lf 116558702215196) (lf 5435957261) (lf 5435957261)) (node (lf 11216124826914660876304) (lf 8855392018564662329398) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16711950553) (lf 1130494775330652172) (lf 16711950553) (lf 16711950553)) (node (lf 3162383) (lf 882796790993436704) (lf 3162383) (lf 3162383))) (node (node (lf 14496743560) (lf 112161460944936) (lf 14496743560) (lf 14496743560)) (node (lf 34638576115755) (lf 136347495776314) (lf 34638576115755) (lf 34638576115755)) (node (lf 57731139264581) (lf 1130507971080994852) (lf 57731139264581) (lf 57731139264581)) (node (lf 3277119) (lf 8560262142076933308496) (lf 3277119) (lf 3277119))) (node (node (lf 55528894275619) (lf 1116998272247857196) (lf 55528894275619) (lf 55528894275619)) (node (lf 12027736550504384708614) (lf 123159664394326) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175177901) (lf 1130534363252768862) (lf 16175177901) (lf 16175177901)) (lf 3211631))) (node (node (node (lf 11074084997) (lf 8264898035527627112476) (lf 11074084997) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 8486466143189543338036) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12544308436063486623764) (lf 8855473106447699329120) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2039929) (lf 6125057699778824273932) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 9150548916650155622428) (lf 14161191059) (lf 14161191059)) (node (lf 12148170915) (lf 116561118134330) (lf 12148170915) (lf 12148170915)) (node (lf 9224371956382669815962) (lf 1130512368053829652) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326231) (lf 8781505953182282924068) (lf 3326231) (lf 3326231))) (node (node (lf 119857237680274) (lf 954855486690852904) (lf 119857237680274) (lf 119857237680274)) (node (lf 4228341807) (lf 963886881375436884) (lf 4228341807) (lf 4228341807)) (node (lf 108203214782563847118798918) (lf 1130522264866586662) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342667)) (node (node (lf 810742502202319010) (lf 963864884968865836) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 14698504387) (lf 15435874404) (lf 14698504387) (lf 14698504387)) (node (lf 62129856913457) (lf 6272586614173472079880) (lf 62129856913457) (lf 62129856913457)) (lf 3375481))) (node (node (node (lf 9740061023700435124228) (lf 7822230220953321111580) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 90671650296583557193433100) (lf 1116991671688314932) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 47834326425623) (lf 137999850315814) (lf 47834326425623) (lf 47834326425623)) (node (lf 137455329968348) (lf 7969849205141493235732) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 14295408787) (lf 94569274638376) (lf 14295408787) (lf 14295408787)) (node (lf 134152566636692) (lf 868410) (lf 134152566636692) (lf 134152566636692)) (node (lf 6510338079) (lf 1130531059885998102) (lf 6510338079) (lf 6510338079)) (node (lf 3227943) (lf 8560199068592405823526) (lf 3227943) (lf 3227943))) (node (node (lf 120956816408716) (lf 1008898682622050344) (lf 120956816408716) (lf 120956816408716)) (node (lf 5570617411) (lf 119859653197914) (lf 5570617411) (lf 5570617411)) (node (lf 9076870068535266164902) (lf 1130517867491098672) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359063)) (node (node (lf 127005875298467) (lf 100067638165556) (lf 127005875298467) (lf 127005875298467)) (node (lf 8117504253868195217548) (lf 112157300392012) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1085497268139327664) (lf 7305658325498614562824) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 3383707))) (node (node (node (lf 112710479093893) (lf 1008892084880883740) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719403) (lf 1116998272918945846) (lf 3288719403) (lf 3288719403)) (node (lf 9076770979996205891734) (lf 1130507969201946632) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3318163) (lf 8781695096670051434518) (lf 3318163) (lf 3318163))) (node (node (lf 10256777044238822162438) (lf 11274764328) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1107989974220161174) (lf 117654455763002) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1585320401457315872) (lf 137999715434528) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3309873) (lf 8560289146082511536176) (lf 3309873) (lf 3309873))) (node (node (lf 2617548835) (lf 864791195556429868) (lf 2617548835) (lf 2617548835)) (node (lf 55531042086981) (lf 119860458373196) (lf 55531042086981) (lf 55531042086981)) (node (lf 136904835915945) (lf 1130514570432561222) (lf 136904835915945) (lf 136904835915945)) (lf 3375461)) (node (node (lf 57727112241161) (lf 963875885453852724) (lf 57727112241161) (lf 57727112241161)) (node (lf 1712209) (lf 9150621005030519259220) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 8560181037701221892104) (lf 2023603) (lf 2023603)) (lf 105565330522123))))))
set_option maxRecDepth 524288 in
private def p36392 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x194c81e85c1189e30c458d823905321bdc338869f0db6025c81b812f19cd40f669e8d81206e1b8c33f873307360d7481dc3f31b1140e60be824ca06f060c0e8503581523412819c35d073540c61ae8463073d40be00e824ca05b01540e78fb702fa09346a3502b9aba0fc46ad502987e2360a813c0532021409605680b31f2633a2811c0530146083404b869f0d4619c433c868d0d72408602d901f800603ea80ec03f1ea1401e055900685370a6c04b501b8d361be63e686f894e302cc808498594e2261411c8ab6a033405404b5011a022025a80bc7bd0d712dc65ba85b116e1405635c90138f7a1a8a808c6a5201f3d9c07d5007812e170414dc6a705361bfe33f86fea0033f6c67c8175198d3f6e0b6817119b53ee6003839a9f6701ac0368ce89f5302ac0518c849f2b014c1688d9b861e03ec38686d58f961ad2361c05b0d6f025c33dcfb30d1919d62318102805f1e8436140018cb23f6c01781c70002112613b83d383220932000c3492002071c68a8fb9005e34c417082f519c2014c7ca80fb0d6a19c43468001043a323c01580a100b500067ed824f000200bc698826b1aae06040e3900105c20bd467080531a2a3ee47ca80fb0d6a19c436a867b0d6e19d4339806d089236541e98d9b0056019c6474d9b8ca600541aa83c11b1e0d641c78d7c8cf7009402181ad05a233121e9c18100da0f641e98d7d1b1e00e41ac80148893071c68a8fb905ea338417080531f2a03ec35a86710d9202a48038cfd000200bc7ed826b1aae40047d48d7d008e1aec33d87310c0a17c416c865302f605e427984fb09f2051c0a48d9b1b3e331422484f107ee0fcc07a84551b0e363c00e835d03c614ac1cf50079fb2051c0bc4fa99a623f7401c8d1501523384029806d1f72323c02d868d125a23fc338823b1f5140060178d31000207ac1038fdd191d071e0178d311a8a07bc0e390009ed73dac14b5001805e34c46a2817f00aa00047ed90011aca09ac6ab806d050e401c1a482e1201b3ef40e7500b8f7a40263518096a00f3f6c00090011aca34540508c8f200b00ec1a390038542019a800c02f1a8a3f6c1278659052609dc126801d1f2633f40358fff014e34527ffc28100aa3eba7fec1eb03c20b8407d4ffb821e33127fcc16d01f53fde014805a9feb08640334ff3852e3dac0e746cb8f961b6a017c0011fb609c47ce40019fb63454657824f06920b84000814702963f6467e400181363ee403481790d921b2c33886750d6a1a6c03a8001000600bc01380fb198a323c0878ce09fe309f47f7c18b04993fae1e183f107aa0f4c6c38d7d1b2a0d5c7f583f31b3d3fb63e5872a9fd7015c0b880970d3e1a8c33886790e921cbc20284d707313fa63e686a09fc70b841a44fdf814e3f9a7edcd151fb609246ab83491fbe0bd46a2828700aa34547dc806d1fc63f9e0bc8fe5812e3ecc3644fe39fbe345432d809b014232bc647803b1f7602147f0c10f02b93f7e1a482e11a2a3ee430285f919c2014c180834706a63e5407d86b50ce21b247ed8179013602846578c8f043a3f7601d80669fb7051c7ec8fa719f93f6632981409faf19c4346805a9fab073c7e9c6bb0f421b827e8c0fb00b61ad43e5868c9f9f05e406b86cb1f9b1f343574fcb8fbe1eca7e4c0a71f5d3f1e0548d949f2b02b40598f949f8b014c07d4fc385a200d40d64fc18cfe1b8a7dfc7e10f2f1f4c3cb4fbd8dc6025c33f86a69f77194c7da41c79f7234520dfc1bf0032071a7dcc65302ca059c67e8fb519c13ede0c181ce9f6b03040a24fb38f961a7a7d8c0ab1f5f0a5c7d6c6f71f5719c47d4c69f012d3e9e0a38149029633146578fa5808602127d1cd8707e2363a7d0c18903c13e7e0c481e28f5b171c342c6850f593e761a983469f37187c3358f339e66191a7ccc6010bf207742ac4f978082019a7caccfd1f27194c0a2470b8c7a042416182fe8d131a243854f91832606543064f8f893a3dc2343c6870f913e3615383529f1704241804f898c3e19b27c3c6470c1e1a0c3e04f8581ca3dfe30d8f7e8d171a2c7c1c7cf0cad3e063e884fc9eff0af416d4f7d8c6e3dc27bdc4ff0fa31ddc341c6830fa2195a7bcc18d00453dde315866c9eeb039c0ae4f618c32108c24984d101ce1132381c6571ec21c0a7b9c635092e3dc630b864c8f6f1edc2f647578f8a1d5a7b7c6170af618cc32547678fbe1d9a3afc7df0ebd3db63e2870297cf0e0c00a87250f9619ba5f2c6690b8a1f743ef87a697c713f43bcc7c30f8a1de2123c18b048d2f8630d82d897bb2f745f085650ae22f9a5f0cbeb0ace2f925eecbe317c215ac5ee4f6b8db61f2c37b471d8f961c727b4c7311ecf1e8435d4f658c2214a47b1c6570f063d863e287d4831b06340c7860c88f70fc423d4f5f817e10d27aec4cb07c53d6e319864e9eb3132c1f34f578b42197a328c6170ca13d562c685870c6619327a9c22300cd3d4611380669e9f1f2c3a44f4d81ba06d40114481890217f423d4f4b8cb6143a7a4cc83094e32227a3c4d30cbd3d161d684ab0cae1d9c7a1c7df0f9d09160c882449e831f043c0c7d30f013cfe1308f3d8cae1bcc3d787d69e77168479cc4cb0cbd3cde30585fd03ba0c0279ac3ad095d3cce3df8f318fbe1f72797c4270852008a796c4d7083a12aa795cb2709162caa794ca8509162a22323c60f0c8d) (ReplayFast.packedGroup 6 0x278667689cf869a1c5e38b8aca901f1abc37881c9069a2b2c3788ced0c0a17e417e87168f9f01547db81cf207233a2378cf9d0d5f03fc30285f90d5e1bc47dd8349068e0c0415082a703ba27642dc90bf13a91bc607f86af069203fc35785f10bf21bc415082a70492276467487cf043e07743258cfb13aa15ac4ed47cf99ce0a1c82f852b0b5a16e40e346f181fe0d1c357c6af0de233b43e782a10e2e0a8c30285f9101e260e0ee82fc901f16e483f8cfc8f9f1bc467686af0c0a17e419e899d13060a9c4ec82fd043e077467d89d50aca273a38bc33d14f91bc67dd834f0de20a8c4ce46f18c0a17e417f86af0be229f45ba833d19a60ba469b821f0c9635cc5bb857116d51abe4c782a115950cae2ac83f90ab903fe30285f901fe0cac37886af1f760d241a38301054e077458e8b190b7242fa357c6f1049e092419580ff101e203467486af19ce0a1c0c1824306921bb417087bd0dbe3eda357c5f10c0a085c67282d90d5e27ca378c0ff069e2b2a357c1a716290cae07f8f9d069a2b2a12fc6590826176a11bc5bb0b7103fe30285f906561c5c3ef86f101fe1abc7dd834906020d1c1a986530282051c1a481dd068e40948568fbb0cb6085c10e82a702c616e4038800114ba08dc0d38c450b5a312a11bc3311996097c67f8c7700a6059c036823701423f9a357c32b0e2e1f7c3e783310d5d261631484db0cd91abe62c865681ff26146768f93130a1abc6768fbb19a6014c12782491a9608dc4f08d371f6e1b8c3ba86bd06561c6c39187e9015a03ec07f81750c5219b24f0cfbb0c0a17e417f89e1069a29f24f0c5f10c0a085c68f82d913c2069c55646af930a2ae486390c90d5d431e17083491f760ba466946af9f760b841a48cd300a6093c2f885f91a6e433468f82190312086c10b8c7f0496192c6ac90c51a96028c12a805b194a1a3c86187cd197a1abc05790c706122dda866cfbb05c20d2412782491a96094412c8d59194a08748618116a1930b84860c349069d2ae61708985069233b24c2c33d130a0cec55c432b86620cac19d8985065a0ae455cd0c1049e092467449858676432419e898494a700b402f498594a6093c2f886050bf226141a68a7d05fa2dac0ee821b16de192c67d8a578ace2dda4c2c5f10c0a17e410b822505fa192c67d8a7d15720a9c4c285711559294e2f886050bf233941288ceb05b21ab417e81dd043e192c67d90cd14a6295c2b38a5ea19b069c1a78b6aa1970b9467350c9867a0cec860cfbb0c0a17e417f86ad869e29f2195c33106520cac15d82b9056e08dc86086ad14ba31cc127865b0be21814864815d05b641548558868a19318142fc8349068e0d4c10e810f06011ab66768c7f219232947dd8cd31a0e059c8618cbd00a603ec35a86bb0f961e8435686e1218e3edc01a8d370432347a864c25904aa347c1118d58a18343046768d0701424314028805b0d1a1a3c3e587cd0db61abc7db8d37218e329412c82551a3e085c6ac50c78ca6430c65e80d7028e0502861c6532185431632980270052329465e90c3817a05540a150c194ba0d1c028835319c6028418787150e261dd43d086950dc2016c7db802b19ce085c6724a5d868e3eec85685f10c0a17e41a982a706920b6c18081dd14ba16e452b90bf8b5a000285ec2b9067a0ca23b7c71b0e461dbc25650bb86521a2e34587168fbb1f7c3ee8f88a17333a42c98cf2a16f00fc03350b583ea34ea859c1f519cd3d267a48c72a16309fc1408d32a04b0a4c7ce467580a6354c6a6902502ea19d2857c35d002942b605e8f92a15742ac8568c9502923262856c14f029632ca855ccb519c6053464d50a98b7216ec14d50a79a16059c66b507da0fa331c0b28cc8a14b340c0b2816719d23eec667500fa01e0154849c6a5012d1ba63e586e8a0f7424c83d8ca0a147353c1f88d4ca14309241278ffea13f060c29d81d6a13b01547db81d50a76353284dc0972133404c7db50978f7a1b7a84ac0fb199d424e12e82551a354246366908f8f7a1a427fbc05503ee3fda846c5931a75422e0298097202a040a844c0ab012d421e2d4829ca10b1f7c38b4d858a6214ec6c2508385d22ac2840c0a7014631d283fcb6f0b5a2dc283ec16702da338a37cc6eb0df20a6283dc25119392ade55b85ad156141e61808348a0ef34ec29d8d7ea0eb1f3434d50739f5a0a62838cce719e614ec1f88cf09e8717b432b8f430f6541be835866ca0db183c7c4906b8cae3d0c3ee50699e621dfa833cd8107ee36427e5c5250bda3f2c3bf50659ec614923eac7d50cad418e0228084a0c33f8482a505f80da01540c19037047e1b7482ec7cd0dd5404e80986dea0b7015481b50598d3e1f2c34c5057808e022282ac03b0109414e4298867034e232a828c5a91631413e3298c31163604ac4694fe18cb63f82826c65b007600f40b04671804e3ee402f81d10d1a004c338872b073519fe82690370dc63ee433f8c830e6640ca826c65319ce34ec2c9835d163230bc1cd812f20971cd4340c0970d021aa27dcc6db0dc619c433f868d0e663ee2824c05f000a07427d4cfa9050a194c7d98ce91a9a354463d85c118622c6c0978679812e1a7c35186710cf21a343978fb99f72017a823c357208b025c1cd86a320871ef4397504184de092281fc6e30eea1cca81ec05500ae34e2627c06d050a)) (q (ReplayFast.packedGroup 6 0xf8c423850b107e100441b5165864604bc8b2516380a2353c6c483d3014a458a8b2c4a700d60fd40288d0b1a9e02841e99163849a34ec0c5828d22c334947ebc09703e200ac7eb515f8ca62eba8aecd9f08c633828adc3e91b2145661f48d94a29b45346c751579aa6354425383e91a9d4556003805ca2a734546ba8fa70646093c09c800f0479454689d8d4aa29f1aa404b514d8cce362a897c3230b26129c2548241048631ac3318339225d452e66d84a719ad45266cf84a71f45451e6c386671b0519de3de8676a27f437c89f51459ad235c41f884a71ad5450e85184a71aa54506001805ca27f352c1458d74a27b118c07e47179f6644f409c80b30e2d44f68668323224144ee8908d56a273340c0a48cb8a26f26748758d1aa26b0f0c202513380a203f2898c1e705c20d0a88fc0510032009488f512f830e06147a1512d88c6335a895ca57225342e467e5127995232bc25391258b260eda891c6671b1d44863338d52a1bf0a2486f50db83d6436a88fc05f03d6078a88ec2891a053d3e27c8f4ea2370ce47a1511985120c8c008801302720ebc12151178cce358a88ac2110cf3014433c46618cc20c947a1511388c6422a888c2ff03c1443e0288062a21b0c8c4c3510ba1ca0a0c6a54fd79fae1a7a884c14b09f220fa883d107051e0a4469b51079a8a0a346ba5029a052362a882d0f31939440e230910188ba3d0a87fc6671a9543ee18e83250cc243ea87ec59316113ef67de81d0a1f70d8c1b28f428f6b1f4c3da85eca1f3060c191824f047943de2ea82b0a1eb1ef435c8b1494f3194c53c833d158543ce02881f10056016a878c323068543be84786faa1db115427984f0a1d700ac103805aa1d3355c8318d30939f273c67550e780a20172414c65b0bf2180c036806f1a06353c85183f107d2118c241850b1aa213e441450e5851209fc6ac50e389f2118c57e50e180a200b402e50df8522355a86ec2e71ad5436e29581e2a04313e42054fd180a240843ba86e3039e003c0028fd0a043014434a86bd2041436680981d49a27344c2e68d14a1af199c6ab50d59a06418c67f50d38baa0ab2868cd5905d633427f4c015012e3fa433946ef8eea1bba867c5cd0b713fbe68e8fef1a8d43368668cfca0c7062c83150cd8646355a39ac7210e6943261358248a18f416404b50bf8f9a1a8404b4f4f812e102c7a7869ea12302c40578ce71f76333283fcd4706463562831c2690495366e8488178996301446808c9f014205e40138cb10d9d33de30085f9065531160288099188932c602e87a10d25311603a805d16d7423c34e4b15816603ea55cc32304792ab620e84d7095929f6036823c94bb16dc30085f90cb2297252fcf93017a058a52ec55707d6175a52bc2bb118f01647dd90ad022d1c663e987188c9b0144050816702f203ec22cd0170d990aee463864d19661ab452b82bb18e604540878353198e11645aa42bb8576231c1068cea94af042430285f91f3a0bfa463c64d19660aec0f588c7149b00f403348c78d5a0b8415d81eb0ca617e43018c7300a2231c671820703f6084c0508ce519ce33ec0c482f503c6331c83e852b0a9633c45268cf90906118c0808c0d0d6a1f2c36484d902f529360288a4d08aa040435d87a10e620e72526c0a100a2194c27884f307e605ec67986cd06ba1ef4397839a92af11542788cf8918f0d3c463834712ad291e30285f905f9255e3268cb30d5a18142fc811105fd231e4ab8cfb19ee014415d81eb1482231c02e86910f7a1d3415d81eb056216ec2ea8cf5081613ec67148c7814a231c1584a41804e00ac64c89cf99ca09c4154445999ee116422d8cf907ee33c24abc2130575231e2ea8cf48c9b033415d865b12ae0c34326815d118e0d4c5bb8897093a034c5a348c78cb6033415d8957061a19340ae82d119ca194c4e78497093e13c467c899d2156230c26c88c6939f196c0ae88d52156267613890628c9b033432d85f10bf2180c226864d1806034c0ae88d492af033430285f105b62872340c6810ea124362f8860505b519f63ba867c8e2f336c3338ce08cf7025c33d805c8287005c01d816302851ab6356871711e70cec1a746878d0e1d6a356c3490d5a43041a28ced0be2194c30288f305b60374072814291e70aec2f886530bf20c2c1838a4714be193424b849f1482293420e84e1130a211625687e10ed31f4c3b447c38f8a1f0a407c6a7012d1fe66768fbb19a50aee07f82bb0676203a15dc0ff121a17c430282bb19c642b44e782db0fc223cc3e9832f056e1c6419442bb933a03fc15d890d0be218144e783490fc21f4c38c87690ff2033416d86f111e51fe632980ff12ae1fe4084894d083a138425647f9998e42b465847658eca1df43f347558fa61d5215dc16701fe24342f88605139e1f843e9871905760ccc197884511e6039416d42bb81fe24343fc90bd06520aec15b8d9a939f194c4ab865b139e25bc7c484d509b213844af894d13c3125428449cf8be217e43268497093e25344c2895e933b03fc407c34f12351bc619782b7065103fe07f86af0de2203c7dd899d19a6341c0b380531ab2194c0a2801d049a352c13f806d1f9126767dd89cf0c0a17e417f480f8de21abc07f899d101e339a4cec3d313c2077452b834d1339295e2f885f90cb209dc10d834d0c9633ec5b58a5716dd) (q (ReplayFast.packedGroup 6 0x1ef4346872f2322464c6b18d7922b6465632c83ff0b82176c58ec5b1163935e602880970d461ef439786a10f9a1bac33c839b03d6080c00983571a5208f46bc8189009a093c0e0519387e2367c6c1828b00a2025c34f87cb0d1a1a8c3de872f23221a843e686eb0e920fa46c89193215e14ac2978d9d043e078c0be85b10485464e145865306aa004c1e08243078616a420351919b3e360c0288d410a7646268aa839aa01704b42048d9f00d6354c8c4900b1ae205bc7eb5189a3122c062048b010142343a8c7c59306462b7a8c6cd411b3e18042fc8d8323171584897c53b16312c0609684091b3e362c035812300a22c046b8900b1aa60a2c8978d4106920b8417a900114e2452a897c12d0812367c8058d53201b0a2c03580510692343c17081652019402e035805107a635041268349051e05f40c582e11a5207c40e786e30eea1a9c8c08096960304b42048d9f00d601440b78291012e1a843e686c10dd62c041e98d530b260c8c8978243001e04ca580c12d0812367c035816f00a20a4404b86a10f9a1bac6a08b011aa6164c191818304852c062048d41025a367c035816f00a20a4404b8b011ac607dc7f585c12016364284dc58f1e85402e6b181f700a209340be83eb1f7a14ec6c14feb8522025c34f87cb0dee0a72580c6a10f9a19cc34f87cb0d3210240358051219209241268cad049e05f401383aba30e01d41d5812982520052204d09b228604b403581710812426c8058feb1aea0a2c02880970d461ef435c872f0d3e1f2c3a486c907d22c046b6834905c20bd48c2cb1519b145660288653226a169c8ac513580a2194c89a51598816101c26b83c307320d541e05135a15e0e741aa84d7226a0f02805d09b2016450e05080a5209f0fa4686500b825a01ac0b88409201635d41458051012e1a8c3de86df0e5e1a7c3e587490d92426c1f883e9209e2c061f884d9160205ec684504fa09e3602884c1791a01413e14580511a7a35b40c1853b06920b840eb500b825a426c2048feb82e201ac3338feb014a45627f5c28900a2025c34f86a30f961ef43a4872f07e2361c8ac8b0180a2194c27084d9073210141aa83c30781102684d83f1025a05c403585f90c063fac6ba840907a6450c6a5834923120b8417a8ccf0906340c05984630c9a422c09585b316011026805812d1fd635d484d81230cb64624124824d03160fa42049107050a0a3c1a38d351a2e34f415090c9193e142c0af8d01040e4422204c653049a00841e083c307d2062c124824f0bf20fc4300856102e201ac0288659012e1a7c3e586990e92461c8c290c90106176c26c918b209e102469e853b1b01462e2d485ad20a204ac4684d75800235d2805cfeb21360fc4096817100d601446ab8d331a960a3c8c4900b0dbe0a3c1a482e103f64272529c0511a8a35946be81f714a53fae84d812d23123fac1e990d6a313028c04c80a522ae0fa46af90c919553fae096833b220e426c0b8806b00a2025c34f87cb0d32199c7f55187804e01e28c2cc9f194e32748b0c53b03e219e27f5c06b0ca6355c124824d049e00840c583c11a620f0c7f5802b00f232ba84dc12d094e363c8b08d4f051605c403580512136025c8c1c0a11a15426e09684a71b1e45846a7828b02e2014435187bd0d721b7c891909b1ad545862539161014602646ae90c91951426e1a482e122fa426c69d517d80a207ec7db517185ca34ea8b0c12d094e363c0b8806b00a20f4c1268d3b03160a3c8b0412d87ea0fbc096511581464452819c051206542be028839a825b45c46c58d9107f2360c1ae917d1ae204b46a990af23030594687517f9f6e1b6c7dc917b8f9614ac37b916fa2de16e2857c347069245c46c5835d014a42bc035805122fe0e6c29585b90b7645ec13f8d63054e17346ce821311fd45ee04b869f0d421f2c3e687490dd645ea8bfc2e1014a01ac028872f0e621ef43d086a30d76025c1438d4121370bd458a914a825b0d2417083471b220294035805107a609346a0817d031634a40f8802b00be1a343e5866f002a04b4094909aa2fb45c41fc8d8306ba0294857806b00a205bc7eb8d530512025c34f86a10d461f2c3e687bd0e921bac397839b0a5616e42dd917b880e0f0c1d683c5078e09046bc8cad22f3093c82b4fd780a20f4c1268d4103160a347eb8d28a2ef094c7a15175812e1a7c3e591738e92101a8b8c3ef215e196c28584d915b1459e6548279221b095488650db80a205f4009800503060e6c02f90db1a7545960a38149029633047d28ca8a15f04bc095813122ce459466d90af1ae20d24170864d1a1d45be2dd829ca2cb0fd48b284a722ce04c4095914b1ad60d24170864d1a1545b613f9022a2cf04c4095812f22ce42bc6b8834905ea35041f7916b83f60d24170834700a23644052909b07ea362a84dc06b22d6354c143909aa2d736441d4806b0246196c32c82492142358c86482a1195a0f8c0af83c7106d42be03583231aa60f4c1fa824d1a82362c0be818b051a34a401590af22d30fbc6c850af80a2029404b86a10f9a0fe433990af1b05459e1f7812f0256129c8b2916700d604bc25383f500a235ac6c480a506920b8417a8d3b050e40360c181fb2019459e1f783f51fff01ac091865b0cb2353c6b58d8907a609241a380a51a76093c0fd8fff1aba432415282a102be) (ReplayFast.packedGroup 6 0x144684816502520f4c17a8d4d14e23352094c12d07ee04c429c8d691a1205941a482e107f635d41f9806b00a234e414781fb0252025c809909c826314e409683ed026235b47ce8539025a0fb40988d6d06920b841fd8d7500d601446868165189e0f4c17a8d5119b229c61458a70989f04c409683ed0a7234340b283fb1aea0fcc03580511a7a0a3c29d81fb02523ef40c18d508d3701446ae8d3b20ee07dc627467f8d461ef4397869f0f961d24028865306ba40cc1cc853b08aa34d427885c1236504c629c812d07f635d434d828b07e601ac09180510cfe04c46b5834905ea0b8483e8a7119ad04c60988539025a0fec6ba90490d3504c633f812d07e614e4095813120a235ac1a482e105ea342c3268cd6a0a301ac29c812d07f635d434d828b00a204bc04b86a30f7a1cbc34f87cb0e92194c1ae91a08cff14e409683fb1aea1a6c14583f307ee01ac091805100b218042fc856120a2442469d907703f619fa884c12d07f614e48248d74a0a314e409683fb1aea1a6c14583f300d60144097812b012e1a7c35187cb0f7a1b2439786df2212060c29d903303ae3f8c6b5469b8a721a6c82883d31f3a352a828c12d07f60fb432c869b0bb614e46ba83f307ee048c30085f90ac22bb4124824f075604bc58d853b232a34d258dd05116350eae7d4806b00a20eac6ae8d3b03ee17048394fa9850a0a3c69a4aed80a201646a38d3303ee14ec7d4469b825a0fcc29c80510d360f4c6a78d4b06ba0d2417082f51a06429466780b30c9a03ec0a3814b22721ad435d8ca100861f2c3d080870e921cc41e190ec8d3714e409683fb1aea0fcc1fb83ed00d6014430085f90ac21a6c5768aeb235e4324699828f2332429482551afa35e059464d4aeb8cb6196403883c707c62baa576cd4f20ee35ac1249051068e0a9458d4aeb95da16c4575469b8a7204b41fd8d7500d60144097812b23621a6c8d790c91a660a3c7f38d02a35f14e409683fb1aea0fcc65091af193d46c629c812d07f635d41f98d4f1a7646be14781288d37009c1ae83c700ee1a7434d87bd0f9a1cbc3a590eca35b0bac2c98a6ea31f0fb41fb8d808a7304b41f9853898bb36246ca859318b9462e68190c91935455665590c91aa1436e6ab90c9195d14e629c80a50132028c09683ed235636246af8cab2192463c6a850498b262b7a0c2c6c10dd61ce40c24c5d872a18042fc918b1a7914e609683f320920a240b7812d00d6014404b86a10f9a1b0437587390a7231740c291a498bb14e462b812c960305bc0358b0098af0fdc1fd8d868a734124144806b02de014404b86a10f9a1b043758739235a061463385390b4a1a8c3de872f0d3e1f2c3a4868d064604b426a83ed1b12436c121823d18ae35748ca82530b820e6c203835f1e89315e035816f00a2025c35287a10e3e1a8c3de872f0d3e1f2c3468187215e14ac2979131043e36320c3c05122a90616191828902de01ac25491190b260ecc12182410786003c0c08187030a093c3318133028e0ce40398f4318ae317462fc045011914e68d6839520920a24035816f00a2025c35087cd0dd61b0429c8d3b20ee060c0fd8fbc8a7316942fc83950c021584191828902de01ac254859304862c64120800f0306061c0c285390266317c88d51ad825a46b48d891aea36713cc20551b1a0920a24035816f00a2025c35187bd0e5e1a843e686eb0d821a7c3e587490d1a0c8c0969119235640cc876852b07860eb41e3911f0482093c1fd8089195d46b609691ad235f0fec6c751ada0920a24035816f00a2025c35187bd0e5e1a843e686eb0d821a7c3e58749064604b488c91ab21da0eb4121818307f635128d5c3ed07f63652876c0510ca60e648768404a09304b41f99048a32f2dac03c5049a32e0a440b7812d00d6014404b869f0d461f2c3de87490e5e41241e98d4f234e466a8d4c40b21da0e628d3c35d07a6014432983ed1aa24686819839908aa13c427985ad081541268cb829102de04b48ce8129209246828d2c3f71afd4686096816f00d646848d1c3f71a7146861488051012e092412783f70d3e1f2c37b82911ab607dc14b5049852201ac0b78051012e1a8c3de86df0d3e1f2c3468395075634ec83b8d5d03ee41221d5c06b00a2025c1d58d35193b1a7c3e5868d00a209340c58d170056080c02d43ab80a2025c35187bd0e5e4662094c06b00a2025c096906321920924126824f02fa04a41fb8d7f0d421f34339869f0f961a6403580511a42329c01583aa825301ac02880970d421f34339869f0f961a6464e802b233e34ec64f835d0251467e028853b03e23ef264ec6a10f9a19cc34f87cb0d3201ac0288d25193a0d740138129825201d28cec29100d605bc02880970d461ef43978d4f1a6646648cdc3f71a99466629d9032a32f04b41fd8d5707a6351419d910702de01ac02880970d3e1f2c34691931aca41060fb805100be009c0158caf208234c28c9c69f0f961a346ab83d31a8a43cc8744fd183ee0bac7e8516385060a3469a515b80a234e46a68d5b049a07dc0be81d0a0170fbc8b14b0181661026175908a825b04b42048b012016456c6bc8d71230240366cf828b00d6014404b86a30f7a1ae48068d4106920b8417a9191962a336a6bcd15b00d605bc1918d78a2b702948ad4d799b3e0a2c1f88d8300a2025c34f86a30f96)))) (q (q (ReplayFast.packedGroup 6 0x436469e8d0107d234ec1ae9141051634cc83190c90492345c64f815f0542081c0a5883ca1b3254c1b190d9000132c6658916502ca43e41fb8d08a2cb32c41ff836312a60004094806b00a2196c32991651a7234041fb850b1a8213e4613817b0b663f928b2c34905c201ac8a3c051051e441604b869f0d461f2c3de868d0dbe07ec02d8005039d43561a482e100a207ec0e78fb702fe4352658c36312a600041a482e100a232c404a81651a0214ec0fd8fb903a932c62fc89530c020e542b08363000204a486c8d01220a0fcc69d835d22820a2c69990c9193e052c658514186c634044a98001025201ac02880971fce1a840a587cd193e1ce486491251a65441668083ff0cb6194c2858d4109f2309c2d88c24a1b30d8c1a482e100d60144147853b03f631b24a9c36306920b841a3812900d6048c028865b0ca60fec1f783f921f2254c69e8d0d1b0207ec38b8c6d050e45546a88071029609240af82a1107931b686c809692a70d8c1fd90f907de196c28583f9068e04a43298c6d1b0634e468484f903f62c146138953054209244e282391a9943e60b8918098db0fbc1b1865b07f6142c2fc860506920c0409480510ca631b46a08d0109f205ec08486cd180e1ef422b86911a7e01740888029196d31b61f783fb06c60d24170805118da343c8b581fb0296018c656868d21921f2c6a986db1fff0a1c7db4c6d87de0d8c32d83fb0a160fd41a3833b025201ac3298c6d050e441487c8d0b1ffe13e48b281fb0542254a87cc35d21f240ca882c52b0a6616e42e682a50492355287cc12900d61cac39687cb0f9a1a34364873907620f1c6bb9063219244126bbcd031a2713e40bd4c6d86920b8402880970d3e1a8c3e587bd0e921cbc36f8c6d215e004c0eb4c6d8b4a14ac29985b91a2616ec810436386c631b46b68d7721db0fb46b84d7782e20d8c6368d6d1a6e01ac02883e907d60fbc6b58d69220e35d41ae853b208931b61b18c6d0252194c30085f907da0fdc1fd83f32356463c69e8d890ac214ec61785930b5246745ae8c31054a0922636c3631aee441c636914707d640e66c886671b2931b630085f9072a15848d7816f00d6014404b86a30f7a1b7c094865318da14ec5838323067a199c6a9903903ad31b60b7806b00a2025c35087cd0dd61b0409486531b3e31b46ca919307d2448c1918183161204dc09c823d0b2a199405b80b5223535de0b7836300d601441fa83ef07f2362469e8d8106ba0a3404b86a30f7a1cbc1cd87178a5614cc2dc85cd1b250d8e38b8d3706c604a403583f707f60fcc6b48d751ad614ec1ae903323321cb4690c7cd0e711c5e0b78363025201ac02883f707f60fcc88380970d3e1a8435187cb0f9a1ef43a487390e5e1c5c69c8d3b1a8a0d748ca90ec8e2f01ac0b78051012e1a843e687390dd61b0434f87cb0d1a0fec1fb83f302521c5c6bf8d771a420ec238bc06b02de014404b86a10f9a1b0434f87cb0d1a04a438b8323228204e238bc06b02de014404b86a30f7a1cbc8c9919d0a76418c33c903303e23492330c2e503ad0d9602880970d3e1f2c346805f000a3ef21b1c717025201ac02890f91ae2318c6b4817107e20fe46b591071aea025c34f86a10f961f3434c86c10e724664003801106c60d9409c8135066646c43308d4aa36343241248ca5049e0f1c03c5199a24a0ec46a583c72192329287cc71700a204a487c806b02de441c04b9147233246ba6bec6a10f9a1bac360816f00d63e8c8c991191af946be6a091a18cce35128ccc3f10d421f3439c91991afa199c0b7812900d646826bec6a10f9a1ce4360816f025201ac7d1919307620c8c1e183c5078e04dc6be8caf028e011c04351a19fae362c8928d52a3331a7c3e5868d00a2001c0fd805ea1f305bc03583f507f235fc69c828d012e1a7c35087cb0f9a1a6436086eb0e7235dc1d88007223235348648249194e093c03c4d77851a01ac1e183c5078e35dc65390c9008e353487c80889a4305bc0358051000e446402f8d4d03e2418c6905195a24a0f1c89ccd332192327a84ec32315ad1c5e1ca812900d6014432986010bf21c5c6b88d3702e242746ba91070ac214ec04b8c2f0d3e1a8c2d487cb0f7a1d24397840b09b60e7284ec12900d601441fa8d6b06ba4274819852b0a6616e42e68d72a13b1cb439787cd0f7a1ce435183b1012e0f1c1438bd7994a43246a5471780d601440b78bd7220e025c35087cd0d82427422a87170252442238bc06b02de014404b86a10f9a1b0409481230e2e45747eb9063049a118c665817d233e333284ec6a30f7a1cbc34f87cb0d1a313e0288c4ea017014435086a30f9a1ef4360872f025a0e625ebc3f502de0ffc094806b00a2196c32986590a16427404b8289051a402c6a08d331a02432427c83e3193e0f1c5eb509d87ea04a402886050bf21a8435187cd0f7a1b04397812d073242bc22a852b0b72173484e8cdf99be14cc6a084631999337e6ce846319bd442630285f9213b427417e810ca13b05bc035801d015a02ec1268139026a0c8c89c412d82de04a4035801106ba04e4191900a825304b409480a1014a41461f68d0ca093025c80a80fc989f0174003839894e3048c0b2907d1a0e14e617a8348826316ec2d68b1a825314e409683f7026235a47ce8539025a0fdc0988d6906920b841fd8d7500d6) (ReplayFast.packedGroup 6 0x5f40c5824f1afa35841408d3b1a2e00ac101805f0d1a1a443e587bd0e561bec819829f0a5608da6b0c36300d6014469a8d5d1fde0d7401581f100be1a343e5872b0cde0e6400a846308ae02c46688d61022232ea6bec6b50492093c1fa8051012e1a8c3de872f0dbe29c48548faf0a5607dc8198d3a94e30d241708d351fde07c481646b580a2351c699828103ee025c1b2917b0d3d16ce1fd812900d6194c2d98d711fae29c22d9c3f506c601ac02886b50b6609340c58d7d1a6e356468f828103ee00ac3614d7d86c601ac02891631acf025c34f812d20161f2c29587490b7216ec26d840a8d6b0fd41b1806b00a2439404b869f025a1f2c29587490b7216ec205840721b20f0c69b8d6b1ab20f1c1e281f720e632948bc8d668b670fd41b1812900d601446a38d4b0506025c350900b0f9a115423186c12212333a1b1c363232a1ad41b183d30b6643f41a482e105ea01ac028900d213a0a2c04b86a30f7a1ae488d83eb1af9446e0289184a1fb16cc35a836307a604a4634d18f18d2427487690f58cce32c2876cd6d07d635a284ecc691b2a0fac6c3500d9aa20fac6a64c6987de0fe46c045b398d20d8c1a482f505c21ad41e9812900d6014484e800121ea16cc80683ed07e635446c4828b21d916ce1ca85f90c06135424185b2a1eb31a41b1834905ea1ad41e9812900d6014466c8ccf07d20a2c66b90ed812e449469086a08b6701ac32980b308c630342d9908aa13b0e54035865b0ca617e430183fb07de35e428584831aa2336487580b308c6303411d908a98d31ad41b183d300d601446348d79227e025c84e90ed1ad9427635087cd0e721ad46bc836307a604a40359189180e0fb41f991ab224a36226bcc3fb22d131a635a836307a604a4035805118d244fc04b86a10f9a1ce48b28d4b1aef35b46ba83e9224a35aa689c3210636426a634c06b0ca60fd41f78d891ada31a488d8d509963194c6c18d531b3e0fc419190fd1b15301e094806b1b3e354c6bc91251b1529c684e8d528d6b0d8c1e9806b00a232c419d834914e20b8417a86b5180e0004689919b0516025c35187bd0d7235dc1fb8d7d962a33526bbc0512321344e03580511aee0a2c04b869f0d461f2c3de86c90d722c546894d7780a235dc66790f50d99301e02883fb07f2360c66a8d0909f22c5422cc45902f51ad6658836306920bd4170833b14e20f4c094806b00a2194c6be8001180e40341f986b50516025c34f86a10d461f2c3e687bd0d921ce439786b921f6115427884f3224a05ec685512586ba449287dc39900220d740818cd68d6b0d8c1a482f505c20cec53883d300a2340c66780b3162a193435a814702961f2c650868d226d40368068d52980f0e54094806b00a217e430184d5180e120c14580970d3e1a8c3e587bd0d921cbc87d84631a27344c66450fb8ca645aa6beccb106c60d2417a82e1067629c402883fb1afa343c66d80b3162a193435a814702961f2c656868d133a018c1038d289afb180c658836306920bd42fc839507f6120c1ff865b0a160cec53883d3025201ac0288653180e35f404b90eb0476309c26d8c0ca1d7194c58284db15f535f61fa8cb106c60d2417a833b14e2014435187bd0d7235f466b80b3227935f635187bd0e5e1a843e687390d3e1f2c3468cb106c60d2417a8347025201ac028835d20660e641d8852b08c60f0c1e385b9223e325c1528088980f180c2fc839509060ffc32d850b0ca6340c66784f908c6301a658d0eb196205bc8a083f71ad132c6875836307a632c489f812900d6014432980970d421f3439c8d7d18c6352c6b48d7507e20fdc6b58d710b26466487d8b089afb0d8c1e98cb1227e01ac028809721d60ffc09486530cb235f4333919b06462c242c985a90b622c2c58385d70a96360c1f98d7ea337466c6a950eb86c643ac8cac16f14e1464e014805ca1d70d8c1e98cb1227e04a40358051012e43ac35087cd0e72464c6b88d7507e635ac1ae9198a3270d8c1e98cb1227e01ac02880970d4a1e8438f86a30f7a1cbc35087cd0d821a7c3e5868d21d604a48c483230272004400190af00be14ac0f59130a3130f4c6a983f30d461ef4397869f0f961d241e99193234e353a875ccb106c601ac02880970d3e1f2c34691651aea4624295852f1ae6087c0f1818921d6347a8c4c0512303025c35187bd0e5e1a7c3e5868d231145ae60685b1073945960358051012e04a4329909d0cce464a658c36307a604a403580510ca60fec1fa83f9228232c46b48c651a9a360c6bf911b86460a2458480970b2a199435087cd0d821bac09b8139001e02dc05a911b047945060b781711ae132c61fd836307a601ac0289141012e32c403580512282025c1fd836307a604a44a99050a28f01448a3495387fe196c27c850b12a5451e3468062a2830fd41fd836307a604a403580510d3e1a8409687cb0f9a14ac34687490d8216e42dd85cd081645046b88d531b3a0c8c10981390006017a8a0c3f5223b1a8c3de872f00a243646b5835d09b60e6286cc4db2015414688e8d06996335c41448d5292a7194c5828c2704760cfc6a5412d8d461ef439786a10f9a1b0481990af025a35aa1b1ccb106c6059482890f886c732c41b18953000201ac86c91411a7a0fac69c514186920b848a350d999620d8c4a98001068e04a4091865b0ca6)) (q (ReplayFast.packedGroup 6 0x21211bc3d307de354205bc237016e04a405a823518d116468468d44816f08dc05a90ed046e164405b8d45234629c205bc2370cea01ac0288591220e025c34f87cb0dee04d40fb86b50d3602dc2d6829c816f04d40fb806b00a2025c34f87cb0d1a02dc7d146b5846e16440948d5721460ea48ce90f48d37025c34f87cb0dee3ef40be824b049e0a5a11bc67500d601442c89107012e1a8c3de86df0d421f3437586c10d3e1f2c3468135072a08dc34d83231a6e35d40fb853b206d1a6e2fc86010ac20d8c094806b0ca62c2409c8137160e003c05881470b6208f46628a53049e09540258085195d08de2fc85910c020e542b091070cea04d4094806b00a2194c11b8d371a9635d40fb853b185e3ef40be85a90cff092c1279072846f164433a806b00a2441c04b8135046e3274699423782520d8c05a85910cfe19d40358051220e025c35087cd0e7204d41f6869b046e092234dcd5721fe301a33fc5f90c020e542b086530cb234f42ed8d950a761ad4618467582de059468345918b220fbc1b180b50252194c6b68323069a2b0a2c8c3ef026a02d469e8d511ada0a34124816f046f093c3954135826a0d8c7ce413586c604d405a8d5f07da19d209ac0b506c60fbc6af412d86460bac53540b586c63e7405a40b780be01ac02880970d421f3439c86c1025200940038003004e0ec409a872b195e0f0c0a3824f011902d605b83ff06c6196405a85db025a04a411b83d3227e16440b7867e8b23194c6ba8d691a9617041f885908cff01ac02880970d421f3437586c10d3e1f2c34683d307fe0d8c32c80b50bb604b409481230d360fdc65886671aae433433f469b8ca6361c6a685c106462c2a11bc0b707fe0d8c32c80b50bb604b4094869b07ee45043298129025a02d41ff83630cb2176c05b869b07e2441c0358051046e35d469b8d6b0b8207dc61990730b26093c576c2491a9508de094812d016a0ffc1b186590bb61a6c1fb82370492093c39591ae94e3199c6a0472b80d601440fb8fae846f02d40968129024632c433390cd046d1a6e30085f91b0e158434d40b786c602d40968d591ab635941b183f7222d02d6096836300d6048c05a834905c21cac05b83d305ea0fec1fc900119aa45b46a640b786c61cac1a482e100d601441fd83f91a72360c0fb828102e2428404b90991a9902d60968363025201ac028865314e22bb41e9910b07f60fd41fc914118ca35fc6c18d691a9a025c19186a116121f342ca86650d821bac09c800f016e02d48bb823c95db04b45768a70981b0c8c11b4aed86c601ac02883fb07f2450469c8d69051a07dc04b869f0d461f2c3de86f70dbe2bb4295916e95db34e4028903722b529c61b1872b87f2356a35ac5a9185d1a6e2e086908ceb35641d5d1171ac908de094865315ad04b61ff83630252194c32c823707a604b47ce85db0cea0eac0b791411aea352c1f985c10b2335ac2c98c32875704a41b1823707a604b47ce83ff0cb2176c33a913f00d6014432980970d3e1a8435187cb0f9a1ef434686c10dd61cbc1d5867f06460c9418e8d7518c6170461985910b6242bc1ce862906bf0d7c7a1467f825201ac028865302722c2c001800f00be0a5411e46758ca641fc6b28b090b6716a458543ab87fe19642ed86531a96351c6ab85c11866199c2d88d5320660fcc6a7412d846e0fec09691410a723f6a096c3f507f608dc1e9839506c604a402886530bf2180c096834905c20bd424183ab0cea09fc2d98c0d04762bea33ac36300d6014404b86a30f7a1cbc35c90fb0b6619d48118cda8ceb1ad489645b39ac6118c66843ab872a354c6a78ccf06ba19d423186bf0e6a0e62096c3f507f608dc1b1812900d601441d590e5012e1a7c350812d0f961f34295868d0e921b042dc911f0b76102c20383c3223a362c6b883c7064632b409b8147010d0eae1fa83fb046e0f4c1b1806b00a2352c6a98d470506359a11bc39507fe0d8c09481230ca618042fc8659046e176c2b085b3075605bc0b88d750d2217046ac8d351ac619fc29d83f3185e164c34d46918ca630cc2d88c308cff014469a8fef14e214ec0f88fb887570d8c7ce8363046e16cc1d5823500d6014404b83950bf218042b083ff0cb2176c094869115da1cac6a08d371a8a0fcc191867f20ee2c6a576c3950bf218042b086531a6a41fc6b2853b160d1a4611a83630b661a4439591a11a6d1cae0358051012e1a843e686c10d3e1f2c3468129024607dc1b2805f0a76000c6ba90cd02711a466ac86671ac916ce8838fa9038d0eae32c836302460ffc11b8691049209340c5827d049e00840358051012e1a7c3e5868d0e9216cc39583ab20823512395c65307820f0c1ea84070b82294a348c3950bf218042b086590bb62bb46ab45b39a6a3fbc8b08d64846f0d8c02883fb046e02540b891411a82358c1a481f705c216cc8bf8d528b670934124817d049e3fca11bc3fb06c601ac02885b306920b8411b8d411ac607dc1408097213235f211bc363046e08d434890b1050e34d2348c2370b660d2417083f506c601ac02880970d461ef436f86910d6a45f469d46b580d6014404b86a30f7a1cbc35087cd0e721a7c3e5874902520d7481983b7073214ac22a85b9215216ec11c840b09e643aa348c34905c234d40fd902c846f16cc1fa836300d6014435a824d0492) (q (ReplayFast.packedGroup 6 0x14489d806d012e1a7c3e5868d1ace164c6bbc6672051359e052805123263312204c09115f6291c11b805f220e1022523c09114ae315c1fb83f3148e164c6bf4409814a01443298d611f76051400e80ad049a301c1d483f1214634e42048cd4980f024452b80510cea01b404b86a30f7a1ae46b385931a76301c66b4d6780a233846038d448ceb014433a8d33199e01bc1758097202a42526b0c0a50122295c0288cf119fa0fc485c8cf320c64324124806f19ca3264127809700560f1c82c807899f7029402880b50cea337e6608c6580da00a433d4afb8c0a17e402f8afb1f760cfc3298145003a18041ca89cf0b23155c10f9110867f194c0a2801d049a02b47dd809114ae0cfc1f98591185f05cc6708cd7162b164c6674591a1be02940488a5700a22c54585806d012e1a8c3de86b90b22014429d8ce1180f0bac07d4b15814a014405a8d3b0cea102466b433f9f7617e41ca86010ac2194c0a2801d049a437c056801f014a0ffc0488a5700a2180c11b83fd09060f041e18b15067e454403680970d3e1f2c3a48407080a13e460385a71a29301e32984db18152c56048823721be01446a98d4119b6102603682eb201d0cfe86f80a50122295c028833f161601b404b869f0d461f2c3de87490e5e10148ac84d719c210246a24b0b9aae14ec699433fa1be029402890d700da0cfa57dc09114ae33f458583d315f52c2e0488cfd0522029452b8ce70a7619c457dd0b907e60d8a338c09100a2418c8648ce5193207c43384a41812233f41b1c66719f10cfe04b869f0d461f2c3de87490e5e44d202fc3ef0e2e017c04887f919da431402883f507f60fe46b58d711ad20d74585405f86c60fbc38b80910ca617e430183f507f60fe411b8b1500be33d46bc8d891f7605140378cd9090602b42318afb067e290258ac09107f608dc1fc83ef0e2e01443298a4719e201b41448fbb028a025c66a80ad0d3e1a8c3e587bd0d1a1ae407d8c6505d634e202fc09107f608dc1fc83f506c60fbc38b86530bf2180c02f867519e6362c03682891f76051466b8483015a118c57d8a41867a422a02fcb1507a602441fd823707de1c5c028865300be3eec0a2801d015a273c2959033016a1cc414487a11aa6333c35d913c939f18142fc82ff03d1017e0378b1507a602441fd823707de1c5c149805119d20a2409480b5012e0f0c1e283c70a561a7c6778c990b721f2c02380890b9a1a3415182a519f629044e7820b00bd2c5604883fb046e0fd41f787170ca62c5469d867519e6362c146806d180d2c5604883fb046e194c58a8fbb028a00741268c2f051232761468d32985f0d7403783ef0e2e014405a80970a561a8c2dc87bd0b9a1cbc66f8398962b02441fd823707de1c5c673828d016a14ac29985b90e57173467d436387de1c5c1b180910ff233b48628a5700a20fd41fd83f91ad635c458a8d6886c70fbc1b1871781420294686436381220fec11b83f907ea1cac144806d07de014432980970d3e1a8c3e587bd0d1a1ae438b8c6506c633d46bc8fbb028a30bc66c4c65812201443298cf11f76051466a801d015a02f465f802918673ff402d4c3183d60b840f0436381220144329836319e6362c7dd814519ae30be056913c8e2f1cac036828901220fec11b8051012e1a843e6867307f20fd41f78c2f181a34f438b8d88985f01b40488a5700a2194c6788d391afe05140c183af015a02f400a8029197d303604883fb046e0fd4329836319e6362c69d8c079f76051466b80ad14a70bac889472b87de294c39583d3012233a47dd8ccf0ca6051405e8cb90052295c02883f507f60fe433a8d53148e2c561d78b0b88c601741cc8a719fda1a322d9c0910ca633b42d98d4a8e57294c04883f507f60fe43958a470cea08dc146871694a7026405291548e2f01bc0488051012e1a8c3de872f06c633d46bc87171f7640c466c4a478122194c67885b31a991cae048865319ce16cc69946758122194c6798d4f0b6740bc0a243638122295c1d68128846f05cc0bb8cdb1f7633e2094c06f00a202d404b852b0d3e16e43e585bb22e502d6028806f209640ca048c2371f3a08dc05a80a5013202840478091025201ac028904f069234346858c9b05c2432468183eb07de342400091250e761ef435c86df21aa340417a8b15199108de33a85b3046e35d409480b501460264052836307d235ac2c9915e8d6b34dc6ba86530c0217e42b08d690d3714ec6174675981a16ce05a80a30142341405a80990142462a1b1c6531abe35b46ca91550646199c5848d910b2640ea11bc3ef016a029404c80a31abe35b46069154826b291c05bc34d14f102d61b18f9d016a04a405b83d318d21a6c11b80b50cea01ac028813506c602dc1e9910b012e1a843e68739025235dc34d8237016a19d40358051026a0d8c05b83d32216025c35087cd0e721bac3608129064604e409b8011001e02c40a3823d049e095412885b300d60fb41f48c07224e199c0428cc5009234c22d9c653161219642ed85b31b291a6e11b867500d6014409a8363016e0f4c88580970d3e1f2c37b81291aae442c329834d041a421c5af4237816a19d40358051026a0d8c05b83d32216025c35087cd0dd61b0411b869b07de35b234dc0b5025201ac1918139026e003c0588147047a093c12a825107de330c6558d270092) (ReplayFast.packedGroup 6 0x3ecc6748cc700ba025c145823b0b6633f202ec0510d3e1a8c3e587bd0d1a1ae480f805c816f024c031c05f0122014430285f906920b841808fbb19ce07ec031868d0f961b6c3e7828f07ea33f2049c05f0122295c329809307a60d2417082f5067e1c5c8c180b71fb205140a380ad07de35842c98000867f017c049834905ea0f4c19f88c70122295c2c88ce904760fbc2d9ccf519c6331c32d85f90c060fec1fc8cf90906142c8718cf0867f024c19f84098ca60514056801d1fb2051c02f90ad06920bd417083d300a235840368fe7012e332465a80290cfd0cfe02f809306920bd41e980910b223ecc663805f06920b8404880510ca60fbc6718cf5012e1a7c35187cb0f7a1b2435c817b020213cc27c89568127017c30285f9012602dc094cfbb20f102de050809119c5024e02f86050bf202dc1a480931f760c02049c093012233cc6738281050e0a3c6758ce919fa418c864824907de339464c824f19ea00ac87983c7232d02de02f809100a218142fc834905c20c047dd8cf319ce01bc882405f81220144329805f016e33b46ac87f91f76051433a801d003e02b40948d6b07e20f046b483f507d20fcc1e185b3049a44fc6ba8d7100da05d457d80968253024405b87f919da194c0a280ad003a017c33a90c500de04a469b83d30cf60cfc1d5c051180d04a604880b70ff204a419fc1671a0d04a602f80b71ab202446768653028a02f465e86751fee1a343e5869f050201bc0288096816f017c04880b7067e0f4c33d83f5025205a45238fbb19c504a61d481291f460fcc6bb41298ca601442048129028a19d400f80ad017a0f041f483f307860eac5208afb012e01b466788291aa52bee028869f0d461f2c3de87490d722bec66c913d1b212bee2e08406948301446ab8c65198910267dd8128867f02dc048833f07e608da19fc05f22c602dc1f883a901220cfc8158cf11a72028c7dd8afa867f017c05b83f508120cfc1f483f3207110268b183f5075202440288cfd19d6339c83880a303ee0d947dc800b03a104a61f98a40816f024452b80b708120f4c2c88fbb185e02dc20483d30b22194c0a280bd015a007402f86751f76437c028812919ae33046a7802900da301e04b867f80a21a7c35187cb0f7a1a3435c8c32825302dc20483d30b22194c0a280bd015a007c00e805f0cea3eec0488a57181a437c094805100de025c0488a5707a62c54028869f0d461f2c3de868d0d7219fc2c98cb9212a00a4170805b03d6078233fc6a30f7a1ae434f87cb0d1a01446628d870052016c07e821108aa36842a583a6881304a405b805f220e10247dd8a47016e441c02f8129180e10260488cfd0b2233ac6798cf119ce01bc20483f7046d10260fb80a30122295c02880970d3e1a8c3e587bd0d1a1b7c2048cc705d631b40e785a702fa19fa204c1f70146024420480bb1fee32ca204c09100a243cc02d8ce5004a00b40c5802306ce33ba094c0b700be024452b812907a616447dd8675185e16443298145017a437c0288c310812337c6a74409a1be014403780970d3e1f2c364868d0122295c3298145017a3f640a383ed0812164c0bc8d14986316443298145015a3eec0488a5700a230c403780970d461ef435c8b15197e164c8ae80fc997f014489e8d52962b2c546704c3180a2353c66b8d8b00da118c8244c0d9aba351c2c98d64825302dc02f910702523eec523805f016e441c0948c078ca60514056801d1f7619d41268c068253024467e8cf319ce04a429d806f012233ac0fb80a300a20b946364afb9fa23352252c4a51e85291e0b98169199119d605080a31a0904a60b48ce2816f017c04880510ca60fbc1fd83f90e2e08dc0948fbb028a007405680bd049a19ec05b8d5b1afe335465f806f0052025c34f86a30f961ef434686b91fee016c07d8c311a7102de02f86530252051400e824d0cf602f47dd809107f608dc1f780b7139e14ac2a386748cf743948858d468ceb33ec6c98d511abe01b488a44098e2e01448c98cb8816f194c02f8129028a007412680bd015a3eec04883fb046e0fbc38b805122c619d403680970d3e1f2c34680b70e2e34f46618ff71abd02de02f916301220fec11b83ef0e2e194c0948145003a09347dd80ad0cea01b430285f9060a303405b412981220fec11b83ef0e2e0fe40288ceb19e633d4678828300de04a405a83c3078a0f1c2958cef1932011c044824f2151017e0488a5700a2017c2048ced0ff235d48628a4700da0a2c2c98d6b07d20fcc38b8d7102ea19ea523c4090b650d8e1fb83628b23024489544098122295c2048a4707a6164484e900d0b2635f46bf83eb1b11164602f83d315f63eec3298145003a273c30286010bf20e542c84d61999e19346814afb8122295c67a8cfd07d242e2523c09108122bec11b805f14ae194c8838a47213a35847dd8145003a02b4126900d0b26359c6bec3f107d236026b3cc070e2e0fac6bf4d6199ea0fac6784afb8122295c32983ed23560fcc67a8d89028a164c00e824d1aa1291e02f8409148e0fa481c4a47812208dc02f910714ae194c5238fbb028a0074056824d180e028489d8d150b26342a523c09114ae33f46738cf3217201bc83190c9049a339464c817d0132467a204c05f0122194c57d8a47046e10241e990df1ac2051405e83d321be024411b80a514ae))))) (q (q (q (ReplayFast.packedGroup 6 0x34ec66b8d7f1b1232a46c5828d05d602cc231809f21151ad61fd85f90c0a0c1481e806b21920fbc126817d0032092412790630cfe02cc35a84a714a7400c53c46b59b22360c6948cad0cef0d7401883c7013e01e400a86770d3919fe32c865b07c6194c8a58cd9192e0f1c573833d152d199602e8237190516ce00e86050bf2180c17e85b3021908de02e8c79190a31dc637828d00620f1c04f812da18e01e202fc6010bf2017c049833f02de45046b58d371a9635d41fb85930ac235a435a853b025e2c62049c09319da0fec11b409387f6450202fc6050bf2017c1828093067e1994096867f1ad634dc6ba8cd30b260ba45294a5780ba31fc1ca8653228a019c01e803b209a42ac4614a53872a194c55483f7228929060f580668cff19fc6c7866707ee362a33fc6050bf20c141ca867f05ca291a4abc4a722960bac6a0467f8646194c5358a6f094e164c62b8d9e825b199404986050bf2017c18286010ac204b46b58d371ad235d4669853b0b26420a096c5f9012618042b08665067e181402f8305064604b469d8cd71b1e41dc1758a6c825b1994049833f0c0a17e402f8305025a0fb4191867f0ca629044ab8a6a948317e430085611482291e1738ccc94830bac66a8ce1162a44ba4abc5f90c02158432d865914de29b42c983ad1a8a361c533853307c6368401d88c78452019a33fc05d18f231c48d68c8e825b19fc096466581260cfc30285f900be0c146a58d4f1a66333c6ab82eb0cca0fdc89048299a3605fc0e7472b80ce08a42ac46659aae318432986010bf235342b08b0b14da2a9c55884a586420c6c25483198cc6426a049c6050bf2017c182809319da33cc67483f919ce331c17582bb0b2a316432985f90c060fec678848319f2118c5348aa10cca0c6418f84a48127017c04983f90c0a17e418280911f66194c30183fb09061cac6b58d371ad235c46698463094e0ba4550472b87f60fbc19186030bf2120c81e865b0a1620a48a5872b016634ec6bf8d8b0ce2294a414c65314d643ac6a082eb19b51cae253914b1a82343c6bc80b305d602a4808412d8c0a17e4182805d0ca631e46388c7f1e9204b2049c6050bf20c146a58d4f1a66333c17583f9199e194c2fc860307f635342418d5308c6129c550405f80be024c19f47179ae2341c32d86530a1635b436dc4f9184d1ac66cf865b0d6119fe191867f0b26199c8c6467f8bf218042b0865b1b0e367c253867f0cea1ac628587171b290cfe89482ba81270cfc02f809301223ecc35883f707da40f436d8d6b1a7635fc3388d8f012e1a8c3de86df22e2427a36dc5f900be18047d9833f01261ac41fb856107da135404886db1a6e35a46ba853b0b261ad458c812b1fc2234236dd03d0ca60c8c39586db1612164c68a80a9012e1a843e686c10dd6454c09b472b98ba419a36dc3230bf218042b0903d0db6164c0c28b190f9a1a8404b80a91a0214ec68446db9a8a34540c180a9012e1a843e686c10dd608f41278fa7026602c47fd46b18d620e541f586db0cb6142c048872b1ae235046cf8d0f1b2232c402a80a9217e0612395c653094e31a438b8d071aea13e42c98c268e2f194c1918667160a13e468a46b18c0217e42b083fd07fe19d435886dba29a35aa358c6b11ae2367c191859323191ac62fc86010ac2129c634867f0d6a164c6ba467f8ca60c8c3338b071a8a14cc6d04675845219362ea85868127017432986010bf231e463f8c83191e0c8c2c98b091e920fdc2b0912f1901017e1f7809100be33d40498ce280bf0fbc19f809107f60fe402f85910ce2193468780a91af119c66c480a91a15193619184090cb6142c2fc8603094e43ac2d9c11308f116466b680a91a0d102602e8c750152321219fc33f1f66340c6a78d571a6601540488409012e02a46a883ed21fe354a204cd571a66015435187bd0e5e43fc8cd835d16160e6a19fc3ef1aa2024468180938152017a048c09105120a1c69b4091993a352a02fc3f9207a0fec1f78fb3012e017c1a780930122432c676409187f240f404b86a30f7a1b7c1fd805d012207ac05b8c7f1a6e35a411490370a6635ca05bc2e114f245c425382e51a8102461fc903d012e1a843e686eb0d821a7c3e5874907f60fbc15882a90b76093c04883231ada341c8108d7081270fe481e80970d461ef436f809319ce33c43e7818303ae07ac299872b0561024e1fc903d012e1a8c3de86df0d421f3437586c107f618142fc82fd012607ac7db8d371a7635042538a7881270fe481e83fb05620aa42e6824f01220c8c69b8d691ae6060c29981d6812308f40078183027234ec2538d4080c733dc2dc405f8d4a1e843b986a10f9a1b046a58d4f19d235446a98d03094e13e427384552211017602f805d00c60d2417082f5012241f41f98092812302dc02f806306920bd417083d30122024c1fd8000816f017c031834905ea41f402e40958f421ac2048c05d0122295c8528593214d018e02f80631f39024e3298145015a3f640a38fbb00ba024c32681751a1d024e664816b19b5018e02e808f012a017c04886050bf2018c1a483011f76339c671816b19f20fdc67883fb0002164429d867080bb017c0499143016e0d2417a82e107a6194c02e8fd9028a10240a380ad07ea3584145800080bb024c02f9143016e0fa41a482f505c20f4c0488a5700a2) (ReplayFast.packedGroup 6 0x2b245b786291a25198e0b08d9e84ab0d4432d815f04aa0c860b08d0e84ab194c12a816118d632b40a5889110ea129444b42558ca6367c5348cae8487458c0b7806b00ba31f469a8d6502c2358c11e803b00aa017463e8d0507da0fdc1268d5f1ab605f4054853b14823ef211ec6591fe20922099c05f06a204dc8b1816f00d618042fc86590cc204cc331825507da0fdc2ed903d0ac219dc191832121121a843e686c10dd608f40078183027206146a2423d807608f412182510b2634c47a88acd0d63170c6d046779aae354418cc5c116e1095602f813706a2198432d865904f2057c18c8a9b02660fb402f813706a2198432d815f06320c8c537813303060154191916302de01ac1fb82550f9a1a84358832198ba360212ac32300d61bac0c2823d04aa32ba18cc65904f2194c6ab8c611a0632840a58891109a21d444b84a906620c8418c466380ba323c63d831b8b260c8c565413380be04dc1a88a950cc629ac533916302660c6c6a04661981a41fc5654137826e09340c58249049e017c8b1816f00d6198469d8d5d1a4a342c02a81ed1f91198602f8137049a062c0be83fb06a2196c329867507de0fe4285903d0cc234f468086771a811986035816f22c6255c35187bd0dbe1a7c3e586f70cc214ac2dc85bb02c2343c69480a703da0a7233ac65b0ca634146b184a707de142c33a8d5e9537443464f46638cc6291a54bc57d00cd2a5602f83511a66198c33f413780be18142fc81371a9e0c8c17e834d22e2298a4f0c6531586196c6c584e109b22b044f08ac494db353c6ae865922cd04de1f781368cc7015402f916302de01ac5368a95026a129c68780a7012e1a943d0871f0cc52a560b08d6294db0ffc8ab813494d7196c32c827902be29ac1918a6d14de129c8868cac94df194c5614a6d8ca634146518d630296129c43e4a6b8ca632846818d5314d3052c253889094cf01743298c7b1e92294e1918ac2948f05846a04137826e34cc191805f0ca60d4456184a707f63502331c2e521e105862538134826f017c331916306a205841fd813380aa05bc035867f0646060c4ab86a10f9a1b04375823d049e41548308147026e04cc059914a92af1ac46af8d0d014e025a358c097015640d233fc65b0a16194c6818d531aa219de253867589f22d6a0b0c05f06a2196c32c83e302be0fec3298675064605842538ac28ceb196c2858ca11a06354c6a883c709f22ce2331c05d18f60c8c1fd80b68b6735b46b5865b0cb232941f1815f078e052c459458f8032019a1b1c6590bae36546578da1078e2f7218dc4a70cce1ac211bc50f09e105866568d0f1b22052c1e38878816f196c285805d0ca63d246448c8518ea024e27c8b0480bf024c05b8ced19fa0d8c02f80b7012633f46738cf319da432432d86050c0217e432c856119e214ec0b08305198e0bac33a83e30cce0fb467c41618bf2024c3008561016e33f46738cf319da017c864865b0c0a196453383ed05fa0f8c1728676816f024c02f824d0032017432c80b718fe35d40b0839507ee0fac3328663228a43b42eb8d730b7a1a420b0c05f046a02dc5eb90631a3e00c469b8055012635ac0359107049a05f46b4835d02c2334c059816d002a19cc3e686a1012e026c68341619a6e024c6ba8d690a7617e4300856100ba31fc02f823517ae35ac12690c90cb619642d983ed07c635b408783c702c242ac45840b780d6024c02f824d0032092412790c920c608d430285f902de0c6c1ca83f707d608dc05b83050cc619942c78d771b1d163e32c85d70cb60f8c33f858f148e255c17586911a7a16f46a14a478cea1cae2d88ab68b1f3514175858e8ccb006446346638c0217e4395458f8ca6365486d9149078e2a5a11bc05d046e320a05bc05f06360fdc864865b0c0a17e417e810f02c20d3c85580b710dd08de02e8c7900aa08da18dc16f00d6024c883805f2192196c32986050c0217e432c85610cca0c142c784d507da0f8c3318c671a76335c6c790771b1232a41758aa7156229b454d809f06362c0420e8f448cc7196432d90c907c60924127824d0bf218042b0903d02fa08d43318677148e0bac66c8c97067a2baa33bd0c9046a19d452991390cee34f233ac6530cea2a9a529c53b1b02329c33bc3c70b622a7233acab1075a2a6a331c06b19c2365486d90e91b0e02cc33b458f8126453402f824d20c64324124824f012601ac0b78a690bf218042b083fd0cea199430283050032163c4ab8a528b1f17e430085610ca6163c6a28d391a82350c253852f154d163e30185f90906194c2c78aa7154236148ae8d868b1f129c2548d9f18d636145588a6d0b1e0c8418d86631e8529a681e805d190608dc1f686b48ccb17e481e805f049a0074124824f2192418c11a865b0c0a196453383ed07c6199417e810d021e044c2768161069e42ac43782e5227234fc69e8d0109f622bc1e3917094cf024c02f824d0b661ad602e8c8f0cce3222049c05f049a432402e865b0c0a17e432c860307de0f8c1fd83f9012633e46788ced19e631cc6738cf5193216cc1e38305198e120c17584631529024e02f83f907f6196432d90c907de0f8c126823500ba194c2fc8603012631fc6b58d6d17ae35c46b485b3078e129c669848308c62f4a049c06b01260fbc02f8249049e09348649063207a0fec33285b30d6a)) (q (ReplayFast.packedGroup 6 0x5f40c1824d18f5017e02e852b0b7217341fc8c8d0a663202007c00f19e6017c1e9833f07f233c41ae8ced19d20a247d983ef19ea338c02b81690152025c34f86a30f961ef43a4872f073614ac2dc85bb07f6408467c40939fba09ea03ac0e51219003e02f83d31f66017432c800f00ea31fc6b58d591a96024c6ba85930262019c01e803f0076413413b907b21562152098cd7507a6352c6ac805d18fe196411082190bb235cc68f82770b7e09444ec409387de341c0b28d59014e0f4c33d83f91ad2015c04b86a50f421dcc6a58c630cb6194c6b683fb0a1635c425384f90e2e2c142738595063a0c948814075801e0d4402f83d300ba196403a8c831a9e29b4191803b159627841fd8d8f0b5216c45668ac9152e176203ac05f001e0f4c1a8809300ea0fb409a40b78312070203ac09300be003c1a8818502de0f4c33d8659016e129419183190952088410c8277026201d432d8659011241541ee815d06ce039c1c8407580be0f4c007835101261294191865b0ca619641f18075101220341d6880680eb196402f83d3001e0d440c284a9043209dc11081eb012612940b7867b1f6601d4330831b0d62090a098c5f10cb209dc2fc864b03d63ecc3008557100a04c482a865b02ba194c2fc86031fc2045423f82368263196432d83e306c604c403a44a980be003c1a8818507a6024c25283230632019a252c6590bb6194c6a38d5718c235442e08b7516c2129456640b7816e19fa049c3ef012501d603a83211a0a027464d4321814e026c6514075812e1a7c3e586990642341468e8ca3029600c412c8074864341ec83943198cb6194c32c803d0076413402090ab07ca21f444183ad10f1024e02f800f06a206141e9867b1f660fec535867f0cea00ec04941338442019a049c65b0a160f4c1fc813302de019c0f582190632024c05582511f5d06161e9805d18f60c8c55d400f801e0fb40c28d6b00be0f4c6a583211aea164c02e8c7f043a341c7ee85b2830b003c1f6800f030a12a402e8c8300be0c841e98d4f02de44fc7d986590cc619c42eb86c1012d12a602b91a4830b0c84007805f07a63ecc25486770e560fb4191821d07a644fc32986630b761ce42c98b09030a1f343cf85b50f9f14ac37547399f8e3452395c21d07a6340c04d8fdd194119de00783ed0ced1c7e2ea86628dd7163c0f1467780be0f4c7d9800f064212a40b7913f0cb219dc19186630bae1b041fb809700ae20342c98d868d831a943d0871f064608740b790f122620b8454b86b58032078233bc21d07a644fc32c8d510cee353433185d70cca1a862a581e28cef194c02b835d012e1a7c35187cb0f7a1d2439786630b7646a2331c21d069e0ac2254c16f07a644fc02e8653191e31ec2c98323161220340c287cd0d42025c1f6840886430fec007426f84de343404f8c9a84df02a404d8caa84ab017463d840919020a2402b835d2089003e02f83d31f6601743299141001e31fc6b58d4b1a0e35c410e84a704aa35d489f85931056295c6b491250e721f34350809701363f7465242559ae2017463f8d0707a60fbc1fc8d6d0b2235a44a984f900ae025c35287a10ee6139c231845719a6044c6b7400f80be0f4c0078d8b1a9e0c8c891805d1906362c685865b0ca617e430183ef07f2142c6c484f9160a138457e84790226120a007c05f07a6003c1a78135826a02dc6a94135a1ae02de1918134801f450402f83d31f66194c1f780b707f204cc12a821d069e0aa4158824f0b76173418c800f0152340c1378d0e8633194c6c88d5104df129c529400f812e1a8c3de872f0d421f3437586c10d3e1f2c3a485f10bf2192c0078d531b3a360c1919119159e0e6c2b788fc801f129c00790211a05003e1918ab9001e04e212ac28920a2354c6a884a712a504ce32d850b00ae35346c18d811a120c8c27c880a8127194c68d8d2919fe0c8c2538092816f017463d8323016d017e02f813319d6338c0538ced02d2339c02a8cf300de458c04b86a30f7a1b7c85982e50f9d04ce0998d3700be356414080551ad601ac6838165014e09bc6ba80970d3e1f2c37b825503ea0a742e083ed1ad90956683816500d635640538d3700aa0a0404b869f0f961bdc6ba83511ad6017463f86531ae2129c18c901d04aa347c0bf8fbd053a169c5af43199aea356430085f90cb217642ac8d730b7e1a42137cd591a0e029c0b283511a6e0a0402a81f504de0fec6b8426f80d6194c2538faf15862d7c12ec24f04722bb212ac05d18fe07ac0f68067007e347a121cd51221a32aa0b0c161067a2c7458d41618e562aca09bc25d013a3eba09ac65315862b2c25385931b3d04ce02f813722c605bc03581331a7635746c78d0b014e04d48918d8b04aa08f209acd8f06a219646a78323159627842d483ed0bb62b32099c05f06a204dc0998243026a08f40b083f71a2a316c68086530c0217e42b08d090a762d7456484a516dd05868b181611a8a18042fc865907da0fdc2ed8d3d0ac20c620b0c0a702de01ac0b0825580aa0fb4124824f04de401c7d781ed1a4d05860b7806b00aa46ac124824f04de3ec40f68d30826b017c09b82550d6a0c84523803b0cc604d40b7806b014e01548b180970d461ef4397835102c212a41f5805502de01ac6c885c114823faa254c4a918d6015430085f90ac2360c1ae853b073e) (q (ReplayFast.packedGroup 6 0x17c26a865b02be17c4302810f05b642ac4418869065e41b446a81131ef9017e15d90f90cb6057c0378653021e42ac46187f1094e35046878d53195a0a1c02f40978bf218141809061200a003a031c00f0bf2196c32986010cb2057c03183f707f61584000833f0b2634cc6818ca11a9a052c29d88c107da0eb41f188b080c7196c0af80310bf21814180865900c6338c67c833f19320fbc1f18cf50a1613e41e388af021e42aa031c00f21f201bc0318d011a1e340c64d8055050e129c2c981c707de0fe41378d0d1a12025c1e3835d0d520ec4048c7210e7d018e00790f9006217e41a38601012203ec153822900c6156400085a90d2103ee00785f90c0a0c04018865b02be01bc32980fb0b26071c1f783f904de40f408790ab10fa08ec7f340fb8ca634cc650814b107a07f40f78d55203a346a048d0f900de129c6a08d53195a0154143814b00bf026c7f34031801e0d1c02e865b0ca631cc63a8c790062418c864824918ee057c637809105420a940f7814b107a211c7a485a907f6323a018c05d18f20154639800f18ea0594170806f18f60a1c018805f000203ec1f683f70812320404b9013213d03ee007800100ba31e432986010bf23d2407d83eb1902158434d40fb80ba322463a865b0ca6321428586da8123017463a8c730cb619640af8c6f0122052c7a483ed190a0f8c1e388b2806301746398c7502ca00c2048c05d18ea0aec32d865302be31bc0a588c28063017463c8c7b050e164c02f8c8e801f017430285f90cb2003c0918fbb01220d3417f86ad0062320c66b90dd14c603ec1e98d4f047225fc13c827700763fd207dc0311a1600c40488d5d216a34ec1a686050bf2003c7dd82ff19ae43746b58a630ffe05cc029828302461ab405380fb1a9e09241278fc881f73edc11c8f6a806301bc00781230c0a17e47dd82ff01220d3407d812d03d600c43fc8d071ab2014c0b380ff1a6e0f4c10c867b1a96347c1288fc881ff048c3fc816700a601bc35682e90502298c12e8fc8806304b40f5800f012203ec03781230c0a17e47dd82ff0d5a0d3432c8a79075a03fc1e982190cf609dc09a8161006233fc68182e704a225fa018c17300a619ec09186050bf23eec17f86ad069a00c4861814282c3351c1738322828705cc02982e702c104d60378fbb026a05ba07fc00f0c0a17e47dd82ff01220d3409680fb028603fa0b0c0a71f5e025c53186a304721ef465c86b90125050e7dd81230d5a05840a1865b0be2194c3028fd9028a007405e816305b6020c0e2412d801e024407d8661001d03fe1a88fbb0c0a17e4182806f03d6048c07f8a79075e0612018c321047a00c483d8fae8063328c68e8d4704b200c409641859f7608dc8b1816f0ca6051405680bd030a340467f8cb505d605fc01a81cf002a19f437141858ca6051405e8fd9028e05cc8b18fbb046e3f7c11b8d3519763474868817f1faa024a0b7cfbb199233446658169014e3ebc12782510492333a07dc05d18fe31f414180fa826b0f4c02b881d19aa0fe458a40fb9f76017463e908118e231d40b9805d1f7631c4029806f1fb2051c7f34093815e03ea048c00f02460174048813503d61abc10e809318fd04d6007805d026a198463f41358122003c7dd81230c0a17e417f86ad03c2163c049c09107a6003c02e8c8318f6024c2c98c8e8127017463a816900de0f4c7dd865307f20fbc12a852b139e00740a24091801e024c6b5813500de341c09187f902ce34dc7dd82370c0a17e418286ad0122352c2c98d7507de164404b86a30f7a1ae4174818501f5024e0078135012505861218a78812717c40078fbb0c0a17e4182816f012608a4325860106c6156411182d9069e07ac883831b02c242b408d83d91a76363c6928cc11b1a0b442988a0687b33eec11b81230d5a196c2f88603162a12940b982e70952104c7ec816307b21144250845502021aec3d086e11f6e20a20b0c6010bf205bc11485590446048c35685b302c2363a2d9c5b31f76048c356865b094a3f640b18083055d16ce32c90c304f60aba18dd107001e048c7dd86050bf20c143568659063609ec86185b3214e349466b9171198202bc7ca466180ce050e01e865b0ca6050a0b0c5a902c1129653c8b15075a129453a45b3846e01bc58a81730cc2164c6628739015e16ca330c1731a66340c6ab8d511a36355417580a90a6207cc63645b3846e01bc58a80970d461ef435c80fb094b0bac69985931a890d8e0078fbb0c0a17e4182816f07de024c0f582230452018c151824906370d3c00781231f7618142fc83050d5a024418d8d4f22e20c8a18dca791f7608dc09186ad0cb6196403783ad06360d8c0b982e714ea0f8c86184a91f6e1b8c3ba84a489530b9c0b98cb71a2e42447ca44a58d4e1af404b80fb015e32d40548cc286c73334172832394c608e44bf431b8be217e432582371a66340c8528ccf1aa2346c6aa82eb015205fc7de8a7f0ace29ea049c00f026a024a121c3ad04860b9c53a4093801e3eec30285f9060a05bc32c831b069e024c154431b801e3eec30285f9060a05bc18cc03f1ea5090e66682e514e908de0298055199906160568f9282df048c3568fbb00ba31e46418c7518e20a340b482eb00be323c2c98c7b026b0934098c01d1f25017e037805500ba0fbc20480970d461ef436f805f03ae) (ReplayFast.packedGroup 6 0x3cc433448938e2e29e45338535154221ce56685ad066e21d430e849f099a295c28784d507fe224c563453590e629e453389e314f2299c38b80cd0c6e18d432a861d0bde17e419b833510ea261c5318ac101ce167c15a8abf0cbe106426384cd15862b1426b8a69090e1d4c798875f075e19a429a846495530cdc43b4aa7893e1942550c87314f2279254ec5ad08022f9254dc4c911852a5e1f6850e952b293408f4a798e2e21cc5338331065e0ccc06686370c6a18742f785f912e6277442c89ff067a039c4fe88bd1406127c266865f0a12143c2cf84d507fe282c50285ad112715945f248738e2e18dc31a861d0bfe29040768be1033a299c55d833306622234437888f109a0ae420c81b71066224c2b4887294eb23cc45e4a6f85ce39c2536c5110a4929ae2d685c694d31064243843e94cf18dc8604a478a2216b4292854111a712fc3bf48bd8832299a439c65510a714447e547178c6e18d4319861d0bfe291c199833114d229040768be110e6214c44a88bd116e0ae420c871691a319843f34717919606dc421865506a60a4c15288d30ae623442d485130e2e171a534c32f2182281a533c487130a10fc3ab87e294af127c529c4cd0a11291e3198adc9483039412147c589a21f124f0c5ff139f03b412149bb899209724bfc42b05d5255e05e813c92a716a4335490d884a0972461c50f07da1422460c5230f3319fc3cc48b38c2622bc221439380960e3a1c5c38b00360e4a458c44b0d0a1722457c6570899225e31a8f709123130c212830490fb067411e483d8eaa1e0429185e7087920ae21282549053042440ec63d0905203615e87f890170a9c2ec4809884609ba403c44b0be2166a402c42306091ffe15e82dc8ff318f408482fe8fe3186c32f47df8c7a0424249847c8fb71d5c21f47d9836e1d42078c0f104a91f5e246843f019a058a3e9c42505b11f362f7865e8f9703cc16e47c581ce0c123dec2a506a50f3e037806908020f3a3ddc0f306091ee602a873320863f04804800b03a11ede26282da8f6715042f683d88f5f029404c80a31c891e961ae87a387361e86538805a8f3f014c23190311ed2040a3cdc4cd02c51e56016839b0f2729c4873479189de10ac16c478f818204f21f2c5a107c91e2e11290d28f0b0b9c7e2478385520abc2e6822e8e431c84156477d818e04f23bdc041118d1dd621584c109d20b623b9c1bf03820afc1214079813e00cc1e580788edb04f40a080c905b11b5e12881810dad1d8e346805a86e70dcc1b8860c8eb7132c1ee4751857a2f82381c70305a91d1e0fd910e80ef009c1e590e716d601da3a2c5cd05591d0e0bc86cd211e439a39fc2730cbd1ce604c802721cd1cde267865e8e5f09d432f472b89f61012391c35707311c862ce865e8e3702ec08647178d0a0f621c6c04d07191c5601a82d101ad1c4e1b5839081f7009c0a580fa8e231a2c19346d98db20cfa382c2b7064d1be61e580768deb00841c7418d831a0702379c6170cbd1b8e23181028dbf06340e246db86ae0e6a36cc6e1094a0c3a36bc27f0df208fa367cf630a4d0db619f8fd306450dae1b6836b0c191b1e847805a8d8b41ac33446c18cc213f235dcfc10d2a016a181c64f08990bee17d85ff06051ae681f839a826f01a409b46b180aa3ef2357c0571f711ab60748f4c8d57029420246a980de4492353c0691889024e0b380928d4b059c89946a380d2461a34fc28720bd016e028805a80c3014403045278c22149a0e7c055039d01e60348078847f01b411f413980d604e21cdc05707350ece03783b28733015c1cc439f80ae0e7a1cec0570739074e02a81d283af01540eb41d180aa07420eac05503a9040e029810281fb014c07e410180a604021d8c06f07610ed603783b480ef01a403b407b80d201ea1e6c40107990b5630a82d48887184c22144418c26110221fc613087d0ede03783b6887b184c21e424180da0902294c6110a51148e30885228a4b1844292469b8f8a1eda34cc7c50f1d1a463e287628cff1f143c1467d8fa61d0a33dc7bd0f2519de3de871086c71f2c1b146758f961cda05cc723017119ce391871a8ce31c8c382466f8e461bd2331c7230d8d19863be877a8cb31df43b646578efa1d6a327c77d0e8d192e3be86c48be31ebc3cd45ed8f5e1e422d9c7af0e8916463d78784875f1f7c1d7458f8fbe1e5225fc7df0f1512f639087a489771c843a844b98eea1e8a25bc7750e2912a63ba86d8894b1e8438944538f421b3a00ac7cd002911463e686d6889f1f6c32b444d8fb2195a225c7d70cad10263dd85ec87b31ee42f643af8f6617b205cc6ab01710056339801486c719bc00a40fb8142014407d433f80aa3ffa191c0b300a63fe2190c4d11ee90c6e30b8f5a85bb186c16e43058c321132175c65309710b7e32984ba85b7194c25e42d98ca612da15dc61908a509be30c844e84bb186422542558c321142121c61b05b508f630d82de8477185c32542378c2e193a0e3c653097d00c61d4803080bb0174644418580ba321a0b7c05d1909058602e8c8282870174640413580ba31f2096c05d18ed04a602e8c7481ff017464640fb9b36016a04bc7af0de5018e2d083dc8063003c30285f90252003c018834880bf136c4dd4031801e0d1c018805f04920934150858e80bf00c400785f90c0a0c0419d809700c6)))) (q (q (ReplayFast.packedGroup 6 0x313a646c2831919350605589868f4302943d04aeb89262baa3cfc1750f3d02d605280b4879b16a41e6413982e204e20d6c02b03592ac62b38ab08df3027c37c4077813e01da69fc0a920411a9e02b9030804f009c3534cf1809a33c21f3c4d307cd34f62b28a6c8127014c04946a381321a8a672c54519c934ee026838e9a7301140e24d378a76329269ac40109f934ce24d85069a63069c1324d298cba142a5b5c1a516d5349e14983529a4b15fc62b4d1f8f52171a59cc5691671347600e80170385346e0c481e49a2f18242ae4d158c160c02689c2171f41343e1ab839e9a1b1c6c0904ca58f463292685c17f03de073a642c1831909342602480f49a0f0dfc54e4d05866e0ce44be4d0389920c12680c63d0c760e9a67fc5ad0b522f1a2b6c56d0ad615dc495456d926215b45e54cfd94322e4c06988a499f7034c45e4cf9978a15dc4944cf786fe247a67ac5650ae22f2a550cbc515422efa259c0c9096533ce0bf828d039d33c611282690317062c0e04cef884a0baa676c51d004533ae30f8f330cd133a62468f8687630d641e283b09097028402d482d905a33a442581a510a133a60d081a310c920b64168841034e20ba665c4cd1995339e17c82f31f2218341bb802299cb17ec2f986010c0e087c671cf9103c533860238084993f14ec64f4cdf89a6058a66dc4cf04a9336620d843c8fa31f442804cd7896a04fa565c5050cbd29f653e86ef159533567b4839e99a705fc0e74cd18b5a14fa343c6870c8d333e0c186b0999b0a1c82d4aeb8c7a2baa665c59f0cbd05860b3817a806300c40b04cc99c020f246d84cc78e62410c7b39009001203f2654cca91bd1157e30d8f468ab7157c2fd855a998b133c4024cc382ce3a0a660c61f0cd10f9e2d0808307cd32fe1ae83b0958305b45604cbd81ea045a65dccbb1b6e368c0a58db4997732ec6d3814d1b7932ee0a781491b4932e60d385288f47004c00287a2996f14442914cb5898a1fc2659c68d1fda0e62658c635047532be20c843c8f2b0d5c3ca4cad83ae3f4c08146c18cda1b043f34cab8c6e08ea654c1ed1be1329e263865e989f1a4c3988c4e994b1abc0e84ca3898e058a650c17f193f0a3c0e84c9d880a1b1e363874c9937152c5644c99832209b41254c9782d23f9a259c4b30289323e7c881e08e7b0ecc2da84b90e793236107829c8273129c09c4c8982da02cc0814c8780a605d4407478582e602bc3c24c85850e075a641c4c507761e42640c61b1ead31fe0af879b18fb02f40a24c7b889617c42cb476b8be21daa63cc3a90b2d31de310864698eb109c1c74c738a26148a439c4cd0a150f3626c83cd0bce178c2cb8fbf0cd10f3626c8873079931c630f864698df179c21c852698db1974635c15f02ba010c04448c18a2623042cb43cd89b212aa181c303079931a62d385190b2d09e62d0808304f1319e1a68c658526171a631c5b10a81318633f87aa98bb3d8c5364c5b8ebe119a618c613057230c262cc5110c223d0a07dc16501f5315e319823a988b39e41748ed29867127c7b84717867a1c5a618c33d033130be1bf8522984f06747b24c0d8cae10f2603c4d307c52f762d2866a97af04ac58ccb19089d2f4e264848f10092dd672b814b1c292dc6289852496d715cc2924b61883610fa3aec6710eb92d7e013805a96bb112c34285c48f5b1eb42254b5b889616442914b39834629b258ec5f10b312c6e835866a83330cc40cc4b198ce642f258ac23d16170c641a94b09825642ea583ce931d56052c7234b05804e439c5b586a296031a1c21f47db8fb61f52457c8af08792bf61bd8f6495f706440f14aed8312085c0f14aeb8212108c573c47d07ee11fa388c5b10d061f8455b419984721c420cbc19703321832565c06d04fe203a564c1890436078a1b1c05502fe0d8a562c35d0a760e7a561c53b07392b060598a62957b01bc7d541ad83e205fc0d64ab981d208f255bc6270cd52ace5598df103f63b3a559c20f03ea08346f44ab18ae22f22550c56b0ace2f0a3eec7dd0f7d1eee266848f08461eea54ec5130a4d29e61e383c51c3d1e4e3c983988f431e841ce46d78b261b5a533c0c70289298e0299048940b01340114a018a3618ec306418184fe0604128823e93c714bc1cd49878b820a72449c0c1021921d60b39019020121ce32c87e70ed617c42d485970bc219a23a9c27501111c5e11c85a91ddd1956269808302c514d631b85350e2e1d4c860832f066617fc12186370c6a18cc32a861d0bfa281c4ff885913ba280c266833d0572127c284830509aa27f47bb841914121f8428c87b48ea718dc29a85ff04861c5c199832f066218d4319861d0bde17e48608a0713fe21644ee897309b60cf44c287e10fce1d543b486610ea6197c2cf85a1141627ec5318a048ea7134426984c713fa27ec3a98a008e2f299c2ff85350486278c4398717158921ce19a8987066e21d431a8ac10c662b7430e85ef0bf2136c44986690fc21f9c3aa87690cc221cc32f859f0b422b3455e8ac714c7159454e48938b622b2a439c4d109a6131c55f8abd15861d4e20c8487087a3cb41e284fc8e2f17fc29a824313c60cd44c3833710ea18cc56e85ef0bf2133432f859f10e514d631a861d019a1c5c53c8a670a6a2a8419b887515822b3407385ad157e1d4c4498ac48ea729a426d875314af) (q (ReplayFast.packedGroup 6 0xf92013ce07004e3932818c4c705b123a64749035141923a681888e89ebb0fcc7ae4f459e8a2e5a5c7cb8f09122e72871c5630ca1437e2b889aea1b308d486c50dd899a197a86dc627183d43661d4859aa1af069c0d288e4a1ab17fc7b850d38a26165a868c5750ae224ba5eec61f0f821f845ee8646a19b18ec2ac50cb8c463e1a864d09d17c1431e1bf8b8aa18b168c32f50c381421e5285fc4110a1d412e8258f82a17718a48518668954b18a43158aa4a173349c2e350b59a421d2a859d06b1ab942c620d841d17dd3cd62b285a704ad1dae3b58f3484b7096c6384fe18c223f82856c6390c1a33b628d8ceca1573fd401150a9870e0952853c04d071e429601081c0a1471d9423350a18916269284fc5eb09591b4e25d86d29f630a0c7d84c5b98b61efa84ec1b30376008a84dc63d1f1538062168a0084b73ef43e042578c22095c3418f831c021ea42c785c704a2166212bc25b0f521e043cb8b7104ae166253ec27f14f9426605585c1050a41ca7adc6111eb542563238f4116e142463af87bea11b0dfc5c4508986fe2e02422c629083a1384422866ca10f01fc66f50838b5215cc3349081a0d22dc283fc4871da540062699000a0fb0cd44c9507b843608ea3ccc049016d096e28985c704a6096c3cc8598a0ef0dec2934ff78c523fda833c61120cd017e26c805ea0e3039c24e83048b33144c2cc50679ec631ca58ec44b0a262c72830c1cb0a81417e0108434a0b711046c78c72a0b3284c0d389a49eb73d6c3ea4d7986fe35e27dcc6111f7141463088e0099b30dfc66c8d8f0a51413e0668485087d1ec63d884fca09b10b4306504b8ece12b2824c4db1b011ec633087b0a08310045cc503d86e6157281dc627174540e62d4862b0cd13fde2d486c493bb3fdc50648e991d2277281bc29504c127ce50b89f3142140d653f8307123940c6186830911f140b618689169af310644574d45a05a35146bc8b9aa05b2e445de8489173d401e26880e7093a401c182502b8802283a814c48b1425408e28c85a70b3140863128f869473136c26c8a38a03f16a466043cd875a0f3280cc49d0ca1400e2689002a02b039c0b149838c76260a809c637093a08da808c5ad0ad61712807c2510b8d400e24e9002a01b125c18dc57f0635402e0d383351ec936362888d3d0efe164479884bf0f8e360466884571b19401e2fe8f8e94af3e0c31385ad09b6295a802cbcd0ae22f02801c0e7057540062ce86f29fff0cd442a4ffd89162e924cdc33513353f8619a81a71fc1238e0d381a511c53fee7b685e905a93fe619a88569fef0cd44cf4ff58c7614743064c1589c2136460a4feb8c0e17f47f54ff3866e0cd44284ff189a2039c12a4fef9e82191a7f5c1df0ac13f9e2708c109fc31f547b6867f05aa3f842934393898610941c94a9b89362a6a1c9c25d11220da41c94fe186f6033412a4fdb89861094026804904a92f8e5f18c709faf0a8c13e4fd598e6303660687869fa7106c4b9c419181d21664b98858909b0cdc19a884c9e870dfc5c3451f8a3e3d0a7e8c37f115d3f2e06682d49f8f0dfc5074fbf8b62189c3344fbd86fe20f27dcc3351f710b2e1658f42992f02a464b4fbb861226027dcc1a71c0127d624289f48bdf17bc2f985568a0f132c2834f519ea21e1a7a9c4891ea53ede26d86689f670ad431783ae9f5f0a9c1a64fa9891a228a7d3c63b060122be30988ae9f470cec8374f9d854e176a7cac4130a153e4e31b8f6a9eeb0ce44ba45078826141a683c4130bad15ee31d857a900f17fc11d464f86fe184c22687d5100e193c33f83d104b2341a7b5c581047515ee2bd823a97bb158c5ee85d692e70ce44b94f5b8cfe341a7abc073089a193c1e84f538a463d046384f518cae110a474c30b11d13d36091897e922b0c3448a4f4986760d327a2c48917493cce20c87da9da70dfc6574e7989b63dea738c41b181310646044e4589b241ba700c51320c931ee2898c7a9be318cc2b04dbd8bb60a8c2c44db78666216a6dac571143d36c633f8a9c9b4f18a4270906e8ef313fc3bc86469b4b15c45e74da19b4227e2078c4cf071203c26d0c32f15752b361978acc9b3f0cbc5674c2b8b6230aa6cec01b0385366e21680229b2b110c21e82d118dd356e06686548faf134c3e087550fad21a66ad88689b2707bc2a04d918882363e32b87869b1b15ac63b4d8b891a2eea6c4c5ad0ad63e6a6c3c337113536162b885c69b0714442b28b5a9b03189c2d6866896d7144c5b54d7f8c66155a44cc337113135f62d485b1179135e62458b8c9aef10bc3064c1389c2304a40ec42f021620726b8c04d0721310e62184d9186935be05591749adb103c1fa85da9ad712342214d0d9a1a047a587cb111a7a2c3a6b4c6570f9231c26b3ccff1799359607b84669ac716a47cd4d618c2a034c3ed4d5f91ae034c6024d5d8b5a2ada43fc32f066e21fa43ac05310e9356e1978337110527d634187c118e121ae435833313e91e663cc85249ab322b46abc571115535562468bc492370c3448d4d538f82191a6a8c0d311a922364fe83371119353e03381169a9b121c5934d4b890e284a6a3c2a5069935162468487175121ee197833710f5201e28988069a8727bc199886493e71234510486993e60ccc4344c9d814a327263fc4cd18fd291e2b28a4699a3189c6684c4f814a) (ReplayFast.packedGroup 6 0x5020f9cca903e63ac48f98ca903e63ac46e441f39952081410581f31bb147ce0fc8dc6a07718a481d51f1893e125c27851ef81a61102280c4010a0147b620c8489087d31ee3088c7a9e8f16847a351eb8bfe18242ab4e8183ba08c272bc62b1c89394631b823696eb2dd47284e379c6e3a040a68e569d6307fc108820b1d6147a60a68e389a2f17fc68b51e79c2a148470f51e5822a090a8f1cdd70b2637aa822c52b0735027e02b809f208947860ee855d0c120bf28efc42b038d41de20b85e720ee46da8eec1b721d91ede00f8431027a1eda7f7cfef18e5476e07386549e7b3cf413351d98ec6142a8ebc37f18e53d0627c816b02f52d667a08d3c923324645ac45618ac216228eac17f03e2074a8e9c8ed1492068c4bc48e391c6272c0d0895a98bb0b3c1688c5c8e4b3fb43924b5b8a222d6a6aacbb51aaa2e4a8e8c3351361473e5c98571173147367ee81209f5b02ac7d6432d856e08e419651718c560cf41998b1aa10342044a950618c5e4182634c5a722e231a28a9c29322a5472e2b08c8f05de18328e4cfa103c2064c5f051c783462dc2130c33104c13b3e41e8d528deb006437a4d779aee008a654cecf1952374a767cecf03ee07c475d4ecf9d72080c76750efa352080c87751c58846470e31e810908fd455e30c865322ad428e31490a30cd9470620c8629130a136c24390a2827f1304266813ea37f00ec04451bd808a02223efc4230fbd46ee5e984c9091e012c12e51b9867a0ae419351b789a209525f2c5650b5a189c5f2475b88261d6a718c14f029238c2875c5fd21d546d629987b8a36708e456883ad15ad3a160ee822c9cb7133c15d4e598b02194271dc6130d0538d671a814d029238ea71ace35029e3a12623cc471c2d395610e919c9ca739540a58e5a988f394c0a58e588d73387c70b8e2102fe15de1ab86b88adb15b42bb8c4712d215ac4b24c478ace15c44b645778ade15d42bb8c468adb15b45e851b188762e528d4c02b235146be108910ea35b00ac87346fd88a61bf2059c0b301f946ae2a381e2832f065c12550efa1de0a5a8d4c20300b5469e1838980a34b18943118a849fef3fdc5e851a3827a466e00b919aa3430ae4194519f91e641b28cec2f5069538ce036806b1c653eb61428fad1a81466e00f838e88b3059c22c8fc4a33309fc14e4c49832207825fbcc3917ee12346245197837e02dc8cac2bd0092090a3dcc7b90736003400986b0a32717141d890d28a87159c2a151918212047a8c7c421002946368c290f92135462e02681c4a31316dc2ac5187a1f6008c06e8242a30b146c1d1855ca24710642448d699ad210fa885c2bd2246442a8c1c57122ff18447c385e120c945f630382eba20e0baa8bdc60b0bfe11f28bcc0f31121448630d912098cf16b453691670f020cec3d48c66a2ef03b411e5173a29a254a8b8c3c50b8945be2d68d3d18c331846c2516d83ba0bea6c6c56b1b1945ae0bb8fb0a2d317b43f2514d867645328b3cd5d20d234f28a9c5130b2217c48a98524a2cb16a430f834f0676254c8b1c7e50d0a42e265ac653196945863bb87e109fa16f43344b1d8c222c72169c7810eaa1a0c29482d30881457e02886c2a2bb08647d0515b86ba0e62371c1750dc533be2618ceea2b3167439b4aad82562ab23a1c0a10e85455e261865e9ce70b9c1728e728ec713543ee43af856e0eba1b1c02b06c61d8a580cb010c8d45562318010a2a716640ce823504ed45462cf82a50bb14536149834ca297065c12650719efe070a6c3cd871419291e3138a469a830a146a043e581060f9242cc4d120e121364268858a04b1304812490d89862432679c6371865331e3088f7a87c3014c66343df87c219741ef4c8d85ca33ca627c283101e1bfc64646b98a761ae464f47938dc21a4c352c05b000a0742008cc4f1ece1a9400880030f25452601f8f78a28b18443415143836e2f828a0c49b1a0544fe1998682a27b126c28447dd8fba31c289dc4d91eed042e0858ae69aef43e46bb5139820a0c0289bc5fd0bfe032a89ac63b03ba0caa3c8c4c70f2144ce4fc830914e544c61a382fca1b7187c86d512f8aa21832896c63b0ab9305621284290289303e60a8c0f185142c68588022a09b18f4826512b849a09ea894c4db1f01449e0cc8c20a24b27e41868912922b24544fd51238312426a890c2bd1401098611c8260a23f2c942448b26a04b13a44bf4135a04a04d288ec4191739446e2fe832a94bf197c52f815e8df300cc37c511995b212345695117866a0cbc4c5511581fa00247d54705865e1c12889c61f1f0d44462c9823ea21b182c1214ab58cda3ddc55a50db8c52436a885c1e32135442630a87109583118c56050b1898e10cc09d90b1220f0fcc16d50b1898e0bac09d802292e742c44b98bf0994f194c6535105924222f4493510395062a242468a92a1ff18ec87c860c8e7b164c39e50fd86ce008a47ec8fd11f124661868918a05b40b44fe4d778c7a35da070c0e1004543ee15f82c1004543e616190f8820f041c08b50f9858a008a6ffcdbb08c637fa47ec33d11f905560aa812094ff2b3c19e8a7e981f136c60750f58182045a6a5cd4b1421301e0418c06a1e3042417d50ed81ca08f2875c60b05f943a641484a0a1cb2cd481acb25091a2caa55ac62715692ace5598213041e07f46ec43e589a6))) (q (ReplayFast.packedGroup 6 0x1ad491282e10cca38841af8e0e8e5b08a410e855a830f48ac9248057051601b47d5868d030e1cb429d8e1715da3854015921700b51cb6036828b00ae49248c0418780ae49248a787351f561a3429581868483492402b877b1c26387c0b59046825f4924709816b1fca1eba05ac21f055a093c2d28ce5072a325464983f3047e388c819872d20ba34849148549235a386414585930d5202d41208341025e387470884b3239546b61f98e2320661cd434b924904d246b470a522995f6078c888ce1902fa1bb61459110847f4924295924d1b4648a470b821f15da2bec0f182ad1c2a38641fd83f302fa093c0158e2d1c460a2c2c9823f0dda423c103805aa49b384c202924b87e6388a839c06d04a241ca924c0a91c25491e149822c8f1709a43c5523d8142384a918c0a71c25479e14291e6a42338540158060990f088410e8e2b1c360a142df80a72422321a006c3e110ea01b40068e19073e14ac57d51fb84d20ab28f3c5bf05390f4607b811686cb0a3c0ff83f707d60fc47148e251c4602941e883648e3f0fec7144667843a019c7158041007e479c70a821d23f5199617a86650e3e3892332c77b1c3e0be41798c95192633943068e1305ea387491880a90cce087433281e28ccf14ac2a585471c4238b402b835705220e6c821900900d6199c70884b31c51485e5769213840e38527a0c02b09ba1a5c25d868d1fda02947a08e2d0b7a14bc20587a12066484a7a0c3fb1e8238a269fcd3f1c253d0601584dd19ab1a4c2298e130f5f02947a046bf83d60ffc110821f0436368c3d78e1500561374349845307f6384c7a08e288d7b08741108e1b242a38aa296c405242d0d7e9228e1302ce0d7c70b923d02fe327c1b0c3ef1c590d7e7098167192233541108e2b07da38a423181010d7a1afc25b8735062a0c3c32082c9059a0d84296835f07310d861cf836106bd335670981671f2e019c1f68e1f003238a41ab81e308c614ac66a52459c26059c0f5820903de08047158e171c361dec35a80671c3e0b8400c835703c614ac9218e2507da38a42318cd599aa0402921c77b1c3e0d5c1708e1302ce1014711839b0e623d9c0808463241d490637090971ece402491fc0091f8948f63708f670202118c91dc3ed1c5148e610e834aa46f0b9c70752359c2a479c8fd52338a6614c47108cad87f238b2005c009001632b26b7c5c11add48c60b38169245f383c916c2f51c39486622a8463243148ae0b58e12a41307ac85b9208a22b00fc90447498e9a1d2480b9114a44f07ac80e8e15244a07bc70b52258a961baa191c2e105ea0c8c7074cd789f22e7a538c213073629c48874a0587a63862395ccd71c210dae1b58a048b57059c0898e0e880b02a402b806f080a386c8d592270e9a40240b581671c52383c2d591f7243d16ae2e09224880b02a41ae877b14f2101471485ab02d2059c0b28e1d1c1e38440898e2707f61cac716874d2086456c1cd84550a76224c911c2f51c2d16ae2028e290ef629e470f80a906ba015c037922307361cb48218d210e9a40241d98e730b564892911c3ff07521dec1ef8a79045214ac80e8067123e385400c81ef03c6385a202c77b14f202a427c84050e9a410c9115227a086456c9139221a44238a2913c35d20860e6c8ad8455244e05a40b381651c3a383c708889305ea385c914c53b2449489e913901d1c29489e02b806f04023eb4912c3fb1c5946ae13f8281050a386470b8e2d032208848d540ab8502015c05583fb07ea38a4711806f1c2605ac27c8fab0d9205ea911d15b2443118c22b8e0f243f044c713521d9c36080c0558285241a170457d829904a23862129c2530815486e01587a4a4330434707521787ea388a3a0d15b0e8145d670b920b0d711376052805a873b02ac2e1840a84a742bc819839d04a6388c26e920e8d6b087435a80668e770d74354873b2086278a84cc3f507e638b471483472409333e0368cce9a7701bc3a0c3e91c4507e60fc81ed03ee38ac70a85b3a03a368a2cdc1f50026163e37d8d40802714ec82190970736004c64f44bd849a38621e8c4df08150d96037836485373254649865e84a70d5c70f800d06aa0a142e080ab00ae453c4079175097a1bbc1e182530b6a14ac29d8e171a7638540c08e19048a2bec12781eb2131094e1ae835706c20034055805719220f443a085b30b1e112c2cd82530535485690a820f1a81485629785c101561bec38090430976278c1ce840b06ba484e26d8e23241f0fcc714520d9c360a142e081eb01564834715920f24231bfc14e520f8e661a544f1800700b5483614280ab03d634dc70b85c104363854015805b0d2a1bfc14c824f04a2091470c520b863248260f78e14a40f199c71452058cce3872901c53b1a1d480618287c512ad2b1e1978abe94f729ec19e8ac688e711ac234860c88df11bc2398f908a8714442a151ff9696226c0698a0ca3fb134c1ee4e61a3fa39841e48e24a3fb0f2c1e28e228d8f02943638e728b1316242eb512b87a609ea01dc067003200ec8954c5b98b631c28fdc209125147e6526811aa3ef13ec20551f5821212820c3c187215d2c1604c8b04a3e7010c07a474b878a39cc2c9874b1a420eca758c3c3071539ce1e284069bb32bec576827a9b930da41c84ca999523ae41098dc69953081c1048de8988b39cc62244b18962) (q (ReplayFast.packedGroup 6 0x5d40f482e10201031e10f81330d41031610982071c5638542a38aec81830b840488e1703f60752048c2f5240900be37485a507a638642c9802f1c42152c64d8e150302386c10f81e3026604e2017c33b06ba015c33a8fed0dd201bc3548593005e48c40c08fab1c2a2b2410d8fa10a560bd41cf8e0f02da2112017c67506ba1aa42518fed1c36411410f86d50016079c0a283231c21002e0058e29018a00bc7079181005e383c0488e1705d200bc7078289015a071c81340918122002c71480c502e2384406480c7005e383c14480ad003a325464981cf1b46384c0b380c11c5a11bc0e3831d03d103060b88e1101920304710801f002e007464a8c930d7a07840f190ff0a8a38ac33392151c35073e0608e21005e383c0058e29018a0a24056801d038e46040299027229e0eac1708735000e07a429590ae8123002c0488e28818b4924048c3ed1c49002e0488fe30016385c0178e0f02ea03047108463051202b4062908b00da2812062c0c11c4200740e740918016385c0608e21003a387404880c5039f49249188e251c360fbc71681cf0a5e14ac715821f03c5031670e80c11c4202b40178e0f012205d42318289038e422a005c0c5018238841928e2d0a7600bc707817508c60a2405681cf0016422a192c02f1c1e05d40608e2108c60a24056854d14c6071e00e806d097905c60b88e2d0a9a071a0b8c0c11c4205c470b853b005e383c0e382e9039d071e0178e0f02e2385c17481c685f340cc71141cf818238840178e0f015a492471283ed07d238a43cf8e2282e30304710802f1c1e02b400e8171039e49249188e251c360fbc1f681e903c60fa47168e2905c2087c7118e2b0a5e1e7a0e7c06b005e383c0b6828900a605c48498f67015a00740f482e11f8905c6091801d039e05c40f082e1038d05c617c8e1b0246073c0178e0f02da01ac0608e2100a60a24192817106ca086c6d18fab1c2a1a348d4432589c607ac17c8e1b0246073c0178e0f02da01ac0608e2100a60a2425c880f1c5a1bfc2a38e2b0b860a7217cc123039e00bc707816d00d603047108289003a0be4712832503c2344c25c821d1c2a38b45618da2864b01ac0178e0f02da0a2409181cf015a0c76170902685f3048c0e7806b018238840178e0f05120fb45608e28839f14ac0608e21005e383c056801d249248c42a68e251c3605c41f683e9043e07847148e2305c21e7a0e3c02f1c1e01ac0b680ad0512409a0b8d13723d6155c30380ca818303040b880911c3905c67f180c082730fac71240c5805e0ba470740c187ee38a40178e0f02ea0fac7129249015a0a241f88e2300de409a002c05b000a073a048d237005f0be470b855505f2385c062902f1c3201540608e1100d60a240178e2107ee0fc41fc8e291c4638b40b884a70b26453c04883b4805f0be470b80c5205e38640c18055018238440358289015a32440e38e2d07f60fd47148e2302e2424c80486b1005e410c29b853d0272456c18e83252201071e0c180c11c220a2464f853b0dca333c39a8171073638a41ae924a818b0be470b80c1018a49242a68e2507da0fa40e385550b6a1a0691e8da28b6b38449248e2507d2388c1f68e29094e0fac7168e13014e386c2da835f0ab516d670980a71c36385c9248e2507d6388429d895504461ae470a455583f2386c0fd920b1b450ed600f8017076e0ed41ac83c3071e387a2a6d24909c70fbc71242f9820a0be225cc1eb0d7a368c906821f0cf214bc71542f9818a030c00e8c95192607a417c8e210a9e155430642f99926325406280c3003a07a42378e2d03c203047088289072a0d946d184e3097205c471483f307da388c71282f92419138e00e92490146389470d83e907da087c7118e291c56129c39d84bc8973324c64a846f06ca368c0f5852b00d619e21b2ce2d00ae0e540f5806b0e5a08847098e1b1c560594053880f0dfe479a17cce2103d20784689852b03d61cb470a921b1b450a261b282891c5a0a2c50241038972040a144c365015a00741fc83fb07ea38847148e23051207a417082f91c1e118c37184b99ed2456a17cc01d06ca0a240f48c951926031417c82f51c3a452c7f242898a560fd471183fb1c520fe47108365015a00741268e19051238741a4853905c211ce3cf8e0e88df153489743659c2e0a1c8178e18832b0a3c1b0419388aa13d4713846d22b63882099c365192a324c2378e29032606542398e27032200647168e19051601b492483f11c46164c25c81331b4512e627a805117721dd467f8baf0816138c340436580420e9a0e8c531051e07fc0e886e509760d920ebc01d03ae383c1d2810c83af492429580532302075c70b81910a963864715806d051616f440784b90b6a164c8d641d7a302075c8e5c06f235b0fc471141d7851e014c924817d2012425c17481d6a303059c7094feb85863fac7fa504780a601549118e0e958707ac10f8ac31c553f961448e1895870fe47a08e208e8f49243a3426984d2484a35cce1702fe388464f86e50e6a2b0c9108e171c4205fc64f86e11ece425c14780551c260fb471292490aee389c08985ab1c1e4024174923e8aef492470b8e2102fe327c37284bb1c261ae48fb85c10b7a386c3bd8e2a86bf0fbc716877b1c3e407470a835f1c2e05fc2bb8ce587d638822bbd2090aed0d7e114901d1c2a) (ReplayFast.packedGroup 6 0x18ec0098060818b00246d1800b192a324c92480c51c2a344c0c4863b06d6387c36d802d038f1cd434b84dc80d7002c1f583f707423894714806b004a008c0ef81d680d700246d183eb1c4a16f426e8697097634fa029c0091b4601ac70b8aed1c2a014c0628e2103070fac0638e24818b00246d1802b0f4a388c1f480ab9e823892035c00d1c5a016e14780091b46014c6528e2107d638942de81d103063864831817f1c29014e0048680801b00246d183ef1c4a49241fc83f51c42388c81987350d2e014c02b87a500563854576800d1c2d015e0048da303fe082c70b8aed1c29014e1f78e250012368c1fa8e2307f2388481987350d2e0fec7149249001a385c2a88013018a016a009c0091b46002c64a8c93000600b40158e1f1c2a344c0c4836b05c20bcc239400d8012368c0ff910e801300347cb80091c5642dc91a400d8026492471283eb03d6003470d82231c2a087400992491c4a0fbc35c8e2c8027003470d82231c2a087470b817f03d600247158013051e0a347168e1d07f20fd49198e211c460d741cd87331f823f8c0e94013801238ac0068e1b043a385c0f58e13002638b41fc83fb1c4238a4299816b0f71004e0048e2b001a386c10e8e1700aa088c70a81eb1c2614c46509097002640240b58e2907da16ac1fb8e250aee389a009ce2b1c2e14c42d2806f104e388c1f8855a801b003471283eb1c42003471281eb00ae48c40048e2b1c2634ec1f78e2d0b7e0a1402986f7039e3eaa006d23103d600247158e130026385c0358e0f02ce00347109215015638b427c871e801b002471585c32462384c006817b0da21bfc8cc829f1c32093c122400d9c2613e400640ab82f61b4c1ce406b9c26004c70b82191c2a002471585c3246207ac0898e270c8a47dc3a6874f0cee19ec37f83170af2069c14f4013801238ac2e181eb0502004c70781c700a61c0425d839c80a748c414e4013850248c40f580091c56384c0b38013236a3882009d1cb1c26059c1408055001238ac2e192311e9e00361fb8e288013384c0098e0f00a6059c0068e25249200241148221044e386c70b8e1523560ba41204009801238b403583f91c4101ae0048e2d001a38942968e128013079470d91ab001a38949248e130026383c0b380530b820024710806b1c4e47dc22d874880d738840068e2500d6385c0fc80aa8013003471281e51c3646ac9248e130026383c0b3805307ee38a427c827f0da21b2437f8fab1a8201b400481f51c32116470b82e118910796709800d1c4a49240098e0f02ce014c0f28e2d0632385408d82051c42489470b82e9051e09069208d0a840b003471280131c1e0e5403592450d7107960068e251c260fe41fa8e21080a388a006c28907d646ac91883ef1c5a004c7078e1307da38a40b38e2104a2118c00c804107c2387c90183571c2e0e7c110852b001a0b840f24013a43e004c71283eb1c2608140098e2507da38a427b824108aa388412880411c3e1c8c398845304fe0a261af8e1a84ff48c40bd425187de38b480e8e1500ce07ac11086b88483384c0e7c16b2475004e1028e130016004c0b581651c52384423a8e21080a388c25a81448027073c009920e839f384c7118405039e3882009c4d50026386c11481c707fe08141fa8e2d048211b4463850d244a249c88a8e16848313540098e1b0ef6387c0e3924907fe081422a8e2106ae0e64821874d081616b42d782410226143441242058226389c10282511c4238940e3827f1c52143422b8b9e84ff09447128205249a3882128c2051c42002c08681131c4e384c1f68e2902d613dc22b82511c3648c40bd86cd20861d02128c3ef1c5a407470a877b0cca45d2102ce1307ee0fc4714816b0272073e71183ff0026386c114877b07be29e4913891e8027071c8d582931c2649241ff800b0026388408983f702f6143436481cf07e204347118abd208e0d2c40c41cf9c26324c64a817b0d9246ac149810908ee11c40e78fab00aa385c1108c8e839f206c1a4834a838f384c27d921e8027044c70984051c46492471384fb038e05ec70b86cd03ea004c1fa8e2c838f384c2028e23052608840058c951926071c1008e15031200fc011837522ba339c08d41c786a6244a035c6bd00d6410c7cb8e1f0f9e1b6a035c1131c1e1af470984051c4601ac70d86b50dd614ac921406b8d9a384c0898e0f02ce015c924800b050a05ec804817909f201ac0a3872b1c5102ae71080059c2e001470a817f015638b464f90970b1d001614080572492002c2cd8e2d07ea0fec7118e2900de0d7491587b9101e3eac80485331f821a348218e2b0732486417080050b650646915915e830338b41fa8e2307f638a41ae806f02fa015c924800b192207240c481911c2a386413f8251245641cc407900914fa170c377904303020e641cd85952432118422e84630f66383c18f922c82e3386c2e183ff0ac648c41fc83f11c5a177471181710312064470a8e19040a1b5a0b8c3f11c4601bc1fb8e2907f238b42e19231001607a40f181eb020203246d18e13190e383c7d68e55103d04060ba8177245d0326028806f050a35bc8af8a79004a43f2063c3f71c52492464a8c9315da385401583f907e238b471180c71c56082c2de805b0d8e1a3434b8e1f0daa12ec1b3840b09ea389c1d3845508da11a42358e0f1f22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6041fd83f503d238a471182e1020201bc0018e0f05ea313c70e400388c6040c8ad8003038d002e0048da31c5600342e1821107fe48c4149800b004a38842a983f707e20e9471685dd1c52388c49781dd03b6043404880c8804b14ac0048da3001a48c490a8e2d07ea388c81980138e6a1a5c8d74007801a0a4c0048da30026388402b852b0a8e38b490682850b82016c10692310012368c26e8025000e00ac8578e150e66062437f81c1049e0a6202dc5c10012368c918868d0d2e3fb425d825280af004c710800d052600246d18ac91c2a00ac10184dd0d2a1bfc90e80570302078a02bc0131c4200341498ac91c2a00246d182030056137434a86ff243a1afc7164013801a48c40048da300a2152c64d83f71c2a38a4015820307f238b4099828503d204041f88e2300de1b0a006c0091b46386c0068e2b0026016c71280571c2e152c063409182ea383a02bc0091b4607ec0488e15016a386470d8057199a1b2c346805b1c4a00243a38da2816b02d402d8e251c36004c0068e2b0012368c8fd8cf107e216ec70f8e23005a1b1a048c05b1c4a386c0098057012102d602d8e251c36004c02b800d1c5607ac112821f1c2a385c048c0910d1a1b2c6508cac812300246d1924921e5016e70d83eb0025014e84b8c848027388402b800d1c56014c048801321ee0ac471285bb00b64264711405b8012368c924903320861d3473984071c3e0f0c1c584471c4e47dc709401380ae00246d180131c2e384c0608e25016a38b41fd805b1c5202e439840b58012368c14781fb016903060048da31c260284028800b07de0fb41f481951c5a38a4711816b00de40248219097158a1a9c90c80c11c1d02d60048da3249234da02dc0091b460fd417c4013818a0a9432e800d00ae014c7158dd90a8e38b4009805b1c4a384c0048da301421e5470f83d7082a13241c5405b818a003471580091b4602d4714818704d23862009c00d1c56151c7168549018a0a94127805700a600246d180131c4a492405a8e29030e04bc70c8e1d18920bd470791551c25004e1f683e91c52388c009805a825f003471580091b4602d490340c5801a015c0298e2b0012368c3a282ad1c5a16ec2ea8e252492031435787a3193e385c0558e150056137434686971fda12ec819840b1c460fcc71484f91c2503160048da30aaa385c90980aba32e344a048c00d00ae38840298e2b0012368c64a809101560ab42e887f1040e06fc70a40ab8012368c14d82732425024600680571c42014c71580091b46325464980911c4a02ac3a283f51c4640cc39a869709ba00ac39f8e14815738840048da300ae024471292490d5e1e8c64a8c931c5a327c70b80ab1c460fcc71481871c32326432f40b988a61eba055ce2100ae00246d180911c4a49243d186af1c5a327c70b800d1c56325464983a907fa02d42e8865e8123003402b80531c5600246d18c9507de17541f683e91c5a0ab47148e23012200ac70a82730de61632048c24f0baa016c70b80ab1c2a1e2c70c85930d3d016e02d868d0dd23fb405c86a70122383a05cc1e11892444202dc00900b6368a055c24f192a32840bf86dd20ba163437686f304da3862029ce2b0012368c0f58225043e385470b802b00a638b465086cb0d1a016e4258e1280a700246d1802b00160fbc1fd8e251c5249243d0921905c2014a02bc00d1c5600246d1800b1922015c70b80c503d6089470a802b00b6388429d853d0a6e064471683ef0b9a1e0c712824f249208fc05584dd1c521a343478fed0d9619d422881ad05920fd4711806f06ba456c1b1845d08c648641ec840905c217c405c833f035d016e09c805b0012368c0068e2b018a089470a802b03d6015c70b852b07ee0fc41fc8e291c4638b4147812f1c3e0d9c1d3806f249200246d184dd22be1a340ba8fed1c1e11c40c9846d060a3ac464e412f87fe3984363835909ba169c34686750765016e02b8e170306016c71281911c4200246d1805107ee0fc41fc8e291c4638b4037828f025d064600680571c2e031402d8e25054e00246d18e2b044a385401581eb047e137466a8e28830719740048da3001a38ac06282251c2a00ac0f580571c2e324402d8e252492060c157824f04f608d40c88e210a7614f429b823f1c5a13740558e2907ea1a343478e231fda19d4228806f06ba456c0d6836308ba118c16483d9081217c405c81af8b32129c1db41919c4a49240048da300560fe4716828f07e2388c03783f71c5200240c88da2830749240048da3044a385401581eb00a21734716828f0a7638841f883f71c4638a4037922b0d85031602b8e17001a38ac06285cd0baa38b4712828f0a7638840048da300a20fc41fb8e231c5201bc09740c5801a14ac2c38e2a815707c40bf802b09ba06bc035c4a90d29016e1f78e2d0a76339202bc52b001a38ac10f80570c9a389202bc52b001a38ac10f8afb1c32433c716806b1c4200246d181871c520fcc71185930012368c5768e15043e081c496400d8012368c006852b00ae016c70b8aed1c2a01ac710852f1c5a0fbc055406b8012060c6d1405ba4660032029d1d500561aea006c0091b46084c0068e2d00a6016c70b405380a6003471685630012368c0358e2123d6031471283e907da388c714835d13c61cd434b81cf1a2648420e7c0091b460d744f187350d2e) (ReplayFast.packedGroup 6 0xdd61ba835e8d1b194c3068433886610c40114689906621bc185889a86eb0dd489040cb8c0e032a340c489091a252233dc207109519e631b8f8e8ceb27ec19b888a8cd30ccc197886c8ccf30f426d8c1a8ccb37fc705416d8cca05940b68e6a8ccb330c734464d836e08f22ccc4e10b3118be2708a3a8b2f0f142cb45fb891a269a0bac16b02ea39b22ecc2f503d111f6215847c82b7056c0b184c70289170e05080991c791706265841307b916fe3058427085242743e545bd86fe3d4461744b18966255c258830487c717fc304855887bb0f8c67083dc85371074095829a8b6b169426e45b38c2244fa2d5c4010b91169e211805b09261264271836704b9007e26c82448037007c00d80f48b3715d459645998256106c3b791a0848b04ac1224595836206e401140a7814e0a5c37e817a8b1f02645af4579884626ea065c0cb19d915de6da8a208aab16b40d745538826177a23dc42b08f60b622a8d0bd09aa3d3223dc42b12fe1e3c23d454d8eba0b5229bc5ff0bee14da2a5cd57119d15264358545865e0cdc44245438ae22b6c19988a48a7b0cdc19989ea8187030c08645378c0a182c8a5453190fe14c44314533827a0b6a298c87f066627b2296c32f0d0513ee311841d09ae191c848846489db18648ac44e381be03ac011435d8c4e0d72192c565064909462c0825089bb18a47db44bd877a1eda25dc6210a8512e6303911a87af13241eb44b58b4232d2255c4cf215112a62ce875a894f063c8c5449989264712248c639230912060f78c8c88ef130c3e9447580d238ca239c423237511c67c48ab488df02f487a446d85863fd2235c59d1ad911a61b3837104a911865ce84db175511760248f78816705b405943b1878a13e41d890b50d55116e265850e87ab011c1b483d5071d11662fe8d14888f14442b38f52885b0dfc2468ece881713f425583ff075247f2204c4190fad101e14983ff0b911016288907f0aca363c61743e189b61b021efc4db067a41ba05cc4171aca02e20cdc1df03350f6630987da87af126418243c7899a2a5a1dbc0e702410ed624d87c4876704ac82543ab85722c221cfc6331ee10e76264913c86cb069c536436396ee246c504436186c2314c2d88c5486c316a42d68c5086bf05c48c3435d8a32318a0b4c16b02d21f72196c33900e63cf2194c6110c262e4a193c51d04990c962888d8122d2334217cc4cf04b90a7614e82f8863b072492342f9819a264c7b990190ca226944d1849f14ea269a14ec32511be0be44ba831d13020ad414e85630b0215fc4d789a91356144431783270e121a242f687e91ee626942d68cd10cd211742044327863a260419288df0afe26ac4d48581135e158c17c8975064e144415a829d132616b463382cd06520b9485943298c5e0bb42a0833b0d320d343d58c64864f0c744c0832511be15fc4d5862f135214442c089af0ac60b9c17485ad1aba45a42a0432585f225d48d3831d85f20c744c94323856e0cbc16a431d9efa25d418e84910932269c4c4832f134a136c314829d063f3e8c1a7431d819a268c6798f73134e29d44d242f99ee603b44d189a50832033414e829f090a2624876884f06661f6a14fd0d517c10a7630889a885370eb43b58596853346fc08b428f82a213fa146c4f51b010a267bf875101d202da13fc0090ab1073e2688162838f073c0e34269a11a2e62129c4190c462c02128c2a30bb109167c482418fc21c643b4909f065108fe19c8333132108a66fe83c71bf5087e50c8a0f06fe2842108c2111251012e0258712842333dc490420b8afe32aa102d03920d231ca101ccb309b907fe11c902283f3393478f8f1700ee381a05fc0bf1b3507de91c82fa83cb13b428683eb0901078631e81dd1e6e0c0423f86050bee18241d190ff00ca047a0edc4c901da0c1430584270852427416e41d7857a448485540878b3e455a021c043010d074631c81dd1f1604243058ae6839f07f465441c7995207ec0f78dd2835f10042e2419586ee0f020c9c59d1e7106466158c2c830f167c0dc8fd68307167c15285de83030e2466d4171a32a1d420a6c2bd01d20b7209cc109092a040c0ee81df0ea204e421683a308fd04e60978133809200fc08e412f804603748384103857a426a080c60f0f5903262d0827c818f132428740c587fe1432060cc0b09b6309205cc5fd0c160bfa05ac4250c3e224412a848506f63fba048c2b7066e069c19682391a62053416a405b8926201202bc3391ead014611c82b9067a0cc4193402f89123b4a012c33113d9004e2ff8a40801b008c7978387236d002e2d08c06801318242fd82fc800f2a845588cf517a10016245848d167d000e0028e2100060fdc00340038012368c028800d2462000c70b8281000a38841f88e2303ee2af437b800b1c4a0fe44c38e2c801700146724007a45638a2002c0031c2e00147128007001a0a040048da303ee48c465240078a760d82002c0031c2e00246d1800d03ee0012001c00d0012368c0018e2507d2388c0058e21041a001a005c0030271001e0018e25247601bc0018e25001a48c40048da3000e38ac1f78e2d050a002c33c915f0a5600ac5648e14801700246d181771c3a00bc8a3400786ba003491880091b460fbc716801313c5000e0069231052600246d18051000e38ac10885c3001605c471092151c5a)) (q (ReplayFast.packedGroup 6 0x1f5c54887410fc2254c547474194ca16cc43840d78fae00a442280d70b330ca45498ae317660eac45640d7908a444a014c02901ae12143a0811921c9035e3eb834500521a9c2c685990c363c3424a80d714122cd206bcd730ede2cb45928f47104d02563d18a8a8053278c3eb8329005212144e787410162440c04a8a42816313340ae8fb5023502564f69102805316643eb8345065200a45318f0c805307ac0a387d7068a0b1c2c1852b14f21d0472f823d0486086c11382251da237cc77c828114ce00a405187931d26025405880d694f316643eb832914c7273c24a8a091526290e5d98e571779282653989ed8c4a2c946748b2a939f47743b748e395062a4412d8a808b331f5c4f6858d0d4e273c42288e310d6447c2cc8a9291c727b42c686a711c6273e3eb8345139e3c346a280e50231273e07289ce93db278c5318a0913da21143eb834514863c32531c9ed108a1f5c2b18a4311c516665cd8ae3176616645d44a438652447c5d98da7175128e65438da7150921ae435889e91c721144714a0993da121442289e311c70ca434187c111c62cd2502c4cb190127b63eb834501ca43b459689ed1a8a128409082270f423c324f6ca410582039426689eb828a05724f1c7a116591f5e3eb8a72823313343cd815d1fba3ed408c49cf894213343cd815d1fba273a3ebc33d1575101e20387d713c9273e7da811693130dec06688088adf15bc5df43ad8612287a137c30b125203b413743038c22113432c80ed11222ca45568b27198a2024591837b06060eb459847ff81da1ffa4c3c0ed1efd25560c08022908b211455d4949911244fc55d491ba2662cd20d0c1a103462862114c22919920f141e58dae8e87059c016874291d323a447548c789a20c1415d8427118d101e197833513110f9e20383e691d3069c46f40f181e20032471d1a50c8d233e8148a16918f0e3c445c04702c521de43b8a20910b2edc2458ba28edf1dbc55d47cb8f962b8a43fc607226921de0d389b0896713441da80e709361424259815c90df15d42b3892a8fb70ca45d08a19114a33f420c83370fb521ae45684891141218e19b8f749097222419c8992908b0ccc444444786fe111a415c62308320ae428f90ca84b715c412d482796462cd487287a1085a2caa412c5e7185d207e2d086f2885b0dfc21685e10bc63034291481b9f7a354a40cc6170325116e209845a901f1d3453244af88363e0c457876706f612bc1d484a88faf0cc419789748fa70cbc6db47cf9efa413c7bf47cb95b615c457047b99302277c0d38cb9230610ec19147b793023d1c43847af8b42020c13d47ad8d0a454c2e347a5867643c23d1ca910ae22a4a3d0cb330ae22cd23cfc30914211e568208b908f171a9c3c1c2a106a51dee00e905e8edf0cc44c9476b9736431c5e24769898214223aec46319ad1d6e6178d8f1da51d3e1bf8b248e9b0c244f247498b3a3d623a3c38705f1038607780e08e8b077c8664741966a29cc18480e513f108a61148dac8e7f1594633438386ae0e0a39dc75121811cd620c833307b11cce07987cb0c160c12398c20703f63ada396c33307651cae31490808e4b1dfc536471f898620aa0f9c58503e5032604180c88a3f147c457470981e644348db47018c263cca37ec39f0b0d1bbe2cf87f08d9314442b2852289f718446c142999fe625ec19c886484df273c11e82c1213a1b24249849b04de08f40ce89cf0c1619347bf84ab053213ec7c686ef0c1e1bf42b888a5170626a4693832c8dfb152c199860f15222eec5d386f78c620f7a377cf7f0d9212744e7860b0956193414c826f0dda1bdc30886c9092612745498ba90c621bba37bc6c9093a2f1227dc6c9092612747bf84fb154a2f14364849d09263dfc5498ba90c2209bc32686c9093a273c30584ab05321bb4377c6c9093a126c13783df17791bb6198833310ad13ee36484931efe469432689cf0c1612ac14c86c9090a09bc27d8f868dd324c45e5856917891b9618c81168dc70d8478846db9d9607ec6f746d181da08f44e786c905820d4c18c8f7f0926043408b46c981da08f458581208d8f2e0c2008bc289f70cc4199884e84df2a6c4e785ff1f1e2b8c076823d0db6273c3688ad90d8e09bc56d85710d9109be30580ed04aa130c56b81bb0582182c1378493090a2b5401186230c8e1f043b486090c1613ec796839507520de236dc0ed139e17fc7c78f7f0da62b8a36bcad108022b82368c9cf0bfe3e3c57180ed1efe1b4432686d391fe0c2c53246d195b6273c2ff8f8f15c603b411e804d139e0dec0ce82c10c161b1c01184ab0da2262414c8877067219147b246d181da08f436389cf0c1601340e0819d0956262414c88770672460c364cf8d15c10a660768f7f09a23d840ae816311260a62363c2bf139d171626882ba8b2f165c2e246c38aea444a360cd290bad1afe47191d2829305245ba46bd8cba058a35dc6b50aee15c435cc30915211ad650c86b186122a2a0a7d005189a369462a41499c6e053c0a48e2e8c5f28e43178a428d5f042408d44358982132421a46ab8c3235146cb46a9a39223a2353c6a721a233e45e146a797a233e42b989308bf717ec4d84219843242da019c3cb00660d5c36d872507091a86308861317f901be036806900de390a34fcf2f04a91a5e8268d768d2b18ec17fc2bd05fd) (q (ReplayFast.packedGroup 6 0x183c0aa8b1883b7126c0ed42ed8c1e2f5a16ec59d0aa50916264824484df123c2bc4245891e142200fc333003d08167d4889e82ab048c3078889164a04ac594882b204a2c9a093d0c1024d04de1989144824f246c52082b30fae183c539830b1576244c8ee899303322cc208cc79b1996064c8de405788c213642708b9e809b16742af4029805201345e28a9315c6184402b88ad06662f5c5d980d781ae3e0a02bc029009a2b8c02b84d115260cf40738f6115362ea40ae8bbd130a048c3f087192179035e19e8f31210a3ddc26a91a1024633ba02bc32f166a1b44510404d809a1aec02b4095898610941ce849b0962143c1f482da80af046402680570c1e00a404a880f0d6a035c312833d0612287c42d8bd7142a130c093911320de121446784d508f5049e212849b073a26ec26a837b040a287206bc80f0d6a183c548887101ae0cec0938a89222616cc3ea84850fc219fc09b8a87121a0dec6398a8e826f136480f8a8e824f2a44264849b0a1e0d2c1ff82931161035e4ef830d056e2a4430f88711002183c889848501ae033454d8a890b6641bc22787a90fc2137c27b84f50cc619c42e4866b02a60b5414281368233013435d8029009a02544078127067a0c247b08a9b1426285c4678118824f23cc7b08a9b150a2a24794811989b61f7204ac91b009b00a436889e300521b4408c804d012a015c0148127165a2ccc076848502aa22241818b2a82ab18642648d03057617f4301860b08520c2c16e891303660daa093c1190c4a0134092c6470f82183c4a44119809a025402b802915161b443d187d72226121407680d790e2183c4488a87048a136451c8bd31511013601480d7009a1b443d0404d823200a407984d100ae013481041198052015c06b87a3222603cc268848522f20c1440285bf02323ca206bc0d71515025601486d11575015e02b80950fa62aa44f2409580ae2114368802880af02540148057080e049c1978a19143e15dc092848501ce03f2092c33d0249049e02b874d012903f64638083039d015e01484d1012a03cc06b80fd00ae013624287330b8a231c18281cf009a16fc041877280af015c3688b3280af0cf4079857118e21f746b187c10f7e1e04798812700ae2eba093d13b09c22ee43dd8ba481fb00a404a80d701e61f2c093848518e203f43e08ad70f02015e21291b706f6015a093c0f309a20c142df86d281fb03f436887d681fb31c43df8f310fba44ec2708ad90f762b5206bc26f165902560148a65065e29cc36889de80af21f42944029805202545e88ae314420cbc549832900ad02560148155012a049c01483290d6a0bb41e38095065200a409386b505da0eb41948029024e025406b86b505da10ac07e9112885700a4093809501ae1ad419482ed0c3e273a176ca9113be1e8c186844f089623ec338859112361e0c3dc41558f3e2a0a06bc02905da055406b83c7861215da06bc029024e0bb4889830901ad0bb60aa81270f460f1c889415580521ad2093c029012a1f4c1978a19143e277c2bb833d01ae04966b18a1c81af12141d589f2812b203c014c32902aa00a45e88a9315c6015e19e862b1f063cc406b402982aa00a42158125000e1f2c8e7861f024e15c402b8d8b090a12245d38639204a13a43c7847c80af04948e7842b005205543e5861f024e35642b880950d4e0ca44f1882b174e0cf47c1906f210a135485e812312fe477c26283a90f0609a45c48057135d049e04a833d178611c43f08953029d0496215815500520ca4889878b024a2a0c44f8b9922e216a45cb4125805210ac0aa91130f16121419484890f2603f46c58775174d03f6345833d05721224246861f094642f48dc81230f5a38ec8b88125024e41bc38385ad0616139c3b89017212e03f466682ec8f5b21ac81288a28f2712148818a850eeb13043ba478b890a2b4c88c848909822b543bac4e908f511c671d8b92885705540148329098e1dd4215809501ca05740918b1888571dd401484c702aa194c30d878b090a0f1c3db88e3067a35140728a410856058c0ae823d024217fc1608123229208647ee91bf217a089c1de867309220b643f484d508e11e2e0aa91128eeb05540148ad30f9627b48108a6482ab05543ba8ae3066622b23bac155104e05542cc80290f160ccc44f88ab0f261214435848d0eea228a3c9c33d1ac622a23c5c79310891d062d487ac82ab00a40aa8ae306622cd44d888e30f161d02471c48501ca08f447181208f6f12141d54741866226c4549833d0c562f445e28b9b096a431c5e7883d0fc2254a0aac1550d4e1f2c4f183310f06437c4d441558052131c3a083310f6e12141d580e5047a058c0ae815511c617ee2fd89a291c7477485b47b794121edc5418b99067a358c5cb47b78c3e0cc4329861b10361edc47189af1e8e2e22471c33d18e21f0441e83310ca6186c6b18f431e8e26b23dbc1470ca61edc4714a0997862a2c19e8d6317811d06569874113db1214244911915aa1dd6274877507d214323a0cae10e821f5c6b18ade939f0cf47c18f31210a254c8d08baf025622a2014d0c10051031614984d5018a22c2413c7cb0a860ccc455479395c21d068b28ade8b3329941998870878f121488183ab878e294a06bc953179d00a64f180290fae21142cc832901ae2cb4321874115762ca41d588888e83) (ReplayFast.packedGroup 6 0x1f7c2ad85571fd6015c17a86070a36138c05e84d101bd02f6276906c808f002427380f70ac6060c2bb85b70bae19742ce835f008e142c26a84dd09d60bd40638c6d028a005c05e8d4e818f158c0c184ed233d011e27385770012158c2db85d70b3a1974023818301ee18fc0638c6d020e0fc41fb83a50942065417a8fb509720b62083c63b0ab6155c17a8607032a43a425084ef028a005c05e8067020d065608d811f01c6019a063c0f70012139c2bb85b706be158c2eb865d0676060c276906d09aa031c1f883a50eda0b7c02b40c789ce15dc02380090ac616dc2eb859d067603dc0c1835f09da41b426a865d0c76156c2ab83fd05ea13dc0ca80c7024645f21afc563030605c43a880b706bd031e06384ed853215d4237c551066a0cbc46d40c78c1e3e0c836908509aa0ff41d480c709b61afc23786f1061a241a237ca1d146229247ad8a24818f031c378830d1209031e50e8a3d145e288c3278976808f011c24d80c681bf045c7cb8254808f18642b1800909ce03dc31d85770b6e29742ee85d709da011c07580df19da15643a2855705de0dcc27140478cba1b4402d85790d7a05747ee846f0ea6011c38f81448af315e42ccc4250e3e157c8cd83f30a6515e62b18183080e015c8cf4577869e139a2b5cffd1771157e38f91a319dd154e21284c30a6602f416d455191ce0cc446c454f8c32194c212860c86bf18ec2b1835f0ab1153649d848b12790d7e28e835e8a9718ec898435f8a360d7a1c3c4cf0a960c1412e838709c5152e26784271e5e138c1c482ba8a871474303851b09c60c12290cba109122e4a28fc92309122482284ca950235139e07b84e68a0b197428285d689ef181c2a7848288e71674683447188e611c2273c59b12250f8e2eb865d0a1d03de07b83e288e30e3c2bc43e3801211c41f1856309ce07742ad841107ee1b02273c5b7001111c62b182a71d023a1401f81dd0c760b1423844dd87ee156a1f1c3e3076627e21f1c2c707c60cec5958b2709b6368483640f181ce03c2258c42509cd11f6032822e88e333b48c443e383ba18ec2b182fd23c20fe41f143b383ba18ec04a40098c7e001c31f86a7001203de0ee856321360e9468b40098c7e001c31f80090d4d025615e9130801302542b88ba7001203dc0a381dd0c7602542b8863f0c1e158c16287cb076612c45d88465883a138439640f7801202542b8863f174e35641d584851f0a15dc00480950c3e18fc30784b30f96473c19782b708e1002623e80950ae2187c5dd863f0d4e07745d3860f0ac600245cc84650a96261c2bb833701ee1f2a232c56317762e9c0ee8009173221fc31d82c509a2039c7f88163008e09fe676913481ef136c31d913f20de1f8419d827f09b9002620c84db091618ec232860900120c0419d80f72381119630f863b225a15641ca85a508ca1d9466044718832147a04ac63f000e0254238863f0d4e13d624a81d08963130425c853287670fc41fa855a812b2f0c23e8ba10c7e1a9c258863f0c1e22943e58543012a2eb420e84e107650256258847103ba158c32984b9012a05348e784890fb5053631d81dd058a186c0a681d6858b0b1489c44b1896211f226fc3a1225912c6258863f0d4d12c65968471069e0d4c150833b1f0a0774307856309be101c2588da7175912c626684b9095f13ac16c83e910e511c65da8bc308e23e14257427f8b4a09fa257c63f0d4e15ac238863f095e122c25884df89be2e82257c63f000e18fc26f86410f962e8450c832f095d139e30c86531fb61b7a257c4db0c1e12ba26fc1dd0c76158c084918d01c6019408b44b197ee3d8460b44af8d064582238c63f0d4e229423e81dd1786190431f860f176a2f042a187cb08e21a0c5d087e10f4a254a23ec63f000d11ee0ce80cd064511c632086450c1e136c89f916088c31064069854d087d05360dd814c88570af47bf86ad17c10f1e539830b12250eb6444833713f10e7683e89f886d7106419c83d8865b197412e43038612440a176c8a7067226aa15cc79516f5090645383371435076e199833d22761364095824082ab41445e74127a182035e0148b34810f3e3449440298052035c043812705720d3c19d830b0c1e3e343de88df033224b2093cf8d0da5021e06b812700522a2c532887102aa2a240ed86d113be0c3447d82a7056e0bb45438425010e130c4c08fe10a262a3a176cf49003d076e438859914ca2a0c88181db13be034c30791130faa22cc7b685210645076e54488710b3229941768a8703b60cec7d786c311f5076e3298a890c1e076c32e84c5150210b42b185751c7623ec5ee83ef1015076e3f886ef151e16740ed898085db23cc00f4155824e21c42cc8a65151600a406b8155073a13548cf41558c1e2a0c0aa84850f7a3e344c0835308b623ec1498a8103460cb20aac303069e0cec3078155150e194c26082ec8607183c4ef82b701a61ef44c081a70e050bb630d86ef0326260454781db950206642f58fd082ab183c20d812b1fa212bc54040d7824e183c3eb884512362cb40aa8a7315762224595801f1652035c4448abb1656007c59488450c1e2c94872882b164e076c59184c50c1e3e0c83690850aa1076e307837f1fa2112c4598591019a21f46374155965a246c093884514e60c2c55d88891226076c0aa8485223e0bb43ba8b2882ab)))) (q (q (ReplayFast.packedGroup 6 0x14e43468353069e2bb40619063019a0dac68682e106c216e477b8eed1c1a07ec36c436b82861a9c306848506d6121407f8a0517a22e6c5e58bc50b7a2e2a346c353028618345858d450942381c1638aed0d1a3ba417081fb20c61cca29cc3530c1a050c353899d06221a3468682ad090a03fc0ce861b10550c4635380ff058e0b847bf81710c760c4406e84a50d261ec41a78855023e20cc29c87450b86156a42ac0ff057a186c0b8863b1efe06742428111060202dc415c273140a197c2608b9b178a2ecc66c8b8a8f6335142508e4d0e72381a306c60d0e571d440a181268d1b1284686460d90de050c2c6436b975222b45cd836b1361170e15e861b0b270dcc011439b8b261a320a1c85b0736050c11d85ff17c2090c0668cab18ae346c3e7834f0676170c306468d90aa07f443e460d8b7235f444a8e0d03fa37aa2e1c33b019a170a2c9c21303f61b6c77685931dbd170e2dc8d7d112a084c29dc1fb1dd90e6e5858862806737346ea8da91b8e373c6e5853b0065052e10381fb1d3638fc75a8eb31d0e052c03b41438e76050c1a74375977620ac455414386a6227c3198f710ac6216c06182d70222050c2a390788287030c19d819d0e560b5c4ce8293055a06d43e780c301d2037406686331ee21214295861b058e008c676868d06aa0e842788df10692072417083110e1a12947f686930736050c38983750c1a0ff420b83ff0f621b9c10a87390b86438472547b18f021d545b8843f17f61ec45f940c38486030c08b472b925e248c3958928913f216c2c34895a20a248a441cded1c12164c701487da3c6378242dc85b19564302437c22506a505ee050817a90d704d41a64863853e045411e485b86a6089439d48559c0a37bc2c98e0c90a318241bc484f95ea08e44da483387f60fbc28647e9847226e23e7c35319e6127c14f83191a191ec63d885c90f521e043aa8b710f9e1fa2415cae11522076c5d847b18f621722413c6d107b2300a412cba5172e121c5dc480f974a2e5c45e8bb88b7b159428885bc901b362c5cc43b581ce0ed2405ca0119da43fa402c6210c462d4a3f4c4db17d91f2e31187ca8fb71e4c32347cb89163e1a3ddc4891f0d1e4e3e187928f73148c2f384408f4703343d142d3904a0b4a0b5c401035e140469a85c9050a05ac7ef47b78912206a3cdc37b0f351eb6249842305f1146628c85b120c11e96509848914211aee35d8a2f091628c23d1c37b0e3d1e860a88500876b13340b1807d0caa0ed424d879f98ea17123cdc19d07cd1e5659b8fbd167d1d26212910719dd1bbe32984c10ddd1ba62d4919287cf0f9c06443af8c2a0eba1dbc49b076d10b6246842c817b02f437440ab854a02aa008c0a100211d1628e87448d43104c3a4467b805619ea128c59f04a10bc630786a081870bc406144ab884e12aa169c61505a518e630a8c5c827318e409c412f825e070a3c9c6110fa9027e31e918c80d301a404f41d78c36075a055c22501551dc660a92008e07028c87746ad8c2a3eca1f2c7af21b20f9217ec5790d5a1dc4014863b057a07743ec87511f0a0bf40ce878b0e060cec7c686630c3e42023c5c78b06720cc4441478b931e0ccc42a477596ce2d1c5348b548d5b1ab43ec80288ee709343d746ad8d5a3e343b8475980fe013a356c2c703d615e43ac802905c218ec15e81dd21360c043b887511efe1b44123811106a608943998751033a1ab23b8c3b300511ab62bc86ad0edb41447a2405180a22a7a3acc0290c760af40ee82fd0676426c1d987510da206743ac87658af245947a247598af2183c8c18f870bca188c57f89bf033230623a9c0ed221a45023a6c3db0f351cce77a86d91dd11c662d487a90fc245cc2e346d3a1f61b4a383c99b140d1c0e381888106722632381c3310666214236fcacd14151b4e8c3801d2191014660089b700a22bda361c1bb15711b0606991ec8d7712342448a3a8d6b2584245894e8d5b2fec2448c1a8d17281c19b88948177048405d811e830f01f40c34681988e38c48f48e828183030426c8c128bd717ac41941cf8efa255c12140ef8b8a415c0e740e181de06ec0d980e081df2f8411e80ef21f516fe2df89ef066225ea070d0fb01c2090a274c995157e01445a3424589d20912331c9af067222aa2a9c5531121116e24d845a8c9f0c2447d4641892a0eaa312c863109e0cd442d45eb86722372230c33708c1177626087f08233186c52080e521da181408c45d798622c5a2dfc32f066a26322d9cced0ab1166e1868a188af30024014c63f005115de8df8162885f01140248162821710bc08541f783ee045a2bacf2f09d915be08784588aa323c4197890a8a9b0c3452c44f78d021532277c261012e1d6214dc519053513b6271914089cf13241fd8d32800b00145a784891681042e31e810a87d711cc2ce85c10b4a31e21e8c3371ac1011e20c84db214622f406683d08013011c0048b2c86bf0d1c40640478ace011c0048b2e85bf130432f42d98c3e2c6a063c017011100260638f8d0011060e7f38c22820f187c30780f780ae41ba063c047017b21bc2b78928808f00240238411008e0fbc05e85630c76011c07b863f0aee0fac2ad855705ea181c28483ed21d102f600484e7008e02f42e78352817b0024273856322a203dc023857706761b4430c863b07d229741f683eb08ee) (ReplayFast.packedGroup 6 0x30c1a7401185ae037402480cd033a01e4025861b0f7a0d4c1a7824705260044328811f1a1a0bd401680691a8a20cc3288d4507c615741f4839b076101a632882c7017a0532016c2f705ea16dc2ac86010ab61d142c9401180960d4c4ce87bd048e0374066819d022200b43e7879900d201bc2d283f90b9604fc23a83f50c36012c03687cf05261ef403c80310b821fc428184c1076200442bc8ae317962f3c5d488ad17160a6c5d9406f8c36012c1a9802d00f21ef43cc806d00d21f3c2428247019a141428580bd07e60d241cd878b22262f3a036c5d315960fa40184069809601e43de8353005a1e6430d80690b6e156c28283f70a1501a62e985cf1596156c1f88030805b0444025834f06760d4c4ce87bd048e012406680790942315c5768895101e026c01683f907f60fd40378011042607f46e18ddf1b72378c3ae8de6802302640fd8ee51db63bac7538e7508c60042016c4df038200841d3802d042607f46e18ddf1bba37ac6d58db91bae378c1ab852f0516059c034402d87360fcc36d806d013207ec7728eeb1d4e13e40ba802c8137173c1f4839a813337a46f78dc51b6636ec332828701360ba443a4079809601e4047cb0b047a00f47c6806680f3012c7c6808f0ea201e4093408f86a6023c7bf824305820c5a047c1cf00960a9402484df05ae03740668247015617542e68293033a01e430d812b02220d3c686833b05ee023c1f8803106e60fdc22e83b10a1a3d7c6a2880f0946220c0fd8310811f012c152812b022234341a782f70092137c06e80cd048e02ac4ce85d50b9a0a4c0ce80790b76186c0bd84f30a1e14343508f4b07620fcc0b6843506aa023c0fd822917162e1c5bd8b7d0912220a047c08f013221f42ae8de4811f023c0c281651d423a7c7548ea30e963a720c2ce8d1d163a44744874b1d1d05ee15280ab0b9a186c6a2818502da181c2b0416d80920632095c04b054a012426f80cd048e02ac4ce85d50b9a1744149819d00f216ec08f836b09420fc427986a100621fc41d884c102da07ec1148b8713422b4444e8b7f047204ac6df416d82da05ec04cc02d1d423a7c7548e391d463a741ac80990e950dae02582a50092137c055899d0ba201e408f84a10d420dac1e086530bb90f0685283c0876324b446f8923124223fc49884ef23d90dae0258079023e12842ea85cd0ba200c43f8850307f90d264918921224624c20bdc87d04522e1a016c0a102f61b34847873921ce00b4720413f823e04fc25043119bca3b647528ee11dba0ec4773413f9fb204fc3f840798e7601e47be8d0c85fb0bf417482e51ced0bf65378ed084a747c41b540798c9201e41a490c080f31ef4025c14304a61f3c025834f018603343c18079029e15743c5831084a7094c0258079104a106c28d875117c208f411782bf019a07a417e88d51842300c39a8b1e8a3701e4412841b0942012c129814f024e06dc36181eb058e0b8418784a50d26021429c441b84a601e420d42538e7621bc025c04b04a50c468898c21180610644134253855a0d4a0a6c14d1c0d012e129804b0ea23432025c04b04a6146c03c814f0b1a0c442aecf45179d0c462dc8d671e49012e129851b037a06d4686852b04a601e40a7858d02420b5c05d80ff0c3618ec2e1804b0aba3d141a9899d062115767038ead1e32430c78b451b8dfa194226fd0a507210dae02b8c4484a7121403c836b0af20d3c06180cd174a094c5cb441b847617fc12180cd069e0cec407436b80f22f3c5d28b97093e2ee42428a7515be011c066833d1efe2a3a1a4cf7f057a465c0888300862f0434372407980f2050e585873a80f3050c03c81618ea200a20a6c2e1048e0bd477481fb0e6503ee0518281052e1bec84790970d4901e60a1814d033a15e430782c700f20bf40d981b702c2047c18b80fb0a422dc43b2867f0cc61f5207dce0701f63ab218bc2310bb20d2a07dc1eb133a085c726906301f61ccc74b82e11125058603c814305fa05820c5cacb081a168a0b0c34f0676121418b40798286058408f812101760334024807906a60d3c68682f505ee20cc156834f067634341a98579029a03fc0da8a0504e6170c3f8855b09820c5c2908765171e2e64134841b20b501e60b08121009202ec08f8143029a15e431f82c71a8a381c03c818b016e3bd477481fb0db20b840864079828615e40a6863f1a8a381c08f82c7036a01e477e8d0d041a0b848ce824d0e6501e612781430af2053431f8d451c0e2674726807907160f0c58240799a8a393470387b11e2e1a3c83a80790d463c7c1e1841482c3050c242857902c10c5e2bc8d7d1f3505860ce861f22ca42545e1414d8c7e160c17e858c82871cac30681430c360dac0f581bb036606dc26f8353069e021418c821701860b5c06e814d1a1a047c17b88330f1e058400383611d5e393c70680fb1d3105860118f990a3615720a6c34f018613cc16381eb062e19dc366860d028604440a6800706c216e47578e7f1c1a02840b0414d869e030c06e835302861834011851b06920fc41b88031029a049a1a4d12d0691137e58584de8abb164c2ae44df828612841b5860d023e137c118919d1a19137e0a184a11a8a0b1c1b581eb062e1294349860d133a085c29c80070376128436980bb19da137c68645399c0e163c726436b82861a9c30682c71616)) (q (ReplayFast.packedGroup 6 0x127472c402b81ee14a2007c02b001e046402640518112058a026c02b01c2003c015861b009a10c40e0805100de193412185a3077a1d340ba406f81ca00aa028c05107ee40c2026c04d001e00ac072849f0161013615285b9002200a41a28a7f0119004e1988ace801f00ac07080110056003c00980d6801f0134015800f054a0a6c0088345005202344038a408087300c3f48af8801f004459680110536003c015802100860a942b1876f00de06740b3406fa1da00aa021c1b70ee5003e152800f06ce00ac384801100a20dc4010804d0536477420a83450496010c036876f027e113c7818f0b165a131c16d8673025e01bc09191a10dad003e0158011068a029400780f30c36023a079c0a5005605d4520408f811e0e2c079864d218905d63058850827f0d1420a806d027e3c2c7818eef164a2cb47a183c52366268209fc7d7027d029601591dd009a0ddc0f880a500560da438483a900220a6c09fc3450ede01b45928b2d18f63d0c781412b80ae40ec83740a58afe35fa026c3f9009901461b780e0809b00441a2802b00a20fd4007804d014902de22588b3115e164463740a583e234942dc401380263daa028c1f107ea00ac3618a410c16182415f82c110b20e2c1bc802280871844095402b80a206dc0f8829f00a2450c2ff81f11ed6010c2dc86c300560afc0db8175045200441a2849723e202da021c6c300a200ac36983550c9a450c15f81b703e205d4114917700220334304860b068a14ac2bf831b201a0ee408a91f1074247ac1bc83ef06f61f5c4078845165a015c8338df51e0a3c240528a70805701440db81f1053e004402881b722ee193406691430bfe07c47b581750d8634943eb82c1057e182c1a281eb090a0454088804300560d543694043822a0b5c2b1811107e207a4021822b052604fc126865d04f504fe24b83450a660ca4129813e805716e420a806d108a3afc6fc8f0b1e0e39ec01582b90406117c1ec4175893e0a7a046c583000e1b8a028c051011a07c424f8e58826b1f546d8826e811b01443a98011011a04d424f829f0ca20674123856310960d140ba8a7b0256212c22585f1177e2f0456d89a903fe2f0a0bac7d702cf41440b34135802200a442582f10269053e8288f651e862e5a09ac36114fe3e0c7988ab7050d03de54e814e811b023418d81f0811b0044028849f01ad0146008884b068a085c0f88051011a160472c8f6b0b3a32c424285f90bfe1874379824317c21314066824701ee29ec09587d50eae2d0c1ec8b61181103de42586110fae03da046c217002207c4425808d063604d40f886c300220144046831b0b72212c1a2861108961a143eb806d02ea06740b390e320a105d66ba861b047a2f8414e8ebf01ba182c2ff82bf02ea065c11b83751dde158c807408d842e07c40088d251096023409aca7b06522efc3888bc08257184c6a4884f17f102360f8801100a234942dc8497068a02340d981bb045213c405bc7d700ae01b4787408d83e200444258611089e19cc3ea8757042e014424b8485047a2f8406680dd01d20afc0ba808d07b22d8488e408d89d229da028c1f1042e0044425834500a2067462f8247011a396418d84150b721f5c0c680b702562d0c09a840100da3c2a0c6c5b90716184422585f100da059c7248f0321a641441e482690aca2e12046c1f1042e00444258497031a3dac30e808d06522e845da8a8b07be2b6a046c61103e206347b585ff0486033424b8051033a085c008884b0faa19fc3eb808d101d0636028819d042e00441528b2d10961f5c30887d502ce19fc046c513031901460f88011068a186c11e8be101d2182c30285ff011a065c7b5805106361f5c2dc806d053a3afc77782591c9101460f88be10bfe3dac00882bf056608f406682171096121424b8115054a1f5c16b8563101e01b414e80510652066456d40518c221f5422787570ce6095c02842d783d208ba152cd2503e10146028826908850a6e00887d6850f00a45b9426f98062fa46bc8c20847f15c42164229897a461a112cb03224e270a10bc0ed048617fc7c781f18022035a0e7c3391135070632982de835b14440c2418d965a2c8c3a78526830b1844832417b9fa60f620bac4bd004505c61bf8c0482db0efc3c84143981e3c9a008c1430021059e5e08bc722ce2f3209acae915322f7c61889b2825f42245c8412b95562c3461d8717139502de4e88aaf17f6175c6254031891e09bc1b38470802300447b9812b025e004401887bd026a18145f08243009202da018c12f00f204ac097860517c221ac3008217006208941f880ff225a001a09ac2a7026a3eba03cc58d00f104be0088f73024e1d440b381b50fb200440b8910b057a186c700812e82cf004409381710ea202dc09380110ea2040c10b8352816f02dc081414d8dda08fc44340c38186081c0fd8eb4827f2a444388a6500de0ccc458406f952201bc540412b824e3dcc00840ab8156120a061cdcf03de378a055c11108f101e635380fe805b01e465d401180222c54016401181ca004204dc4db124d02665e88b8b08022ef2047c4d109a60e2a016c01101ca00b203cc14903e21a02008c6d1002101be2008a8880db35f46b3406b9c1607ec775406980d606b2025c1ef1bcd0046025808f00f200443a88be10bfe08ec0934011809600b47c68010805b) (q (ReplayFast.packedGroup 6 0x54e2d690111aba36048b5810080af003c31281b702a6122c14f848502d60314307802905721f5433f81a7197206141bd85e7121a2bac4508b9d00ae1cb456a41538c1e1f5433f82d2814f183c34187a9089a192c7c18f310b5a404427d83771aba360408083cb014e054a169c0c5053e228c0db848502d6269c3078cb906f624340148bab15d62b642328b9e853f041c0db816b001e189410f80c50c1e1a0c3d48285801e287c81588cf0052404424c83a51435041e3de800f0c4a0a140db829f0916041c0b58fbb05732bac4d2429f818a269c083c60f018a112c2c8844f0ce206dc242816b050a0a9c0d38cb9030a0dec2f4890d05aa0334404834d0676041a142c21f036e003c062816b143a419c1bd8485001e233c142842306590a1630f800f0c1e3ebc8ab833b1c8a285210fc0c5001e285a0dbc579078a031410f832f066e228c7c68879066e0cd41978c710f9219843e386850f8219f40f581b7079e14042d581af0fd605a41428fc8843f31c43e0800f0c1e0dc47c68c710f8e1a143e0800f069107860d3917e82d705ac0f0820500121ac2102c00f143107860b580c50c7e35540b581e106ce444a0f0c16b060603140078a4914aa289c4328a3318e2444c10f829e82d715e419180c502d60814062816b0646183c225844d0612195c16986850b220314181816b06460dcc242863f101a351488182b9021240440f08b9486e712341bf8c2f1146179c8f742d396f612345c0416b864603141819113065e0cdc4518c7110f21f2433087c70d0a1f0416988b90fde1fb40b543238606003c6da8372860715e41e0830306ce031431f83031aaa0f12181c0c50af20f041e48303040b0cdc1024303818a15e418183b322321ef431f860f0bf6113c22581a70ce216447b28a6d23620c8a181c0c50c7e0c0a1e4c0c50af20f041e2832f066e228c43d842d10f10f162bc91128783003c50c8373818a003c31f89f3053731c430787c106e60a6a0dbc00f0a91031654d80c5005200243a882db07820c341b783c5129606dc49f43c5818a00a43a883c1061a0dbc16d80090c7e0844833855d22250f0616d8009043a27bc51e88651466187c19987ba843b0a1c16d8009078106de30f87ba818b00a47c6821d15361e0c3a886250012183c30f834f06763e1c24281b706a6031483643c18f4a0efe3c98c70857f360422b8cd0843b1d4431e8495057e46441a9803d043a2a6c16280f4877b12541dcc2bf2322042c03280f487670a9c2be8e8487630d9c6a14245893609144868f971a190ea60f7821087430adc2304025a22e00921cdc4c30e910e4e007910a833714740cd4379884e1d1a1bbc5670c7102d626180b486eb185c35541598c520f820abc65d06e9032e2f9860904f6197c03e815702b2032a1bac27502be31f40b143738c1e1f041b8842d0a621e4a1abc35714550dc642e913f13cd0dbe19b832f10610dae1bd869e86d3133425742d38f020b4a1b3c337065e22021acc94d2246250a0f9cafb03e50d263c08a1d18e6144c3cb8349143d0d5e527842d146d0d262d4859685a70dfc16941778ca6109487f40a782ee029a194c0e311150c5e1d68f8686232264505411d8212125408e4305a1e21c2c0f142f79cce0b4476442f181ce03ba152c42509860a92175cffd12bd0ba62689014818f031c63f42df899a31aa16dc109057e125454a42d9824247d408b419b8586066a16bc3ed07f6176a160c1150aed0106084811d2386010487e42bf892a1aba159c60f05b10a963b882ea84cb28dc517904914610096012897880a30144132429f8f9219843e08755091a1e846b5429d8a7a218214dc85f227e27a2143c7d313c9098e8158a1684b3287419b8fff1439029e14180a680a30804131404582c60114028418d831a247212bc30102223dfa129c62318b5075e21981d6848f13e4458423f892620220c6c18d16f108a6250858b1df9080e48789031212241c11f890080df25a4037893683772c445778b17085a2bda0d9c841107e20e42168836831b0a544cf417b95e6096c57241678346061207bc42117cd02c61bf8b5a80df25144a7844712d9003e03780110766003a042c89b06662b3a037c06f001e06346558085048e01be12b800f0382080c0588011001e1f6442580f704a606340668167036606ec178806f1a8a1f547c187570ece08a412c817b050d01be2ce806e82f705ec13740b181ee004400787d901610a1e45d88bf14d22322137cbef17e22ab45fa425995f22c0c5348b1284a7094c12bcf85001d094e00782570c6e0634129816684af03dc00787d90022080c3b582f102ce067442581f11789094e83d82478c6e0af418081111ef9085e30886ce840703b40c6417182e22faa0ffcc1f17fe121c62040039c6a394c00141f19ec607a62938a9d0a223142058cb7916da02c45b941cf93b6419c4e941978a22029207bc0f70fb2003a042c21b0ea101be265808500dd03de0078987001e07040078f850022003c0048167033a212c0cb80f6838300441af41b7973212245d341978eda14820c6cf7f001d05d631f8d4482cf1d44007413f8bc2061208cc5110a8103de008884b001e03ce004911281c30e4c2a940d7839e267a058cb771e6a267a052c37f1b2230ba047c46516c5023625c83048027004c4cf406f88263d646e483dc809b) (ReplayFast.packedGroup 6 0x5ac16685310a920a7401a82050c5e2f8c311841904a60ecc3ee8403015e05cc0a88fce82d70d2488982cd053a448c102411d833a00241a4917f02d60c3414d40c5818a09e4223857d0b3e18fc24a810b04362bac08e803105720fec283421b892a0fd48c88221213504762cf800f0372086c113909b023a0fd407a44478f0618fc2c180c503ba015a13cc78304f110c61d2847e84f3031421884570546111c31f84630436117c230827888c7168413b83d308c314dc84d445f8c7a003c10d8227058a342416c4457818a04240078447206a10c4004863f0b0607747d386050bee3d1c1ef444795d60312218c431086b0024591800f206a187c40d8f87086a0b345084435801e36848bf443188623d840624431818a003c0048031033a089c21883ad206a45fa218c1090926047a062c783018a002421283b5223e108663884210f8110b63a78b228843003c21044258012003c7958c710f821086308841b9b421a0a204c1dd01ce03f41fec113068e0bea1fcc34713050fd630285f721b90936126827687e33cac073880500122cc484a8fef033a0dec1158ff10b8a044c22c43ed8a92358c43440c58f0603121f0c031033a0f84181d17f060621a21f0c031033a233c2b590510a620cdc24588a0818b003c00480c5077f447c188425b801e447c0048031033a2c8c12d83e086230eb41df425b911a096c18843e1a23e45fa062c00f018a0f341f083e389360de41a383e287d3019487c43e383ba260c87582c309d90f860048f2b07bf0eb488943db8ca6186421284bd08da138c4aa43cd801e00241e684c9093600c40dc81b1033a003c0048f2f04ba0dec1d68f64879b0eb418bc031033a3cac8bf40c58c7e160c2cf80c5062e104c27382b881d702040758389009d0c5e0078f2b100a002418b40c5801e03141e643cfa0a22872062c49b0c2203121e6c0091e5600c40ce88050c8e1f043c081c887971aec1ab8d89050b0a14514417b8c3e191c3df8f310f8206ec3c086111f0e14b4166817b130a2c3a1dccb69169210245ab42038f8e1a143e08781168a080c5a442bf8f1a1f8415f420394da1e6c65b402f900a002400286470f7e3cc43e0875506ae00bc4fe881b144641245144101801e201400480050c8e1efc79887c10eaa07ac3ca83b9040647b4167810087732d145a483b916810f2616683c0878b3d244c2428f949628fc51a886709b60a3c53443338012191c3e0878114da4514433833313e10f063aa878114da14948a285e7066e0b3c21f88b6877341241c141c994da1a2c8bf41b7801e00c40ce8009036e19d44468203039106de0db81851eca14441bf8b448767191c3e187790a621f521cac7d51ff606121c1cc710f8e17b43e087810c3e14445368cb71b1216b42a0853f090240fc391437789a6337c0af80db02890dce1c182970dfe1ca21b8c4d301ce0ba40ae83db182a336a1b3c3ef07ea002a1b2c5f90f990d2e0719086869313dc18686ba804300846ce41bb8c2214b40dd402f947628c40178a2485bf34446bd8c8b0e863372063c2df018e0512196cb5918ed054e0a98c58864707d452343038c3e31c47c387c70e821522169c611034e3cfa15cc4131b7a11ca159cf9d0b110a7e0c28f650a220dfc4a0428d8dea462a142ca4b085a28d205dc0bb1a11087e891893e80a3076484d403180a22cb401487510061080e31187b6839327fc19b888e806301441d68030836f201448a81eb0203183c40b881513f62cdc59d8b3d0b5a363415986c516ba04040d384e51f6100c602880311645054e1648184806300a43a8803100520024028911302a63caa0b0ca030f9627fa0a9c02900a2054c3ef84d520da0cec878912509320e5430786830f1a072425d81dd165d054e02880310052002481a911281c3179c396403182c2183c014800922261214070805100620312070c02900a2002430787d50cfe038431f902d23ae0d8a070c02900a2002488984850772447a018c03109310316070888915762c9c2328b2880e72cbc4fc83651325015e1a390f080a3054c01487510762054c02b8029018a080c0288751061a295400481b680a300a43a8815304061ef41868a2710ca25ec039860f13de113c337805104722872101c0571252054e014815304061d441868286840b217c19989e8840700a40a9805706de1d44417833311cd06ce4768337107d05ae0d983330405054e02b80c500521d440a9816b00120c3450f81b7861a18fc307858d082a098c45882011d8505ae3de802900121d440a9830d0c1e1f5433f8975238e28720a9c057123e015c0148153001210b43e5892115d6248a0a9c0c500ae249a053c009049e029c0a9830d0012183c3419113143e05ac50d4153849e0024307868302a624ba0b5c7e10f520a3480841538fc21ea449587f70fea054a053c60f014e0c345278a4b0c3e16b43ea81078a2219fc34c8d9314d9029e476883f12662574053896080af15e4083805706ce0812083c0c500ae05ac0079113176a122c50c8ba106122bac5454057836e19140db816b00ae122c083802915d62df2083c1b700ae122c083848502d600a40708aeb174e2e741e68ffc80af015c150821f018a228c19b861f020e06dc0b5860f1f063cc45dd802906960cec57589530ad5087e0628107036e05ac007860f043e0a143d482870d05))))) (q (q (q (ReplayFast.packedGroup 6 0x77c04f401f84ba00bc05787bd001218fc00f8349004e00c42d084a106ea366476280090cbe131401a402784ba007c1a4802f0f7a067408e85a1005e1ef40048302803f097401787bd0c7e007c01885a1099e186432f860300f2080c033401f8c3202bc00480270b42133c00f831901fe197a04ec4cf0c760272013c02f0f7a002400f827307c1007e017819d0012007c242917f090a1ef41a6800906760fb200fc02f04ba02bc004834d054a13c400f8f2322260a5c317401f833a00bc3de81f300120cec141400b84ba00bc3de8009014e002c084801f06a60a4c0ca8485004e020c6418376804f187c32387c10f8e1a1401381bb06ad009e2e4802701930c341314027842220f4490401f804e002c22a825d005e1ef40048031060a0cec64180c9090a007c10285490c423e1a00fc0db061a0e0c525886713e2007c52240db870624aa064c25b0dd64642013c00b021218f4053825d005e02bc004863f1a3a00841a98aed0632426c22c80ff05b217dc22e400b814e0974057802f0f7a002431f84a1004e036c00580c9032a1ebc32a810f125e2bec0e340db814e18fc6a280af0012009c12e802f0f7a00c42d0861f0c8e1f043aa80db052606cc11a825281b735142508ec5049e08a413e82771fba2bec7038ee905021c0a013c63f014e12846a280af049e00240ce80db028e03ec18c8271004d036e31f8d45044d03261ab830d00dd002e064829304ba002430f80a70692191c3e386850b920ffc0bd84d301061954005815f01b60eec0a2417b8012187c1a486470f8e1a146c285ad069200248898551061a0a12064c02f04ba029c1a487bd00120d44064833b02f60f2a129c84711ea253c36089448367002430f83490c8e1f1c3428d850b5a187c1a486470f9219843e087c304a503ee1a9802e814f2bac30c825d005e02bc00480a705d213447ee80ff0e5e0d4a053c0a704ba00bc3de8009006203ec14981b3125e08d61868a1e840b15344b641f3919e0c3435a41b38c3e06cc32387c70d0a36142d68a1b061a24aa0d9c61f0c22121446788850b5a45bc2888d8505921ea43da8781082e1b241bd82f881f700bc053803104ba1ef42d0863f04fa09dc7ee81f3125e002412780af005e029c12e80310b4209f47ee827715f618fc3de81f30c3e081432387c10f0203ec004802f0062187c32387bf1e6218fc3de85a104fa3f7413b81f3125603cc16681b320920a7207dcebb1ba63ae453680fa840b08d4467888505d60dbc2d88b1c814f186412e80af001206741028273063209c407f82e90e6e029a102c25d004208148ed84d1064210bc1c78221982a3fc2102c25d040a0024017861f051e187c32387bf1e621f043c0819d14da1ef4110428f833a00241968333051e45fa102c25d033a002446788850a220a5c0c240a78c3e00bc3de8009014e081414b8332840b233c4428205061a0cdc6c6883a852f0c341b7428f861a0cdc42142838c8642042b542798c7a042c6cd8ae6844f187c113425d8f0600ba12dc109213611648bd83f72385094e3aa86110faa0f2414742278012191c3e083c10665088661f83c518390816018819d119e221428885450309080e01e818083cb07640d8822c8203027c0ef85a6818b178c7ea409d8a860cac0ef8386805f449401780af03ba0274151822d0372027c017809d0b3e0a8c05780090c760774162822d033a06e40808f2b18e21f043df87811e622dc45aa8b670b6a16ca04ec02f0c76077416280af013a12442ca80c4813b109404e83b5223e0024210409d884a00bc00483bf07c60f3412d402f805e027408481c9892a079204ed125005e02bc04e82a30b3e040620885de813b4494017809d100a02bc00483b503910276892809d100a02bc00481010393447c63887c10f8e1e042f68685030e06740dbcb33165e16b408c831d1b09061e5998d3d165d040608080eb837203aa080c0af005e126c1bc84cb0aea07640d8822d045e0a4c080837b16662cbc0368c610d91040617c856f0575027601881b1037206dc018819d005e0024308849b09923cbc12e837b0a5219fc1d687d4805f449404e802f030e0d1c08087f8830f00bc04e8f61086905b60b690b0820318142fb8f46818b426c1f4822e813b027400483de813b00bc5759034805f00bc892407b818a00c2017c0af0012061c0e4802f02020a8c04183c3028e00140f5824f0c7e0d1c2508efd1c9a3c3404e8283052e406c03d4101830e001405780090c7e12841c5842d1e2d00be0e48187000a201400486470f821f1c3c08685005e020c1dc8203107a0dec1f3819d1a7a42545b7402f820200ba0e4c187000a00241884187900a00240e480e709a2081415181871e56191c3e0878116620fc463981d906d5081640280091e56191c3e087c70f021e5c3428b310a262dc4639819d06f60f945978b3318d22c8a0e4c0091e560c42075c06501d503160ce81c8815f08140578109092a03143a881030432047a057c0c5002202bc10280c50dde1d440ce8f7f01da0334004911f02a3187c84a868702a22d1a10dcf9f0601081606282bd040a1fe40088346840b03147c28f7f01da0af45f0863f002235140ce8009108a45fa0b9c5470a9505ae0028647212a1f043aa877482a32d848f68b4c818b031405787bd224902be062863f0b1900d61a486112226) (ReplayFast.packedGroup 6 0x964c4807a801b07747d3400ba0162872002c00b002200140068a9b05b600943d2830d0a3d0036005800d000a2a6c01284851186132c1a98031044602ec090405f834e01ea002c63f00be00944f98025090a0014006805f02ea1abc0668625001218fc03d81a70bf5017e0028aeb001a009402f8611013e0274467409fa142228c4e2898b08ca26f204ec0091f7215aa02fc485054901164ea89cd20922702006c00b000a0024006805f06a60eac1a7848506760114046c4110559017e0068005001218fc012848500be0d24084811b019a27cc186846f00f61afc0d3848d11c101ee308839480bf039c8e682e8801b002c0028009001a0eac1a78485067600fc063840d008b1d8c439403f875613347c68653095e13ac2fa818b10e500360068025090a05d431e810900a2464408d8065017e2b9a012c0050012101c889400d800a002c54d8009008a12140738f61001a444c01f8073020a07dc012833b00be1f7201fc00515360114242800d001231c43e486610f823d840f582e1007e04dc187862f0e1a33ac3ee871d05220d0c0b484ff142d011607382f1070e224400e8072801b002463887c10f02187c26880e702ba0ba430c86530e3e02d409d837b06520f5465b847707ee415c1fd800d1fd601144ea407381ce13444f5403f866a0782005c00b000a00fc0818063801e0a2201fc00b021207240058aeb206a0014004803e80a30b0c028400b8016018c30f8f85223e003c00280090c8e1f0403989170bd638ea039c993034601ea031c9870017002c03140458c8e1f043c08fef19722872005d12500e6002c22d8045100a0024795808c808b01cc0028045109a002c00486110afa27d404e4073a24a0014005863f00e6126c1c381d907c6160c04f819d164e2ccc6c68b2e813f0abc116408d8c8e1f040028045109a4512039cf2b000a0114426800900e60784004816080e7265c3e58998808b449400580450966001400480811e56201432387c10f0201ca040c63b03ba15f443f9135058a14740784045a24a12cc79580050012011440286470f821e04040917f14da1c1a040c19d0012011440286470f8e1a142f68080808b00140058009008a01ba040c0090c7e160c40281b680df039c255801f071243e41fc400b800a0024005806f1f0a00c40ce911f00f7212c8bf406f8016018e0048005223e00fe1ce911280170014005849b099200fc00787ff01da429c15d403f8016001401f80310992126c14689bb0576109c271818900930d1c875403f8992039c2bb83b68017261c005803f100a3cac0028009073a1f6a01fcf2b000a002401f8045833a0e748bf403f800a00c4892802f89a2039c2be81dd045e0b04046401f83ba039c7f885c51e6e044c022400b800a0024005801f005e44940ee803f008b0abc115403f89a2039c2bb402f8012001400f84d101ce011200fc84d062d002e31f8005001220142c18f2b0c8e1f043c0807b0016067489284d101ce007c03282c10f3e1f1200fc2af0465002e32387c10f02061a002c00b00220024057800b1efe1d440da802f1f0a001430f911f02490016002875300150016005801100163dfc0768009015e1d440da802f000a03740ce8049019a007c0a8803b8ca6075a017c0dd00920af430d8393020602fc856821901fd007e004800b0ea206747bf80ed0c3e03341c9816a801700bc057800900161e0c1a9801f0c7600ec0318031076a00fc13a826d02ae1af40cd836901c610ca031c5a109962a6c206850b07ee0fec1f98f5d23d6155c2f7806301021804389403b805e002c3c18353001206741398271153600d416d821d061a0dbc88990511eca250c21d8358803f00bc0058783015e1ef41a982930012007c01d803107560ed4242861f0c8e1f043e387810d0a00fc0ab84eb10e60ffc2e4820504d232da01fc38b099a00d47ee80ff0cbe35ec6958c8b040e084201dc02f00160d3c19d80090996230c206848523b1007e017800b06a60a4c3c187bd033a008413982711536009c00f8035899a31fc52f85f506d1009e2068d711eb1007e16d8009043a0c341b7806f22de0a7c49a400b815e002c00f8027006a00ec3d7834b020100ee017800b003e009c01a8353007609d413686bd0336055c071816c807702bc017800b006a007c7b0838b04ba009c004834f0212051c1d2803b033609ec03e8fdd013e03fc17780cb05be1a5a01dc32707a644b201ac02704ba02bc01787bd003e002c004863f006a0d24250803f0b42134c01d403f8c7e12841a4838b082a3c5c78f8211019209a201dcd991b2e197a01ac61923b60ba407384d100fa0d4c135819b1e5e1a7c7ee80df23360e3c07f880b08d20bcc68b4027803e002c12e80af0c7e00d401d8027007e012416c4027804e070a01dc02f04ba002c00f8035004202bc1a480fb04e200ec1a581c306ce1d1201dc035028e02bc3de80090c7e0e3420a90b7094207e201ac61905d2039c190807d20e204c460a846c803f002c12e802f015e007c05380db069e00c42d0803502120cec1d2811d0076045a08ec4850062168408480090ec620a440e845923e644aa080c3d3013d036e08491f92321029e12e80af0016007c01a81091a3a342408d8485033a00248bf8297050d00d601a80310f5a133c1c48100806b12641d18493021234740998023004f)) (q (ReplayFast.packedGroup 6 0x213402b822b033a01b67b281ad0081015e00684a10c9215fc2b1804500ad016e02082690c2242ca02bc08b05260b140078347027a0bec088805704d20104036868514d5015e007884d07161844027c0031eca2d6c8294045801a003c002804500ca04548df82af009e08b465581c500a21282027c00f0ac6013c24b876b13ba002a027c4a10c920b140ad4045801a011402b8cab09410116002800d001e158c022822b033a013c2bf805b008229b42c8806d8c220e74225405b873a3d92027c76b13ba3d92022c563001a015c250857f001a015c149800f0c220114134841b00da347a022c39d0c22053c833804480832e141bf8b94801b2a6c006402f8936132485f401393ba01ba006c005001a004c4ab867915d60e6c057402b8cd22b8a009c00501020034009802b0f7a133c153859d081e11ac1ee402b8cf202ec020865d0b3202ba011c2a70c7607742be82c50462019413f4013810219e400281eb05c20c5438686cb0daa1c3c228800d00260a8401584ab01d600bc00385830b720d840f28e670046041473f80931d5d00be267805b01d612ac12781eb05c214ac31d81dd058a0f6c2ca802309e2303c0be81d31cba3f0c75b402b8cf207ac17084150132007c295863b03ba2bac162813d073613c46078ee31df60a040ea4013800a19e40f582e1062a1c3c690800d001e02d41e184cf0956016c01580070b0616e41b083a71e3602b4251871f197e0dec4608259002500ae33c84cf00b6184431d81dd058a05341ed8c0f08961644017819d00560dec027402f8c2218ec0ee82c5099e016c25582490336008c0c090eb005e0cec2f28629044902d600680050cf2026420a801f0c76077405a82c5098604f43a440bb854e19e402082d70abe02ba05ac1eb05c20c5438686cb0a5607745758c0f09e23b8c19f81d31de605f412540af8c222ea44568bb308ca2b8a056c4f1028501168358a1d034e01144ec40a7800e004a04fc49d063502765ea8bdb15e222d45568bd88017419c00581ce80df001c03740818cf20122039c61108961644536807b14b501be0378bca808301442118493047e042c020406f8c22112c2c8887714d9013e308825510fe158c09f802e8027184404e8b5b13ad00360068783001a476c0068013036206e479788590093001459a401f882a160c00383610b7202647904013a00e00347b08005003e13c460780130092167c151827701ce03f41e983fd045501262c1800706c216e479340139ec2303c27880e709a218640ee840900ba004a00fc00d01ce003c00288910092013c1a3801f00e62834003806e80e7167c151844880df16e41b082f6809f1c7c37a85830b3e0a8c126404981ce194c268861903ba1024009c22b0cbe09d40b1400d81ce186400781eb000a0b84009900705d23e3418a870f1a4201241e184ab00fe43e40068d39003a063c039854f02ee128c38f8d0106c216e42c1800707aa3c6c65f8f1c801b039c02484ab00260ba403f90f9000a07ac17083150e1e3f347c690071ec2051c02784f1181e01cc0568105001a160c0038ec70e2a3992027c4d10c32194c1b8865e80931344073815d05d2415c110401380260014024806f014e158c809800f13ba039c7b08081181e027c02740a78ac6404c5de409f833a039c2b190130c22112c8a28f830b221ddc3b39077013e3fc42e2887f090a001c2ce840a813f0674007837b094e44d40f44081833a003c4ee86110e3e12c41bd863b03e101be02480130ac6404c002800f13ba02ec057806f017e039c66d837b0c22112c2c88a0d034e07a2037c08100dd013e2b190131765012600985632026001400789dd01ce18444cf8049033a112c7c1859120ee0014007804f0ac6404c7b080c9179614445108ae320760eba027c0e7051a46da024c0130ac6404c002800f13ba029c0248f2f0ac6019411982930c22112c04b80e7001e02d40278071013e099a05ac0e7088a03ba053c0e709a246dc0b183290111007e053822e8027007c00980af800a02d44d84013800a007c00980af018210a403940c98c160fe2060c00f073a06740738afd19b502be05d80af017f012479740bb81ce01941c48758815f02bc04080b5001e27740738cdb06f60272057c0b51ec2003c03780ae816b127442c83870093076402440af89e2303c2c18ec7013f069c510401381ce007c007800511221c7c24e837b0026027c040809c814f044c17d409f81ce224424e8005003e004c38f837b184e039c448849d028e10dc0f5800505c201bc2c185b906c23b2473381a70352036418984b70d650276308900b16b6296a00fc0e71ec213440078005013a007c04f899f093a400c42c831b06f6105c0ae8123073a18447c18b5b0ece271c06084ac813f039c448849d136102767b0800f0c22067404e89dd013e303c0c28f650bc214441bd8ff1005e2f2a04fc0e7051a1c7a04ec00f051a400a017c60b1f46260a00fc0e709a2003c0028611005e121415d837b003e3e4c4ee809e803f039c4488005200e3d84278800f181e007c506402f801e001404e8f93141a18440078f9313ba112c2c881a714da00bc5e5409f96b6402c0178a5a813b401c7b0800f013a13c44ee8c0f228a1ddc00f8a6114a234d4516401fa016069c1bd8ec7003e160a04ec0e711221c7c24e837b20162832018c61110a5) (q (ReplayFast.packedGroup 6 0x41bc1a0838106fa02a428b80d10b5e3fa2057c007122502b633c8065015a2eec6558563142e18445cf8ad90c5214b438c8bb8815b02dc05d80ad143e2e9c30880be815b3df42428cab0ac618440578a1313ca29d403987d3019a02b432a8fc6815f32ac2b18611034a02fc057832f15a902fe03982cf14e902ee5088611171a01cc1978ad2816f001c4908611124629d403982cf11d502ce2b986270b5a041c3d585c704020c8a056c83d143a031438c407389b618a418f406580ca18dc7b882bd0c6e018c12b406580ca02b40598f6f0c6e08ec2b1839d00e502ce0038913016602d62b98b3281670e74058d051166101ce0d68b2e80cb185c0038cab1ee601941a9834f06760ab47b785d1194e004403940afa0a22e92056c00700b501ce20386110255019600380651efa18dc7c78f73090a32ac008856300e618940c285e717220f6445180d3142d01ce00886250022158c0c291450bce1f841a7833b130a284c45083d117190196008805b91d2068c0d28974807f1cc46e840239d3607ec6e04003871620b400183a90d01007e4e48857132211944e140138bc2144c621866c801b0dec0054007801e00140098cf3000e007c3c18040800f004c006801f00463e340034023801e12541d583bc800f00140068013003e008c6798005001e001c02d8b9a804713d4011863b03ba0b1467980650ac600fc20684cb0a160fec26e403f8ac61e0c007838b0ed600fc09e88ad0116000c684847d01e90196679861100ca132c206850b09aa2ea47fb8bce80cb33cc3c1800f0ed6002a01fc783007e031a02dca2117522f2c86d841900b501862d68b1a808b18447b287d505a219fc3ab87b8803f00140098cf31669004e009801f0f06003c2034041a3a225f419889f6803f004c7c6800503d60b8400983150e1a3fb4006800f008a11547b9810900a201042c180071736018400f848513e61abc0668073033a069c2fd82a10466019413c401f8c223e0c25f8007003e0df45e5851107323342030c0050159010602280051ee6042431e845503d60b8418a84a50d261c3436586d51fda003400786110a5607748b68fa71e6e0cec218848517363e0c8428a2115c6010437887051a1e0e04644833f00c239bc6dc83a307d102b67b98bd0808b004c3c18044809f10641e84045800a07ac17083150e1a1b54006800f015e02cc05a8cab1efa158c24280b10c2201147c187d51e621d7c33f80ad17461064380862909b6013c4c24045979214440228a1e816b2ef45e58bd1014e2ea2059c00f173632ac2b18611016628d45188a3714ae28ba059cb91172a144405980a7171902ce01c89b6815f003400281eb05c20c5438686d50c2234946a28b9b1f061f54798875f0eae2ef45d4898514d2106426d8629009f1e14233401380263e4c02440138026003c6d0401380923dcc0094045935e00e60d381848027013c0228013001a003c5998039015e024c058cbb7173e285c20c862d00b502be59780a7164d00e61e18b95171a208c5088821007102b669e9059014f184452b408189b60c9202dc51102a500e62b285110c5a061401c819f0592316420f80f680af10641658700808b01247b98045001a012400780570416016c59785110aca1b243c387810cae02045a782bf195d020636487870cae003c6a68caf08860b3c509404580923dcc02480810416011405384fb176d029e30884fb089a195c05384191745029e21e848717450116006804904160112049c565176d0206006804f173213ec5ca406f8aca2e52027c20b0091010630888b305a202da009c00d001e004c02782690416368402085650c2204bc225868500de0dfc591406f8aaa2dea027c013009e082c02b8f73165e1b243bf8f3116564124593405b958e27f202bc00f0dbd013e009800d04163dcc022804f1eca01bc242805a809f003c308844b0faa13ec2c88757009e01bc2428b951b2a286a027c6110faa1d5c225859109f6148c2f38057172a1104168804e80af148c2f3843d17290116007861108961f542c88757179232dc037848500ad004e0078da1001a00143b5838b082a02643088081008a004c24280b7173502062c180071e29004e002800d0ed60e2c20a80990c223e0c8428013049e07ac170852b03ba011476b8485094205fc22a810921e2074c73e833b0dba1b842288f67094a3f0c059831311661bc457c401f8c22112c3ea85910eae0204364801e810329846ca8c04803f2ffc6ca8a5a802700140068013003d01be2b18e51000d007e022806f0c7a3dc400f406f801e01bc13480410a2215941ce812f030a02044d289a3080a2682040c1a713f101be007839d00de3944053406f9efa160a027cd4b1495011620a838b03a20c6c3b58d4501323c4a009c00d008a0774002800f009e125c009404f8942013c65540579732365450f404f83ba121400786110ac6013c0208511073a06143ea8f830eae3cc402b81a704ca02c45074057934a268c76989a0809f0e743088b5b1356402c50d4045800a003402280570942013c655405b8c22112c2c880b70a4e14445ca4057882a0e2c0f582e10212014484d849704961df43b580991cfa3b5c74a836d1de1013e2b1800d008a003c426838b0c221284324857f00ae045482a811305f60c0419d877d00b6013a02bc00d094215fc2b18045001e) (ReplayFast.packedGroup 6 0x267416e817304bd001e0038057001600140088f850ea2067404286a702a900863b58217026a144c2ae401f8016003402b8007000a0084013801f1efe033407680250dde25cc01580bd0ed600bc82d8b4a8057167c0da84cb06ca078c04a402580ae001400380270b720d842c2856d126200ac10c8aed1c1a0834012402b8b720d84776853b03ea383418c8024803f009c0ce802100163e1400680570c36001c002802b01da007a01dc4131f2a16747ae401f81ae007c1fd83ef0a16132c01d401f803e01040c982a904bd010606b803b817a01b2017cc0318a2065c5f4401f8ada16140c682ab00490036005802106be002c0178751036a06f47bf80cd00ae0084002800d1f0a0374076803b12e618440428f830faa1d9c3ab801f1a8a10fa006c02100ae001c002800d123a15a45b9400d80161d447bf80cd00ae00840028f8501da0674006403583ea3bfa017c00b1f0a00bc0108027033a015c00280d7000e184401a899f089e2b3c3378261041e247201ac057000a2dda017c05700163e14017400d810a0032012c5b9004900be010800501ae009c0ce905116ed00ae7bf800a804f1d44005402586c23c02010c0110015007e45d826f15f1003630881850faa179c288875717fe07fc21f400b80ae001451080250016015c0038005001a1ef454d8353003e1a9c2c68021005e09cc138803480431ef40d2804512e1007e005800d00ae0014003802b06a62a6c3de86a70b1a025c0178021133a09cc013801e805f34ac6968f3b008500360058057000e00140df90d7001a0d4c259808d10e60ab42dd83fb09d60fcc63f80c7095201fc7ee83c30b3a0e4409690dd056609241aa8d231a5e3464295828b0e7900360058057000e001402082db001a435c017404180ae001c353800b000e0b6c003800500ae435c005802f80822a6c8288048801b158c86b802f0092144c02f83eb0ed6149c006878880bf00343ce40498aba2c7c46a8c210742300a021c76b07163b02005c057000a2884012800500ae002c00386a70f7a26c457180b1179d009602b8048801b19cc338866f115a26c45e7809115c5002e00280571442002c0064013859a3e0a006c00700ae00146cf836320a2069448e400b801a015c003800500161ef447b897d034601041e7400b801a015c003800500160d4c1a787bd05260cec86b80410c2241448a2844f00f606144ed87e10cde0334133801300e2328a00fc76b1ec9002e0068057000e00143de800a802b034c02f400b8016010c86b905100f601dc46a400b8086435c012804321ae005400587a300f500568288c0f163e235461a861101c20612006c005001a015c510400d801a005400f800500ae001c03e8971164206941978f6500f6356c0b8407d80fa0cbc02b800515c501f6002800700ae01140d28f6500f6033432a876a808b18444a38911065e14b422780450f5219c41bd837f12720f9c23d8654803f0ba419091db00fa30540738057000e00148db858d0dea026420a90711cc60b447614015803e023c0038057000a361c00a8097834a24c2047c01f000a015c047889a804b124c012408f80ae00146c38611000e02bc0d2807b1eca2b3c066837b047e1c7c0478918806f034c380401f80ae001400f8007005600dc4b88d5f034a01ea01bc057000a007c4568057000a1844015844b0b2200dc0d28b6b00f601de0698c02806f015c00280071261007e02b8005003e00ac3089051228a01ec0c28f650ec21ea406685e10bce0dec46a823f0e3e303c05d823f0e3e303c226865920de0cec03b80370b56027472d8cdb1752121405c407796261cb4614403785263d24837401f80ae001c00282e1034a0b344b8831510921c3c69089110c22113432c844b0be21a0c3d481a5003e128c4b786e920cd007e4b1895915d62ab44a8400d80ae00140068a61003e051c02b800512fa001c47b82e1016601040d18611228a112c7b2809700a5007e02b8005001a001c47b897d034621b468283ce802b47fc03d400d801a015c002801f0082001402b800721ae0b8405a914520a2051c308807b089606147b28037012e145428b8511002a3154029c7a90dce0a5481b85c904ce1be403b869d00a6085200ac3150ff61ff44a3870f01a2005205ac057000a26c200fc00d000a015c00382e1003d010e6828ff8803f435c308804100f602d4828844b012e007c6af90371aa2010a00fc9b901a6215a006c00500ae001c00688f712fa068c5308295037e16341568eba801b001400380570082007c26880e705d205747ee81171f6a003438f401f800a015c0208007037e02dc00f40bb9642235c3968c36816f435c2c6805f201603341bd871f047e13c46078ec6803f435c308807b1eca03341bd823f0e3e007a05ad0d7062a1fec3fe88e510921c3c805807b030a00dc06785150a2e0052058c239056e0cd43088199229a0b4a012c0251ec9015e67980570162004459540658c6e3dbc7b8811100c902c631b8f7100ae3dfc31b8111022a0bfc19d8497090a00444c38b25008e2c9a056c0650222161c11b4065857a086a02bc0ad00ae27e431b823b0ac606946d080b080af015c3de8064815b015c03280070f7a244a02bcf730cf202b459580af016a2c945998d4d164e27e40d28611102227e440984db0c52368455d8f651cf2015c7c087010d8a)))) (q (q (ReplayFast.packedGroup 6 0x16b420c84db209242ec3f082e30f6a144450c403780022a0c1838920806700045c98b9500de2a0c4d18027034e1c92017c013002240640068aa7047618d400f8c57004200bc5c98b9517221cfc1668072805f004480c800d154e08ec31a801f18ae00b601580bf176900ae20c8001017e2a240498bb7056a008e28880288027008401189f90056004c5968cb1003e3684015800114e62a9c5958307122618ac40888130c2a136c0168b25090e1064362906f198e44a41e885af192d00b65538b2b013e029c597402b800229cc1848b348027158c4fc8615000229cc18389130afe2cb459780270efe004c69e40278b5a18ac79884bf004e3572014c5ad0c561a6c3d987e305ca3572013c2e50231008e0008a730002003c1e3802112262cd459680b3165e18cc6198b2b00422cb4308800f122600040598b2f0046067431585730fae420459840238002003c1e38b350c6618ac11e8be121da211455d87d701d2182c87d86f720de007c26a83a3015500860108a1f00222cca010c02117a2000435c40218042008c5dd8f73003e26143f08bc30c222ccc0088a1f0a5a2b82011cbc3004622ac59980110002287c54882b5066e18ac24f8f7318660e7c328801f0bfa2f242b185870f0626bc0d3803114da10643c48b990ce23f2c1eb4023893e0eaa010c00115220cf4570401f8042007c509402180022a145938ad5067a0084491832f004640ec5d186151f1a01845d34023803e284c011892300022a141848d251751008e00f8a13004300041838a84803f0044593401d803a00660008018803b0c34000864e803700044ef4019952624c41838a20801307f41098dda800f02848874005850207b466940038052000600081c10002000c00380050af60062002c0010042037400380e919da18ec15e800f0c36006c215801f000a3e9c087858d00f240f2002c001001e00840768003019a007c0028009000e006c21587510432008c158858d0d4e00742908bc480471d4410c800f01da0334002848500f2448420b800f0d4e2e4c6b48bc4803f000401080070c760af4007861b003e3e9c0888f55046d007e00380010042000c3a8863b1ee208640028cf301da1214088869506762d445a1804716c9006e0028001001e008407680cd0036002400182ab000e0af42c68063003e3e9a00dc0010042001c31d82bd0046006c7d3402380c6000200fc10f1565006e0888f70800f00040018007003300647bf80cd003d00264b580090035007e0028b6d0012007a010cf7f0001007e5a891231685007677e820d1c0d006e4a5821f12d500664c38000800f0004003800f1efe01943a84007800218dc0078f7f015a1d42001c01100030014001800119e6006a000c001000600147b9801a800300145968019000e000c00080050036001430b8f6f1efa12141a7833b003a2ed45d086c702b100762d0808309a6297a00cc005165a000c00080050032006e00d8bc4803332ac3de8586800f00145968023000e000c0028aeb1ee61a9c6aa80050762007a003c003000a006c00c8005165a18dc000800519563df42b184851f1e001c1d88021004a2ed434187e1004e0d4c1a78293067600bc7c0801d130a306a013cf7b0fa2007433340258ca6131440f40218c6e3df47c78485000a00940108c10804b0ec40038b931ce222941e880731425008e3de800080432924462804f17e500762008b8280070074001401fa2262f1200ec7830003000400f82db0039007e000801d0c82014400f83bc803b001400e8001153614842df80f2803f13242d3401d800233cc00c401b8b3624a2000c001000a2ed2000c0050002286430f89a9066a00246748b9315d61f2c5d04001800200660028bc4801b184c30a8a10801713f44688d8080030004001c0051659000600280011efa18dc2df8f8f000e34947b78f730a561214655856305c2002c0a3834f0676000c5f98c11187a1afc4ad89cb08321a0c22788af0cde014a001c0070005002e7be8637000a16fc7c780071ee612140158bf31492231401b8c1080071a0c3f089851741000600081bf10de32aa000cf7d195618dc30b8005004e3e4c0018f731f1e0d4c1a785d10baa173419d8ca723e2000400682c500163f7408a815a801716fc010800a801b078c00f80190262196c044815e80033dcc800834b0002019c0c8816f0252017427c8fe6800718dc0138f931efa32ac0028f731f1e008c1c5834f06a617542e6808b001a045408986eb06021df4001400d800a0cec0068007053218dc01d801d058a04f4016801b02960e9c01280328047009c00286371f1e001c7be8f7305323e4c6558617069e0d4c19d85d50076008c32984c50e41008e002833b001a47c40a0802320aa0454375814903de1a02011c00506760034010801d83c60bd400c801d1979008601180c3004213e40c1403b91961c444664023804607bc1038dc2805f091c3334027800a0d3c19d86371f1e001c2df8f831e62009c7b9802b80e62e82013cc3d1aba30e2012c1a11351008601f87310095007e00f81e28007000c0a488a4803f1dec671400d91de21044ad894b19f624fa005c8ef12ce44244b240078c261854519400580160034002875102720e4a002c00b1f0a003415e80570c36001400f8f7f01da1d440088007004a067404286110041009626581930076) (q (ReplayFast.packedGroup 5 0x14442b18f73003e3df447d862b002223ac41a83370c2a026c83781850676351c474400d801a004400e88ea801300246fb81fb1da900a60158029143100ae0088b2c805300045458005060e021c59640278ad22ce44698518801b003449840239f7e45a41ae400781ca0d1401488fd000e00ac6f94007868a008c01488fd1da201540138ef90502028c75588f90fe60bf43c78e9302ca1adc003402780b20d14011802911fa3b441638eab005a009c31f8689023e1e3c5834027805223f41a282c700463b44755802d1c8e163c34984a5004e0bf418940278f1e009c44b871a805b26747d28ebd049e01a433d402b868a008c08782fd11f100a61a28023149a1f5c76881fb1be5009e1a2868914fe2c1a00bc89700ce005c01e810d0235008e354839f03cd005601b8a1080270c1c0008a92801b00041e34005800a002e0008126800b004c0088001004200342b1800513be002c319839f090a18ac7b98f8f1866007c5088a170832136c01180150f561e9c3488f3108ce0b9c4c240238022000469288eb1ee6007c3198c33142e136c4ef862b143208048418a1c802b171c2d48a1c8017004c002800d0042004400089df1436158c50c85ad004e1e9c85c4005800a3dcc00f400580260014692839f093e127400580370c2a02fa005c00115120c1c49340058042004c0068615000a0ad400a800b005200342b18021093e12745c8841900462ed2014c49f176d002e002861509e6002c24e8bbf00562e52005c4850ac600bc005849d1725002e2d690490fca1a140d787e70cc21f8c34887e10eaa00bc26d8631056a185420c8a69195e00a423384ff00160354069835b01f202a41c2817908a61c9a00ac021002a004c00680050c2a0044019802d172a401c12086f715b900b62798615005900ce006801509e6004c01080050c2a158c0178033005a2e4a019c0210c2a401c452833714ad00be2888631060e0ad430a84db209216b4013808100522f943f1877f0f4e106420084030d321b2469e85c70232069c0d581cd06e50056010800d000a18c400a8013001a158c0108a9b176e16b401740158042004c0068005060e00544908783006500560108013001a0014183856300762edc4958783075626ac17688a7002a2efa01dc021001a001431885ad002600342b18021005f458c479866a800b158c000880110062a340178005151500be6c0904909aa13845448a87093e1da2002c5ad0a2218b430a87e10fc61f943c086990d0a34f466885410b8e0b240cf81ab072e00143da918f0db90036009823b0c6a007c30e8651090a315c008800100424064553800d005e277c50d8a11142e) (ReplayFast.packedGroup 4 0x90a009c9e11f1d000e00981eb058e008c002801d00063dcc7b78017090a0c1c0008029002a2a3400f85690a2200b43ad8981004a2a02011c001060e29ca00ec49d002d000e00180170039000e001801d0046158c002800113be00047b78029151a00b43de89808047007424f80031ee6158c01e8005003e3dbc1838a1709ae286c0e58023143900760f5801d03d600044ef830b0031000e0f58003003200f40008f73093e315c8f8803f03d600040f38034807f18bc18384d909c22a8a01ac03f03fa07bc01a8ec6807f3bac1048213041e3adc6f383191d9900f601e83071652004450a403d80022a1a01ac06b1dd60c6401a403b867200da01cc49f002d00de288856902cd00b619a802c802f19440028581112e3df400b8d0c805f1594010402d8a2200e200ec2c7003900360068927006e23ac47f832f005e007c30a807312250036017802d001a33cc24f803b093e33cc266815f1fba343201dc02f1126142201bc011122500ce03a9000806316ec002402f9ee60032016c913001a00b424f802d001a00bc24b801e805f249c41a801111d600bc49080d314e900be016849d001900b600888eb001a3df447d82b50c563dcc1cf8651003e24ac2b18005005200b43de805b0062106420e8921048a2492016c00d073e24ac32880050052))) (q (ReplayFast.packedGroup 3 0x264c007800d0ede00da003c00b00623dbc0104003800a000c008801506162cd400180170bfe001c32891e51ede001c0f5800103ce0d143eb8008800f005c32480030bfe18d400981eb00022c9400c8b2b1a9a001a00cc0191ede2cbc28880170c6a007c0018013164a10642b185ff0bf2090c06680a510322c8a00cc02b0005005e001802b1ede2cbc7b88497003e000c0098b250a2200547b88485000630cc11d85630eb62cac5918033111200ec4c984b5007a076c55d4003800627e40018015002e00a43de8a1d12ea009c50d4017802a0c2c0f58f6f003100560008015002229ca00ac01b00070c340014007800e) (q (ReplayFast.packedGroup 2 0x245db8a8d0016000c002800d1ed63dcc29a8add0dee007a004c005001600a430886270012000c006800f0f7a09447c985a50fae368458d4009800600240068f8d000900260058993005218442888009073a27e401b844f1f0600b40d3800d0ce200bc10b8f9314e60ad435682d50872013459240098052) (ReplayFast.packedGroup 0 0xb0072000400380290c22)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36392 : (runProg 6 (evenMask 217) (s36392,get4 s36392 0) p36392).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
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
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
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
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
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
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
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
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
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
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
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
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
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
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h54 h63 h64 h76 h80 h87 h93 h94 h100 h103 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u39 := (R u103 Z1977 103)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36392 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4321 u36 36) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u28 Z981 28),(R Z5344 u32 32),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2044,(R Z5783 u117 117),Z2044,Z2044⟩,⟨(R u121 Z2958 121),Z6869,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z292,(R (R Z4973 u93 93) u114 114),Z292,Z292⟩,⟨(R u7 Z1135 7),(R (R Z5443 u36 36) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2240,Z6004,Z2240,Z2240⟩,⟨Z3328,(R Z7293 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R Z518 u12 12),(R Z5104 u93 93),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1391 u92 92),(R (R Z5555 u93 93) u117 117),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6300 u80 80),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3551,Z7732,Z3551,Z3551⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5210 u36 36) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1732,(R (R Z5656 u36 36) u100 100),Z1732,Z1732⟩,⟨Z2710,Z6636,Z2710,Z2710⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4473 u36 36) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1006,(R (R Z5361 u36 36) u100 100),Z1006,Z1006⟩,⟨(R u57 Z2099 57),(R Z5812 u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3020 57),Z6894,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4993 u36 36) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1219,Z5473,Z1219,Z1219⟩,⟨(R Z2289 u100 100),Z6056,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3384,(R Z7417 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),(R (R Z5128 u36 36) u100 100),(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨Z1459,(R Z5584 u93 93),Z1459,Z1459⟩,⟨Z2576,Z6376,Z2576,Z2576⟩,⟨Z3613,Z7848,Z3613,Z3613⟩⟩,⟨⟨Z875,(R (R Z5247 u36 36) u100 100),Z875,Z875⟩,⟨(R u103 Z1803 103),(R (R (R Z5674 u36 36) u100 100) u114 114),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u126 Z2818 126),Z6712,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4915 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1047,(R Z5386 u117 117),Z1047,Z1047⟩,⟨(R Z2161 u46 46),Z5845,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u28 Z3080 28),Z6963,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u65 Z424 65),Z5031,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1271 121),(R (R Z5512 u32 32) u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2377 126),Z6148,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3443,Z7544,Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),Z5152,(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨(R u63 Z1569 63),(R Z5610 u32 32),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2635,Z6440,Z2635,Z2635⟩,Z3671⟩,⟨⟨(R Z913 u114 114),(R Z5281 u117 117),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R (R (R Z5694 u36 36) u100 100) u114 114) u117 117),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2888,(R Z6779 u80 80),Z2888,Z2888⟩,Z3859⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4943,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1098 u54 54),Z5415,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2206,Z5906,Z2206,Z2206⟩,⟨(R u63 Z3228 63),Z7158,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z472,Z5063,Z472,Z472⟩,⟨Z1341,(R (R (R Z5529 u36 36) u93 93) u100 100),Z1341,Z1341⟩,⟨(R u63 Z2413 63),Z6232,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3503,Z7623,Z3503,Z3503⟩⟩,⟨⟨(R Z703 u94 94),Z5175,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1675 1),(R Z5629 u32 32),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2665,Z6520,Z2665,Z2665⟩,Z3718⟩,⟨⟨(R (R Z964 u67 67) u87 87),(R Z5323 u117 117),(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨Z1973,(R Z5740 u114 114),Z1973,Z1973⟩,⟨(R u57 Z2939 57),Z6812,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4389 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u28 Z985 28),(R (R Z5348 u32 32) u117 117),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R Z2054 u39 39),(R Z5790 u114 114),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u121 Z2962 121),Z6880,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R (R Z4979 u32 32) u36 36) u100 100),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u7 Z1143 7),(R (R Z5447 u36 36) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2245,Z6020,Z2245,Z2245⟩,⟨Z3339,Z7320,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z5109 u93 93) u114 114),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u28 Z1398 28),(R (R Z5562 u93 93) u117 117),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6324 u80 80),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3577,Z7788,Z3577,Z3577⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5223 u36 36) u93 93) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1756,(R (R Z5660 u36 36) u100 100),Z1756,Z1756⟩,⟨(R (R Z2716 u100 100) u114 114),Z6656,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4595,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1015,Z5368,Z1015,Z1015⟩,⟨(R u121 Z2119 121),Z5821,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6898,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4998 u36 36) u100 100) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1229 u72 72) u87 87),(R Z5484 u117 117),(R (R Z1229 u72 72) u87 87),(R (R Z1229 u72 72) u87 87)⟩,⟨Z2313,Z6080,Z2313,Z2313⟩,⟨Z3390,(R Z7422 u80 80),Z3390,Z3390⟩⟩,⟨⟨Z606,(R (R (R Z5132 u36 36) u100 100) u114 114),Z606,Z606⟩,⟨(R Z1470 u61 61),(R (R (R Z5590 u32 32) u36 36) u100 100),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2586 u54 54),Z6392,(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3639⟩,⟨⟨Z883,(R (R (R Z5252 u36 36) u100 100) u114 114),Z883,Z883⟩,⟨Z1871,(R (R Z5678 u36 36) u100 100),Z1871,Z1871⟩,⟨(R u63 Z2827 63),Z6717,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4919,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R Z5397 u114 114),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2177,(R Z5855 u114 114),Z2177,Z2177⟩,⟨Z3105,Z7008,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z431 65),Z5040,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1290 28),(R (R Z5516 u32 32) u93 93),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u126 Z2386 126),(R Z6176 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3469,Z7566,Z3469,Z3469⟩⟩,⟨⟨Z653,Z5158,Z653,Z653⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R Z5614 u32 32),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127)⟩,⟨Z2648,Z6457,Z2648,Z2648⟩,Z3689⟩,⟨⟨Z917,Z5290,Z917,Z917⟩,⟨Z1931,(R (R Z5699 u36 36) u100 100),Z1931,Z1931⟩,⟨(R (R Z2904 u54 54) u64 64),Z6795,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4948 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1103,(R Z5422 u93 93),Z1103,Z1103⟩,⟨Z2217,Z5934,Z2217,Z2217⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7175,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z480 76),(R Z5075 u32 32),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 Z1349 28),(R (R Z5536 u93 93) u114 114),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2428,Z6248,Z2428,Z2428⟩,⟨Z3517,Z7628,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z713 7),(R Z5180 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1692 65),(R Z5635 u32 32),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2670,Z6576,Z2670,Z2670⟩,Z3735⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5330 u93 93),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u103 (R u71 Z2007 71) 103),(R Z5748 u117 117),(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨(R u57 Z2946 57),Z6816,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4421 u32 32) u36 36) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z989,(R (R Z5353 u36 36) u100 100),Z989,Z989⟩,⟨(R u103 Z2064 103),(R Z5796 u114 114),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6885,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4983 u32 32),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1149 7),(R (R Z5451 u36 36) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2271,Z6029,Z2271,Z2271⟩,⟨Z3353,Z7331,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z576 76),(R Z5113 u93 93),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R u28 (R Z1417 u12 12) 28) u32 32),(R Z5569 u93 93),(R (R u28 (R Z1417 u12 12) 28) u32 32),(R (R u28 (R Z1417 u12 12) 28) u32 32)⟩,⟨(R u57 Z2509 57),(R Z6342 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3583,Z7796,Z3583,Z3583⟩⟩,⟨⟨(R u65 Z849 65),(R Z5233 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5665 u36 36) u100 100),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2732,Z6680,Z2732,Z2732⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4907 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1021 u92 92),Z5375,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u121 Z2126 121),Z5829,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3034 57),Z6919,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z392 1),Z5007,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1233 u72 72) u87 87),(R Z5499 u117 117),(R (R Z1233 u72 72) u87 87),(R (R Z1233 u72 72) u87 87)⟩,⟨Z2325,Z6104,Z2325,Z2325⟩,⟨Z3417,Z7490,Z3417,Z3417⟩⟩,⟨⟨Z618,(R (R Z5136 u36 36) u100 100),Z618,Z618⟩,⟨(R u62 Z1509 62),(R (R (R (R Z5594 u32 32) u36 36) u100 100) u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2620,Z6400,Z2620,Z2620⟩,Z3647⟩,⟨⟨Z891,(R (R Z5256 u36 36) u100 100),Z891,Z891⟩,⟨(R Z1893 u39 39),(R (R Z5684 u36 36) u100 100),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u63 Z2836 63),Z6726,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3831⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4931 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,Z5401,Z1077,Z1077⟩,⟨Z2187,(R Z5864 u117 117),Z2187,Z2187⟩,⟨(R (R Z3123 u92 92) u128 128),Z7054,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨Z450,(R Z5047 u117 117),Z450,Z450⟩,⟨(R u28 Z1302 28),(R (R (R Z5521 u36 36) u93 93) u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u126 Z2393 126),Z6192,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3473,Z7601,Z3473,Z3473⟩⟩,⟨⟨Z664,Z5163,Z664,Z664⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z5619 u32 32) u114 114),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2657,Z6476,Z2657,Z2657⟩,Z3696⟩,⟨⟨Z940,(R Z5300 u114 114),Z940,Z940⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5705 u36 36) u100 100),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2917,Z6803,Z2917,Z2917⟩,Z3874⟩⟩,⟨⟨⟨Z247,(R (R Z4954 u36 36) u100 100),Z247,Z247⟩,⟨Z1114,(R Z5428 u93 93),Z1114,Z1114⟩,⟨Z2230,Z5964,Z2230,Z2230⟩,⟨Z3318,Z7223,Z3318,Z3318⟩⟩,⟨⟨Z484,Z5083,Z484,Z484⟩,⟨Z1379,(R Z5540 u93 93),Z1379,Z1379⟩,⟨(R (R Z2450 u79 79) u127 127),Z6268,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3527,Z7662,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z720 7),Z5190,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1700 65),(R Z5644 u32 32),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2677,Z6592,Z2677,Z2677⟩,Z3753⟩,⟨⟨Z973,(R Z5335 u93 93),Z973,Z973⟩,⟨(R u103 (R u71 Z2016 71) 103),Z5766,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨(R u121 Z2950 121),Z6837,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4105 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4441 u32 32),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z999,(R (R (R Z5357 u36 36) u100 100) u114 114),Z999,Z999⟩,⟨(R u57 Z2086 57),(R (R Z5803 u114 114) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6889,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4988 u32 32),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1205,(R Z5458 u114 114),Z1205,Z1205⟩,⟨Z2280,Z6040,Z2280,Z2280⟩,⟨Z3372,Z7397,Z3372,Z3372⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5118 u32 32),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1449,(R (R Z5577 u93 93) u117 117),Z1449,Z1449⟩,⟨(R u57 Z2518 57),Z6354,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3591,Z7828,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z856 65),(R Z5240 u32 32),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1787 u36 36) u39 39),(R (R Z5669 u36 36) u100 100),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6696,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4911,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1032,Z5382,Z1032,Z1032⟩,⟨Z2145,(R Z5838 u114 114),Z2145,Z2145⟩,⟨(R u121 Z3058 121),(R Z6933 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z410,Z5018,Z410,Z410⟩,⟨(R u57 Z1248 57),(R Z5504 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2344,Z6124,Z2344,Z2344⟩,⟨Z3425,Z7499,Z3425,Z3425⟩⟩,⟨⟨Z625,Z5146,Z625,Z625⟩,⟨(R u62 Z1520 62),(R Z5601 u32 32),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2630,Z6424,Z2630,Z2630⟩,Z3663⟩,⟨⟨Z902,Z5275,Z902,Z902⟩,⟨(R u103 Z1898 103),(R (R (R Z5689 u36 36) u100 100) u117 117),(R u103 Z1898 103),(R u103 Z1898 103)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6751,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,Z3839⟩⟩,⟨⟨⟨Z141,(R Z4939 u32 32),Z141,Z141⟩,⟨Z1082,Z5409,Z1082,Z1082⟩,⟨Z2196,Z5890,Z2196,Z2196⟩,⟨(R u126 Z3197 126),(R Z7069 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z466 u12 12),Z5057,(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R (R Z5525 u36 36) u93 93) u100 100),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u63 Z2404 63),Z6216,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3495,Z7608,Z3495,Z3495⟩⟩,⟨⟨Z696,Z5170,Z696,Z696⟩,⟨(R u1 Z1666 1),(R Z5623 u32 32),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2661,Z6500,Z2661,Z2661⟩,Z3712⟩,⟨⟨Z945,(R Z5307 u117 117),Z945,Z945⟩,⟨Z1963,Z5730,Z1963,Z1963⟩,⟨(R Z2926 u128 128),Z6807,(R Z2926 u128 128),(R Z2926 u128 128)⟩,Z3878⟩⟩,⟨⟨⟨Z270,(R Z4968 u93 93),Z270,Z270⟩,⟨(R Z1126 u94 94),(R Z5435 u32 32),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2236,Z5980,Z2236,Z2236⟩,⟨Z3322,Z7262,Z3322,Z3322⟩⟩,⟨⟨Z512,(R Z5089 u32 32),Z512,Z512⟩,⟨Z1387,(R Z5549 u93 93),Z1387,Z1387⟩,⟨Z2463,Z6284,Z2463,Z2463⟩,⟨Z3546,Z7701,Z3546,Z3546⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z5201,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1706,(R Z5650 u32 32),Z1706,Z1706⟩,⟨(R Z2692 u36 36),Z6620,(R Z2692 u36 36),(R Z2692 u36 36)⟩,Z3760⟩,⟨⟨Z977,(R (R (R Z5340 u32 32) u36 36) u100 100),Z977,Z977⟩,⟨(R u103 (R u71 Z2022 71) 103),(R (R Z5775 u114 114) u117 117),(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨(R u121 Z2954 121),Z6855,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4173 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4323 u36 36) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z982,(R Z5345 u32 32),Z982,Z982⟩,⟨Z2050,(R Z5784 u117 117),Z2050,Z2050⟩,⟨(R u121 Z2959 121),Z6870,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z293,(R (R Z4975 u93 93) u117 117),Z293,Z293⟩,⟨(R u7 Z1137 7),(R (R Z5444 u36 36) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2241,Z6008,Z2241,Z2241⟩,⟨Z3331,(R Z7294 u80 80),Z3331,Z3331⟩⟩,⟨⟨Z519,(R Z5105 u93 93),Z519,Z519⟩,⟨(R Z1392 u92 92),(R Z5557 u93 93),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2481,(R Z6304 u80 80),Z2481,Z2481⟩,⟨Z3566,Z7775,Z3566,Z3566⟩⟩,⟨⟨(R u1 Z823 1),(R Z5218 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1734 u36 36),(R (R (R Z5657 u36 36) u100 100) u114 114),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2713 u100 100) u114 114),Z6644,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3778⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4475 u36 36) u100 100),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1008,Z5364,Z1008,Z1008⟩,⟨(R u121 Z2112 121),(R Z5817 u114 114),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3021 57),Z6895,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4995 u36 36) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1221,Z5474,Z1221,Z1221⟩,⟨Z2295,Z6060,Z2295,Z2295⟩,⟨Z3385,(R Z7418 u80 80),Z3385,Z3385⟩⟩,⟨⟨Z599,(R (R Z5129 u36 36) u100 100),Z599,Z599⟩,⟨Z1461,(R (R (R Z5587 u32 32) u36 36) u100 100),Z1461,Z1461⟩,⟨(R Z2581 u54 54),Z6378,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3620,Z7849,Z3620,Z3620⟩⟩,⟨⟨Z877,(R (R Z5248 u36 36) u100 100),Z877,Z877⟩,⟨Z1805,(R (R Z5675 u36 36) u100 100),Z1805,Z1805⟩,⟨(R (R Z2821 u114 114) u117 117),Z6713,(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4916,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1049,Z5390,Z1049,Z1049⟩,⟨(R Z2162 u46 46),(R Z5848 u117 117),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u28 Z3081 28),Z6976,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5032 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1276 121),(R (R Z5513 u32 32) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2380 126),Z6152,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3446,Z7559,Z3446,Z3446⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z5153 u117 117),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R Z1574 u32 32),(R (R Z5611 u32 32) u114 114),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2637,Z6444,Z2637,Z2637⟩,Z3672⟩,⟨⟨(R Z914 u114 114),Z5283,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1924,(R (R (R Z5695 u36 36) u100 100) u114 114),Z1924,Z1924⟩,⟨Z2897,(R Z6780 u80 80),Z2897,Z2897⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4945,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R Z1100 u54 54),(R (R Z5418 u32 32) u93 93),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2207,Z5918,Z2207,Z2207⟩,⟨(R u63 Z3229 63),Z7165,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u76 Z477 76),Z5066,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u28 Z1344 28),(R (R (R Z5530 u36 36) u93 93) u100 100),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u63 Z2417 63),(R Z6236 u80 80),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3505,Z7624,Z3505,Z3505⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5176,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u1 Z1677 1),(R Z5630 u32 32),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2666,Z6524,Z2666,Z2666⟩,Z3719⟩,⟨⟨(R (R Z966 u67 67) u87 87),(R (R Z5327 u32 32) u93 93),(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨Z1974,(R Z5741 u114 114),Z1974,Z1974⟩,⟨(R u57 Z2940 57),Z6813,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4393 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z986,(R Z5349 u32 32),Z986,Z986⟩,⟨(R (R Z2055 u36 36) u39 39),Z5791,(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,⟨(R u121 Z2963 121),Z6881,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z4980 u32 32),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u7 Z1145 7),(R (R (R Z5448 u36 36) u100 100) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2248,Z6022,Z2248,Z2248⟩,⟨Z3341,Z7324,Z3341,Z3341⟩⟩,⟨⟨Z535,(R Z5110 u93 93),Z535,Z535⟩,⟨(R u28 Z1403 28),(R Z5563 u93 93),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z6328 u80 80),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3579,Z7790,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z843 65),(R Z5228 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5661 u36 36) u100 100),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R Z2717 u100 100),Z6664,(R Z2717 u100 100),(R Z2717 u100 100)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4633 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1017 u92 92),Z5370,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u121 Z2121 121),(R Z5823 u114 114),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6899,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4999 u36 36) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1230 u87 87),(R Z5488 u114 114),(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6084,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3410,(R Z7457 u80 80),Z3410,Z3410⟩⟩,⟨⟨Z609,(R (R Z5133 u36 36) u100 100),Z609,Z609⟩,⟨(R Z1471 u61 61),(R (R (R Z5591 u32 32) u36 36) u100 100),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2613,Z6394,Z2613,Z2613⟩,Z3642⟩,⟨⟨Z884,(R (R Z5253 u36 36) u100 100),Z884,Z884⟩,⟨Z1876,(R (R Z5680 u36 36) u100 100),Z1876,Z1876⟩,⟨Z2829,Z6718,Z2829,Z2829⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4921,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5398,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2183,(R (R Z5857 u114 114) u117 117),Z2183,Z2183⟩,⟨(R (R Z3119 u92 92) u128 128),Z7009,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨Z436,(R Z5042 u114 114),Z436,Z436⟩,⟨(R u28 Z1291 28),(R (R (R Z5517 u32 32) u93 93) u117 117),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u126 Z2388 126),Z6180,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3470,Z7576,Z3470,Z3470⟩⟩,⟨⟨Z654,(R Z5159 u114 114),Z654,Z654⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R Z5615 u32 32),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨Z2649,Z6460,Z2649,Z2649⟩,Z3690⟩,⟨⟨Z926,(R Z5292 u114 114),Z926,Z926⟩,⟨Z1937,(R (R Z5700 u36 36) u100 100),Z1937,Z1937⟩,⟨Z2908,Z6798,Z2908,Z2908⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4949,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,(R Z5423 u93 93),Z1105,Z1105⟩,⟨Z2223,Z5942,Z2223,Z2223⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7189 u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5076 u36 36) u100 100),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1358,(R Z5537 u93 93),Z1358,Z1358⟩,⟨(R u103 Z2429 103),Z6252,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3519,Z7630,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z714 7),(R Z5181 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1694 65),(R (R (R Z5639 u32 32) u114 114) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2671,Z6580,Z2671,Z2671⟩,Z3738⟩,⟨⟨Z970,(R Z5331 u93 93),Z970,Z970⟩,⟨(R u103 (R u71 Z2010 71) 103),Z5750,(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨(R u57 Z2947 57),Z6817,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4065 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4423 u32 32) u36 36) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z990 28),(R (R Z5354 u36 36) u100 100),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2070,Z5797,Z2070,Z2070⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6886 u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4985 u32 32) u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1182,(R (R Z5452 u36 36) u100 100),Z1182,Z1182⟩,⟨(R u76 Z2272 76),Z6030,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3355,Z7366,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z581 76),(R (R (R Z5115 u32 32) u36 36) u100 100),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 (R Z1418 u12 12) 28),(R Z5570 u93 93),(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨(R u57 Z2512 57),(R Z6344 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3585,Z7808,Z3585,Z3585⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5235 u32 32) u36 36) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R (R Z5666 u36 36) u100 100) u114 114),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2735,Z6684,Z2735,Z2735⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4908 u32 32),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1022 u92 92),(R Z5376 u114 114),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u121 Z2128 121),(R Z5832 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3046 121),Z6920,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5008 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,Z5500,Z1235,Z1235⟩,⟨Z2334,Z6108,Z2334,Z2334⟩,⟨Z3418,Z7493,Z3418,Z3418⟩⟩,⟨⟨Z620,Z5141,Z620,Z620⟩,⟨(R u62 Z1510 62),(R (R (R Z5595 u32 32) u36 36) u100 100),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2623,Z6404,Z2623,Z2623⟩,Z3649⟩,⟨⟨Z892,(R Z5262 u114 114),Z892,Z892⟩,⟨(R Z1894 u39 39),(R (R Z5685 u36 36) u100 100),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u63 Z2840 63),Z6729,(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4932,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1078,(R (R Z5404 u114 114) u117 117),Z1078,Z1078⟩,⟨Z2188,Z5866,Z2188,Z2188⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7055,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z459,Z5048,Z459,Z459⟩,⟨Z1305,(R (R (R Z5522 u36 36) u93 93) u100 100),Z1305,Z1305⟩,⟨(R u126 Z2394 126),Z6200,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3475,Z7602,Z3475,Z3475⟩⟩,⟨⟨(R Z678 u46 46),Z5165,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z5620 u32 32),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2658,Z6484,Z2658,Z2658⟩,Z3707⟩,⟨⟨Z941,(R Z5301 u114 114),Z941,Z941⟩,⟨Z1954,Z5717,Z1954,Z1954⟩,⟨Z2920,Z6804,Z2920,Z2920⟩,Z3875⟩⟩,⟨⟨⟨Z267,Z4961,Z267,Z267⟩,⟨Z1115,(R (R (R Z5431 u32 32) u36 36) u100 100),Z1115,Z1115⟩,⟨Z2232,Z5968,Z2232,Z2232⟩,⟨Z3319,Z7224,Z3319,Z3319⟩⟩,⟨⟨Z485,(R Z5084 u117 117),Z485,Z485⟩,⟨Z1381,(R Z5542 u93 93),Z1381,Z1381⟩,⟨Z2454,Z6272,Z2454,Z2454⟩,⟨Z3531,Z7679,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z722 7),(R Z5195 u32 32),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1701 65),(R Z5645 u32 32),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2679,Z6596,Z2679,Z2679⟩,Z3754⟩,⟨⟨Z974,(R (R Z5336 u93 93) u117 117),Z974,Z974⟩,⟨(R u103 (R u71 Z2018 71) 103),(R Z5768 u114 114),(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨(R u121 Z2951 121),Z6852,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4139 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4443 u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1000,(R (R Z5358 u36 36) u100 100),Z1000,Z1000⟩,⟨(R u57 Z2089 57),(R Z5804 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6890,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4989 u32 32),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1206 u32 32),Z5459,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u76 Z2281 76),(R Z6044 u80 80),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3373,(R Z7398 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),(R (R Z5123 u32 32) u117 117),(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨Z1450,(R Z5578 u93 93),Z1450,Z1450⟩,⟨(R u121 Z2547 121),Z6356,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3596,Z7832,Z3596,Z3596⟩⟩,⟨⟨Z859,(R Z5242 u32 32),Z859,Z859⟩,⟨(R (R Z1788 u36 36) u39 39),(R (R Z5670 u36 36) u100 100),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6700,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4912,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1038,Z5383,Z1038,Z1038⟩,⟨Z2151,(R (R Z5839 u114 114) u117 117),Z2151,Z2151⟩,⟨(R u121 Z3059 121),(R Z6938 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z415 65),Z5019,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1254 57),(R (R (R (R Z5509 u32 32) u36 36) u93 93) u100 100),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2345,Z6128,Z2345,Z2345⟩,⟨Z3427,Z7520,Z3427,Z3427⟩⟩,⟨⟨Z632,Z5148,Z632,Z632⟩,⟨Z1553,(R Z5603 u32 32),Z1553,Z1553⟩,⟨Z2632,Z6428,Z2632,Z2632⟩,Z3665⟩,⟨⟨Z904,Z5277,Z904,Z904⟩,⟨(R u103 Z1899 103),(R (R Z5690 u36 36) u100 100),(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨Z2878,Z6762,Z2878,Z2878⟩,Z3841⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4940 u36 36) u100 100),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1087,Z5410,Z1087,Z1087⟩,⟨Z2198,(R Z5894 u80 80),Z2198,Z2198⟩,⟨(R u126 Z3198 126),(R Z7074 u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z467 76),(R Z5059 u93 93),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R (R (R Z5526 u36 36) u93 93) u100 100) u114 114),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u63 Z2407 63),Z6224,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3498,Z7616,Z3498,Z3498⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5172 u114 114),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u1 Z1669 1),(R Z5625 u32 32),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2662,Z6508,Z2662,Z2662⟩,Z3713⟩,⟨⟨Z947,(R Z5308 u117 117),Z947,Z947⟩,⟨Z1969,Z5736,Z1969,Z1969⟩,⟨(R Z2928 u128 128),Z6809,(R Z2928 u128 128),(R Z2928 u128 128)⟩,Z3879⟩⟩,⟨⟨⟨Z271,(R Z4969 u93 93),Z271,Z271⟩,⟨(R Z1127 u94 94),(R (R Z5437 u32 32) u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2237,Z5984,Z2237,Z2237⟩,⟨Z3324,Z7264,Z3324,Z3324⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z5090 u36 36) u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1388 u92 92),(R Z5551 u93 93),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2472,Z6288,Z2472,Z2472⟩,⟨Z3547,Z7724,Z3547,Z3547⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z5202 u114 114),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1712,(R (R Z5653 u36 36) u100 100),Z1712,Z1712⟩,⟨Z2697,Z6622,Z2697,Z2697⟩,Z3762⟩,⟨⟨(R u28 Z978 28),(R Z5341 u32 32),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u103 (R u71 Z2023 71) 103),(R Z5776 u114 114),(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨(R u121 Z2955 121),Z6857,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4181⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4369 u32 32) u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z983,(R (R Z5346 u32 32) u114 114),Z983,Z983⟩,⟨(R (R Z2052 u36 36) u39 39),Z5786,(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨(R u121 Z2960 121),Z6872,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z4976 u93 93),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u7 Z1139 7),(R (R Z5445 u36 36) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2242,Z6012,Z2242,Z2242⟩,⟨Z3335,(R Z7299 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z522 76),(R Z5106 u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1393,(R Z5559 u93 93),Z1393,Z1393⟩,⟨Z2491,(R Z6308 u80 80),Z2491,Z2491⟩,⟨Z3570,Z7779,Z3570,Z3570⟩⟩,⟨⟨(R u1 Z828 1),Z5219,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1735 u36 36),(R (R Z5658 u36 36) u100 100),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2714 u114 114),Z6648,(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z3780⟩⟩,⟨⟨⟨Z35,(R (R Z4487 u36 36) u100 100),Z35,Z35⟩,⟨Z1009,Z5366,Z1009,Z1009⟩,⟨(R u121 Z2115 121),Z5818,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3022 57),Z6896,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4996 u36 36) u100 100) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1223,Z5479,Z1223,Z1223⟩,⟨Z2306,Z6068,Z2306,Z2306⟩,⟨Z3386,(R Z7419 u80 80),Z3386,Z3386⟩⟩,⟨⟨Z602,(R (R Z5130 u36 36) u100 100),Z602,Z602⟩,⟨Z1464,(R (R (R Z5588 u32 32) u36 36) u100 100),Z1464,Z1464⟩,⟨(R Z2582 u54 54),Z6380,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3632,Z7851,Z3632,Z3632⟩⟩,⟨⟨Z879,(R (R Z5249 u36 36) u100 100),Z879,Z879⟩,⟨(R u103 Z1808 103),(R (R (R Z5676 u36 36) u100 100) u117 117),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2825,Z6715,Z2825,Z2825⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4917 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),Z5392,(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨Z2164,(R (R Z5853 u114 114) u117 117),Z2164,Z2164⟩,⟨(R u28 Z3091 28),Z6987,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u65 Z428 65),(R Z5036 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1277 121),(R (R Z5514 u32 32) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2382 126),Z6168,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3456,Z7562,Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),Z5154,(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5612 u32 32),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2643,Z6448,Z2643,Z2643⟩,Z3675⟩,⟨⟨(R Z915 u114 114),Z5285,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1925,(R (R (R Z5696 u36 36) u100 100) u114 114),Z1925,Z1925⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6791 u80 80),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,Z3861⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4946 u114 114),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1101 u54 54),(R (R (R Z5419 u36 36) u93 93) u100 100),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2210,Z5926,Z2210,Z2210⟩,⟨(R u63 Z3230 63),Z7170,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u76 Z478 76),Z5071,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z1346 28),(R Z5533 u93 93),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u63 Z2420 63),Z6240,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3506,Z7625,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z707 7),(R Z5178 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1678 1),(R (R Z5632 u32 32) u114 114),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2667,Z6532,Z2667,Z2667⟩,Z3722⟩,⟨⟨(R Z967 u67 67),(R (R (R Z5328 u36 36) u93 93) u100 100),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1975,Z5744,Z1975,Z1975⟩,⟨(R u57 Z2941 57),Z6814,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4405 u93 93) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u28 Z987 28),(R Z5350 u32 32),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u103 Z2058 103),(R Z5792 u117 117),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u121 Z2964 121),Z6883,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4981 u32 32),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1146 7),(R (R Z5449 u36 36) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2254,Z6024,Z2254,Z2254⟩,⟨Z3351,Z7326,Z3351,Z3351⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R Z5111 u93 93) u117 117),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u28 Z1409 28),(R (R Z5566 u93 93) u114 114),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z6332 u80 80),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3581,Z7792,Z3581,Z3581⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5229 u93 93) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1760 u100 100),(R (R Z5663 u36 36) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2718 u100 100) u114 114),Z6668,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4904,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1018 u92 92),Z5371,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u121 Z2123 121),(R (R Z5824 u114 114) u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3032 57),Z6900,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z387,(R (R Z5000 u36 36) u100 100),Z387,Z387⟩,⟨(R (R Z1231 u72 72) u87 87),(R (R Z5495 u114 114) u117 117),(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6092,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3412,(R Z7484 u80 80),Z3412,Z3412⟩⟩,⟨⟨Z612,(R (R (R Z5134 u36 36) u100 100) u117 117),Z612,Z612⟩,⟨(R Z1472 u61 61),(R (R (R (R Z5592 u32 32) u36 36) u100 100) u114 114),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2616,Z6396,Z2616,Z2616⟩,Z3644⟩,⟨⟨Z885,(R (R (R Z5254 u36 36) u100 100) u117 117),Z885,Z885⟩,⟨Z1879,(R (R (R Z5681 u36 36) u100 100) u114 114),Z1879,Z1879⟩,⟨(R u63 Z2830 63),Z6723,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4924 u32 32),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R Z5399 u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2185,(R (R Z5858 u114 114) u117 117),Z2185,Z2185⟩,⟨(R (R Z3120 u92 92) u128 128),Z7032,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z440,(R (R Z5043 u114 114) u117 117),Z440,Z440⟩,⟨(R u28 Z1299 28),(R (R Z5518 u32 32) u93 93),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u126 Z2390 126),Z6184,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3471,Z7585,Z3471,Z3471⟩⟩,⟨⟨Z657,(R Z5161 u117 117),Z657,Z657⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5617 u32 32),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2652,Z6468,Z2652,Z2652⟩,Z3691⟩,⟨⟨Z935,(R Z5294 u117 117),Z935,Z935⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R (R Z5702 u36 36) u100 100) u117 117),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2911,Z6799,Z2911,Z2911⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4950,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1106,(R Z5426 u93 93),Z1106,Z1106⟩,⟨Z2224,Z5950,Z2224,Z2224⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7200 u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z482 76),Z5081,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1367,(R (R Z5538 u93 93) u117 117),Z1367,Z1367⟩,⟨(R u103 Z2432 103),Z6260,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3521,Z7632,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z716 7),Z5184,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),(R (R Z5641 u32 32) u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2673,Z6584,Z2673,Z2673⟩,Z3739⟩,⟨⟨Z971,(R Z5333 u93 93),Z971,Z971⟩,⟨(R u103 (R u71 Z2012 71) 103),(R Z5755 u114 114),(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6825,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4425 u32 32),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z993,(R (R Z5355 u36 36) u100 100),Z993,Z993⟩,⟨(R (R Z2082 u72 72) u100 100),Z5800,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6887,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4986 u32 32),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1195,Z5455,Z1195,Z1195⟩,⟨(R u76 Z2275 76),Z6032,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3357,Z7372,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z587 76),(R Z5116 u32 32),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R (R Z5573 u93 93) u114 114) u117 117),(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R u28 (R Z1419 u12 12) 28) u32 32)⟩,⟨(R u57 Z2515 57),(R Z6348 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3586,Z7810,Z3586,Z3586⟩⟩,⟨⟨(R u65 Z853 65),(R Z5237 u32 32),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1765,(R (R Z5667 u36 36) u100 100),Z1765,Z1765⟩,⟨Z2738,Z6688,Z2738,Z2738⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4909 u36 36) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,Z5377,Z1023,Z1023⟩,⟨Z2131,(R Z5833 u117 117),Z2131,Z2131⟩,⟨(R u121 Z3047 121),Z6924,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z404 1),Z5010,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u57 Z1239 57),Z5501,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2336,(R Z6112 u80 80),Z2336,Z2336⟩,⟨Z3422,Z7496,Z3422,Z3422⟩⟩,⟨⟨Z621,Z5143,Z621,Z621⟩,⟨(R u62 Z1518 62),(R (R (R Z5596 u32 32) u36 36) u100 100),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2625,Z6408,Z2625,Z2625⟩,Z3651⟩,⟨⟨Z895,(R Z5271 u114 114),Z895,Z895⟩,⟨(R Z1895 u39 39),(R (R (R Z5687 u36 36) u100 100) u114 114),(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨(R Z2848 u39 39),Z6732,(R Z2848 u39 39),(R Z2848 u39 39)⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4933 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,(R Z5405 u114 114),Z1079,Z1079⟩,⟨Z2189,(R Z5869 u117 117),Z2189,Z2189⟩,⟨(R u62 Z3190 62),Z7060,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z460,(R Z5052 u117 117),Z460,Z460⟩,⟨Z1313,(R (R (R Z5523 u36 36) u93 93) u100 100),Z1313,Z1313⟩,⟨Z2401,Z6208,Z2401,Z2401⟩,⟨Z3488,Z7603,Z3488,Z3488⟩⟩,⟨⟨Z683,Z5167,Z683,Z683⟩,⟨Z1659,(R (R Z5621 u32 32) u117 117),Z1659,Z1659⟩,⟨Z2659,Z6488,Z2659,Z2659⟩,Z3708⟩,⟨⟨Z942,(R Z5303 u117 117),Z942,Z942⟩,⟨Z1957,Z5723,Z1957,Z1957⟩,⟨Z2923,Z6805,Z2923,Z2923⟩,Z3876⟩⟩,⟨⟨⟨Z268,(R (R Z4966 u32 32) u93 93),Z268,Z268⟩,⟨Z1118,(R Z5432 u32 32),Z1118,Z1118⟩,⟨Z2233,(R Z5972 u80 80),Z2233,Z2233⟩,⟨Z3320,Z7225,Z3320,Z3320⟩⟩,⟨⟨Z491,Z5085,Z491,Z491⟩,⟨Z1384,(R (R Z5545 u93 93) u114 114),Z1384,Z1384⟩,⟨Z2459,Z6276,Z2459,Z2459⟩,⟨Z3534,Z7683,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5196 u36 36) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),(R (R Z5647 u32 32) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2681,Z6600,Z2681,Z2681⟩,Z3756⟩,⟨⟨(R u28 Z975 28),(R Z5337 u93 93),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u103 (R u71 Z2019 71) 103),Z5772,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨(R u121 Z2952 121),Z6853,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4141 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4453 u32 32) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1002,(R (R (R Z5359 u36 36) u100 100) u117 117),Z1002,Z1002⟩,⟨(R u57 Z2095 57),Z5808,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3018,Z6892,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4991 u36 36) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1207 u32 32),(R Z5460 u117 117),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u76 Z2284 76),Z6048,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3375,(R Z7411 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5125 u32 32),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1455,(R (R Z5581 u93 93) u117 117),Z1455,Z1455⟩,⟨(R u121 Z2548 121),Z6360,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3606,Z7842,Z3606,Z3606⟩⟩,⟨⟨Z864,(R (R Z5243 u32 32) u117 117),Z864,Z864⟩,⟨(R (R Z1790 u36 36) u39 39),(R (R Z5672 u36 36) u100 100),(R (R Z1790 u36 36) u39 39),(R (R Z1790 u36 36) u39 39)⟩,⟨(R u126 Z2812 126),Z6704,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4913,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1044,(R Z5384 u114 114),Z1044,Z1044⟩,⟨(R Z2157 u46 46),(R Z5840 u114 114),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z3060 121),(R Z6939 u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z418 65),Z5024,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1265 121),(R (R Z5510 u32 32) u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2346,Z6136,Z2346,Z2346⟩,⟨Z3428,Z7535,Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),Z5150,(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨(R u63 Z1566 63),(R Z5605 u32 32),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2633,Z6432,Z2633,Z2633⟩,Z3668⟩,⟨⟨Z907,Z5278,Z907,Z907⟩,⟨Z1902,(R (R Z5691 u36 36) u100 100),Z1902,Z1902⟩,⟨Z2884,(R Z6764 u80 80),Z2884,Z2884⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4941,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1088,(R Z5412 u117 117),Z1088,Z1088⟩,⟨Z2200,Z5898,Z2200,Z2200⟩,⟨(R u126 Z3207 126),Z7104,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z469 76),(R Z5060 u32 32),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1339 u94 94),(R (R (R Z5527 u36 36) u93 93) u100 100),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2408,Z6226,Z2408,Z2408⟩,⟨Z3500,Z7619,Z3500,Z3500⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5173,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u1 Z1672 1),(R Z5627 u32 32),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2663,Z6512,Z2663,Z2663⟩,Z3715⟩,⟨⟨Z952,(R Z5314 u32 32),Z952,Z952⟩,⟨Z1971,(R Z5738 u114 114),Z1971,Z1971⟩,⟨(R Z2929 u128 128),Z6810,(R Z2929 u128 128),(R Z2929 u128 128)⟩,Z3880⟩⟩,⟨⟨⟨Z290,(R Z4971 u93 93),Z290,Z290⟩,⟨(R Z1128 u94 94),(R (R Z5439 u32 32) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2238,Z5988,Z2238,Z2238⟩,⟨Z3325,Z7267,Z3325,Z3325⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z5102 u32 32) u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1389 u92 92),(R Z5552 u93 93),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6292,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3548,Z7728,Z3548,Z3548⟩⟩,⟨⟨Z811,Z5206,Z811,Z811⟩,⟨Z1720,(R (R Z5654 u36 36) u100 100),Z1720,Z1720⟩,⟨Z2699,Z6628,Z2699,Z2699⟩,Z3763⟩,⟨⟨(R u28 Z979 28),(R Z5342 u32 32),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u103 Z2024 103),(R Z5777 u114 114),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u121 Z2956 121),Z6858,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4183⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4377 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u28 Z984 28),(R Z5347 u32 32),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R Z2053 u36 36) u39 39),Z5789,(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,⟨(R u121 Z2961 121),Z6879,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4977 u93 93),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u7 Z1141 7),(R (R Z5446 u36 36) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2243,Z6016,Z2243,Z2243⟩,⟨Z3337,Z7307,Z3337,Z3337⟩⟩,⟨⟨(R u76 Z523 76),(R Z5108 u93 93),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u28 Z1396 28),(R Z5561 u93 93),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R Z2501 u128 128),(R Z6316 u80 80),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3574,Z7781,Z3574,Z3574⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5222 u32 32) u93 93),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1743,(R (R (R Z5659 u36 36) u100 100) u117 117),Z1743,Z1743⟩,⟨(R (R Z2715 u100 100) u114 114),Z6652,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4495 u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1012,(R Z5367 u114 114),Z1012,Z1012⟩,⟨(R u121 Z2117 121),(R Z5819 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6897,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4997 u36 36) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1226,Z5483,Z1226,Z1226⟩,⟨Z2310,Z6076,Z2310,Z2310⟩,⟨Z3388,(R Z7421 u80 80),Z3388,Z3388⟩⟩,⟨⟨Z605,(R (R Z5131 u36 36) u100 100),Z605,Z605⟩,⟨(R Z1469 u61 61),(R (R (R Z5589 u32 32) u36 36) u100 100),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2585 u54 54),Z6384,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3637,Z7852,Z3637,Z3637⟩⟩,⟨⟨Z882,(R (R Z5251 u36 36) u100 100),Z882,Z882⟩,⟨(R (R Z1815 u67 67) u100 100),(R (R Z5677 u36 36) u100 100),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2826,(R Z6716 u80 80),Z2826,Z2826⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4918,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5393 u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2173,(R Z5854 u114 114),Z2173,Z2173⟩,⟨(R Z3092 u64 64),Z7005,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5038 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1288,(R (R (R Z5515 u32 32) u93 93) u114 114),Z1288,Z1288⟩,⟨(R u126 Z2384 126),Z6172,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3458,Z7564,Z3458,Z3458⟩⟩,⟨⟨Z652,Z5155,Z652,Z652⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R Z5613 u32 32) u117 117),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127)⟩,⟨Z2646,Z6452,Z2646,Z2646⟩,Z3677⟩,⟨⟨(R Z916 u114 114),Z5287,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1928,(R (R (R Z5698 u36 36) u100 100) u117 117),Z1928,Z1928⟩,⟨(R (R Z2900 u54 54) u64 64),Z6793,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z3862⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),Z4947,(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R Z1102 u54 54),(R Z5420 u93 93),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2212,Z5930,Z2212,Z2212⟩,⟨(R u63 Z3231 63),Z7172,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u76 Z479 76),(R Z5074 u93 93),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 Z1347 28),(R Z5534 u93 93),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2423 u39 39),Z6244,(R Z2423 u39 39),(R Z2423 u39 39)⟩,⟨Z3509,Z7627,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5179 u114 114) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1689 65),(R (R Z5634 u32 32) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2668,Z6572,Z2668,Z2668⟩,Z3733⟩,⟨⟨(R (R Z968 u67 67) u87 87),(R Z5329 u93 93),(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨Z1976,Z5745,Z1976,Z1976⟩,⟨(R u57 Z2945 57),Z6815,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4407 u93 93) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u28 Z988 28),(R (R Z5352 u36 36) u100 100),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u103 Z2059 103),Z5794,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6884,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4982 u32 32),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5450 u36 36) u100 100) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2269,Z6028,Z2269,Z2269⟩,⟨Z3352,Z7327,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z574 76),(R Z5112 u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R u28 (R Z1415 u12 12) 28) u32 32),(R Z5567 u93 93),(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R u28 (R Z1415 u12 12) 28) u32 32)⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z6340 u80 80),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3582,Z7795,Z3582,Z3582⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5231 u93 93) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5664 u36 36) u100 100),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2731,Z6672,Z2731,Z2731⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4905,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1020 u92 92),Z5373,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u121 Z2125 121),(R Z5828 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3033 57),Z6918,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z389 1),Z5005,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1232 u72 72) u87 87),(R Z5496 u114 114),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6100,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3413,(R Z7488 u80 80),Z3413,Z3413⟩⟩,⟨⟨Z615,(R (R Z5135 u36 36) u100 100),Z615,Z615⟩,⟨(R u62 Z1507 62),(R (R (R Z5593 u32 32) u36 36) u100 100),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2619,Z6398,Z2619,Z2619⟩,Z3645⟩,⟨⟨Z887,(R (R Z5255 u36 36) u100 100),Z887,Z887⟩,⟨Z1888,(R (R (R Z5683 u36 36) u100 100) u117 117),Z1888,Z1888⟩,⟨(R u63 Z2834 63),Z6725,(R u63 Z2834 63),(R u63 Z2834 63)⟩,Z3830⟩⟩,⟨⟨⟨Z87,(R (R Z4925 u36 36) u100 100),Z87,Z87⟩,⟨Z1076,Z5400,Z1076,Z1076⟩,⟨Z2186,(R Z5863 u117 117),Z2186,Z2186⟩,⟨(R Z3121 u92 92),Z7036,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z446,(R Z5044 u114 114),Z446,Z446⟩,⟨(R u28 Z1300 28),(R (R Z5519 u32 32) u93 93),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u126 Z2391 126),Z6188,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3472,Z7586,Z3472,Z3472⟩⟩,⟨⟨Z663,Z5162,Z663,Z663⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R Z5618 u32 32),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2655,Z6472,Z2655,Z2655⟩,Z3694⟩,⟨⟨Z938,(R (R Z5299 u114 114) u117 117),Z938,Z938⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R (R Z5703 u36 36) u100 100) u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2914,Z6801,Z2914,Z2914⟩,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4953 u32 32),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R (R Z5427 u93 93) u117 117),Z1108,Z1108⟩,⟨Z2226,Z5956,Z2226,Z2226⟩,⟨Z3317,Z7220,Z3317,Z3317⟩⟩,⟨⟨Z483,(R Z5082 u114 114),Z483,Z483⟩,⟨Z1378,(R Z5539 u93 93),Z1378,Z1378⟩,⟨(R u103 Z2438 103),Z6264,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3524,Z7659,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z719 7),(R Z5188 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1698 65),(R (R Z5643 u32 32) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2675,Z6588,Z2675,Z2675⟩,Z3741⟩,⟨⟨(R u28 Z972 28),(R (R Z5334 u93 93) u114 114),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u103 (R u71 Z2013 71) 103),Z5759,(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨(R u121 Z2949 121),Z6827,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4427 u32 32),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z997,(R (R Z5356 u36 36) u100 100),Z997,Z997⟩,⟨Z2083,(R Z5802 u114 114),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6888,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),(R (R Z4987 u32 32) u117 117),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R Z1203 u32 32),Z5456,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u76 Z2278 76),Z6036,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3359,Z7393,Z3359,Z3359⟩⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),(R Z5117 u32 32),(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨(R (R u28 (R Z1420 u12 12) 28) u32 32),(R (R Z5574 u93 93) u114 114),(R (R u28 (R Z1420 u12 12) 28) u32 32),(R (R u28 (R Z1420 u12 12) 28) u32 32)⟩,⟨(R u57 Z2516 57),Z6352,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3589,Z7813,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z854 65),(R Z5238 u32 32),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1779,(R (R (R Z5668 u36 36) u100 100) u117 117),Z1779,Z1779⟩,⟨(R (R Z2740 u54 54) u61 61),Z6694,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4910,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1025,Z5379,Z1025,Z1025⟩,⟨Z2136,Z5835,Z2136,Z2136⟩,⟨(R u121 Z3048 121),(R Z6932 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z405 1),Z5016,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1242 57),(R Z5503 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2342,Z6120,Z2342,Z2342⟩,⟨Z3424,Z7498,Z3424,Z3424⟩⟩,⟨⟨Z623,Z5145,Z623,Z623⟩,⟨(R u62 Z1519 62),(R Z5599 u32 32),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2629,Z6416,Z2629,Z2629⟩,Z3661⟩,⟨⟨Z901,Z5274,Z901,Z901⟩,⟨(R Z1897 u39 39),(R (R Z5688 u36 36) u100 100),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R u103 Z2857 103),(R Z6733 u80 80),(R u103 Z2857 103),(R u103 Z2857 103)⟩,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4935,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1081,(R Z5408 u117 117),Z1081,Z1081⟩,⟨Z2194,Z5878,Z2194,Z2194⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R Z7068 u80 80),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z461 u12 12),Z5054,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1322,(R (R (R Z5524 u36 36) u93 93) u100 100),Z1322,Z1322⟩,⟨Z2402,Z6212,Z2402,Z2402⟩,⟨Z3489,Z7607,Z3489,Z3489⟩⟩,⟨⟨Z687,(R Z5168 u117 117),Z687,Z687⟩,⟨(R u1 Z1663 1),(R Z5622 u32 32),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2660,Z6492,Z2660,Z2660⟩,Z3710⟩,⟨⟨Z943,Z5305,Z943,Z943⟩,⟨Z1961,Z5725,Z1961,Z1961⟩,⟨(R Z2925 u128 128),Z6806,(R Z2925 u128 128),(R Z2925 u128 128)⟩,Z3877⟩⟩,⟨⟨⟨Z269,(R (R (R Z4967 u36 36) u93 93) u100 100),Z269,Z269⟩,⟨(R Z1124 u94 94),(R Z5433 u32 32),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2235,Z5976,Z2235,Z2235⟩,⟨Z3321,Z7261,Z3321,Z3321⟩⟩,⟨⟨Z493,Z5086,Z493,Z493⟩,⟨Z1386,(R Z5548 u93 93),Z1386,Z1386⟩,⟨Z2461,Z6280,Z2461,Z2461⟩,⟨Z3545,Z7687,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z725 7),Z5199,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1704 65),(R (R Z5648 u32 32) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2684,Z6604,Z2684,Z2684⟩,Z3759⟩,⟨⟨Z976,(R Z5338 u93 93),Z976,Z976⟩,⟨(R u103 (R u71 Z2021 71) 103),(R Z5774 u114 114),(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨(R u121 Z2953 121),Z6854,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4143 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4457 u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1003,(R (R Z5360 u36 36) u100 100),Z1003,Z1003⟩,⟨(R u57 Z2097 57),Z5809,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6893,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4992 u36 36) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1208 u32 32),Z5470,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u76 Z2287 76),Z6052,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3382,(R Z7415 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),(R (R Z5127 u36 36) u100 100),(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨Z1458,(R (R Z5582 u93 93) u117 117),Z1458,Z1458⟩,⟨Z2563,Z6368,Z2563,Z2563⟩,⟨Z3610,Z7844,Z3610,Z3610⟩⟩,⟨⟨Z873,(R Z5245 u32 32),Z873,Z873⟩,⟨(R Z1791 u39 39),(R (R Z5673 u36 36) u100 100),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u126 Z2813 126),Z6708,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4914,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1046,Z5385,Z1046,Z1046⟩,⟨(R Z2159 u46 46),Z5844,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3071,Z6946,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z422 65),Z5027,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1270 121),(R (R Z5511 u32 32) u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2347,Z6144,Z2347,Z2347⟩,⟨Z3430,Z7538,Z3430,Z3430⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5151 u114 114),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u63 Z1568 63),(R Z5608 u32 32),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2634,Z6436,Z2634,Z2634⟩,Z3670⟩,⟨⟨(R Z912 u114 114),(R Z5279 u114 114),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u103 Z1908 103),(R (R (R Z5693 u36 36) u100 100) u114 114),(R u103 Z1908 103),(R u103 Z1908 103)⟩,⟨Z2885,Z6767,Z2885,Z2885⟩,Z3858⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4942,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1097,(R Z5413 u117 117),Z1097,Z1097⟩,⟨Z2204,Z5902,Z2204,Z2204⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7141,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5061 u36 36) u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R (R (R Z5528 u36 36) u93 93) u100 100) u117 117),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u63 Z2411 63),Z6228,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3501,Z7621,Z3501,Z3501⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5174 u117 117),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u1 Z1674 1),(R (R Z5628 u32 32) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2664,Z6516,Z2664,Z2664⟩,Z3716⟩,⟨⟨Z958,(R (R Z5315 u36 36) u100 100),Z958,Z958⟩,⟨Z1972,(R (R Z5739 u114 114) u117 117),Z1972,Z1972⟩,⟨(R Z2930 u128 128),Z6811,(R Z2930 u128 128),(R Z2930 u128 128)⟩,Z3881⟩⟩,⟨⟨⟨Z291,(R Z4972 u93 93),Z291,Z291⟩,⟨(R u7 Z1132 7),(R Z5441 u32 32),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2239,Z5996,Z2239,Z2239⟩,⟨Z3326,Z7292,Z3326,Z3326⟩⟩,⟨⟨(R Z517 u12 12),(R (R (R Z5103 u36 36) u93 93) u100 100),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1390 u92 92),(R (R Z5553 u93 93) u114 114),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6296 u80 80),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3550,Z7730,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z814 1),(R Z5209 u32 32),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1729,(R (R Z5655 u36 36) u100 100),Z1729,Z1729⟩,⟨Z2701,Z6632,Z2701,Z2701⟩,Z3775⟩,⟨⟨Z980,(R Z5343 u32 32),Z980,Z980⟩,⟨Z2030,Z5781,Z2030,Z2030⟩,⟨(R u121 Z2957 121),Z6867,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4319 u32 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36392 ok36392)
