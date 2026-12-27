import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s22224 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8486457135990288580660) (lf 155653) (lf 155653)) (node (lf 90068884478223274941366282) (lf 1130517867088445482) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 9224362949183415074970) (lf 981868290979348504)) (node (node (lf 112711552868493) (lf 8043699256020504772672) (lf 112711552868493) (lf 112711552868493)) (node (lf 34638576050203) (lf 7969876220142187741192) (lf 34638576050203) (lf 34638576050203)) (lf 925797) (lf 126452897726536)) (node (node (lf 10256777031044749778962) (lf 8855473100950141190230) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 5436416009) (lf 7674611231267590848538) (lf 5436416009) (lf 5436416009)) (lf 1900760) (lf 131950456062064)) (node (node (lf 4228128799) (lf 1130511268542185492) (lf 4228128799) (lf 4228128799)) (lf 14430150867) (lf 3506491) (lf 85769021095964))) (node (node (node (lf 1597575) (lf 1035926877187637300) (lf 1597575) (lf 1597575)) (node (lf 97318390243469) (lf 1130522266477199422) (lf 97318390243469) (lf 97318390243469)) (lf 105785658228184424664121374) (lf 837764098019508268)) (node (node (lf 86871083401350) (lf 981890278594658368) (lf 86871083401350) (lf 86871083401350)) (node (lf 96114251527134608856825886) (lf 7453178237092054122508) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 69826438324271) (lf 116557293060180)) (node (node (lf 1677893641) (lf 1080987063388291168) (lf 1677893641) (lf 1677893641)) (node (lf 99740291233317385788735498) (lf 8191237165519779430438) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3318163) (lf 810731502924365848)) (node (node (lf 53330676293657) (lf 1130531059885998102) (lf 53330676293657) (lf 53330676293657)) (lf 990910679573217428) (lf 3342673) (lf 8043618180232095678508))) (node (node (node (lf 13221568645) (lf 864793390150582330) (lf 13221568645) (lf 13221568645)) (node (lf 62126769446957) (lf 1130534362850115672) (lf 62126769446957) (lf 62126769446957)) (lf 123709958062288) (lf 963872580610506763)) (node (node (lf 14027202705) (lf 1080969472141819968) (lf 14027202705) (lf 14027202705)) (node (lf 5033730115) (lf 7010528441314304147476) (lf 5033730115) (lf 5033730115)) (lf 132507191877809) (lf 1008926169741606923)) (node (node (lf 50029725442067) (lf 1130496974085505032) (lf 50029725442067) (lf 50029725442067)) (node (lf 121509793800333) (lf 8560172060188781084734) (lf 121509793800333) (lf 121509793800333)) (lf 3244303) (lf 83569595187224)) (node (node (lf 1351717) (lf 138000118136864) (lf 1351717) (lf 1351717)) (lf 53332287348821) (lf 3408225) (lf 8265105209906579554348))) (node (node (node (lf 684626317392527492) (lf 981886980462428218) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12550840499) (lf 8191029983444245594120) (lf 12550840499) (lf 12550840499)) (lf 1108016365720846502) (lf 1008911878707740736)) (node (node (lf 99516071190675) (lf 131949851967560) (lf 99516071190675) (lf 99516071190675)) (node (lf 112163408068740) (lf 8781397859094644441110) (lf 112163408068740) (lf 112163408068740)) (lf 1859763) (lf 1080987063388209163)) (node (node (lf 18143888236557) (lf 1130500272888872972) (lf 18143888236557) (lf 18143888236557)) (lf 62128917192777) (lf 3277089) (lf 1080947480969642008)) (node (node (lf 11879620745) (lf 1130531060825522212) (lf 11879620745) (lf 11879620745)) (lf 123709622493337) (lf 3359103) (lf 7896071253637961613364)))) (node (node (node (node (lf 286739) (lf 8043744285419708792884) (lf 286739) (lf 286739)) (node (lf 102266125508746) (lf 1130534359763107882) (lf 102266125508746) (lf 102266125508746)) (lf 14832853149) (lf 1035911486239457304)) (node (node (lf 7526974222789667537028) (lf 8265096213702441074752) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105015911211163) (lf 8191291192222633558024) (lf 105015911211163) (lf 105015911211163)) (lf 827437) (lf 954875280248963148)) (node (node (lf 963857191877664902) (lf 1008926171754922074) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 44535120437257) (lf 855777391849848864) (lf 44535120437257) (lf 44535120437257)) (lf 2048220) (lf 6641602569237720039448)) (node (node (lf 6375858207) (lf 1130534358286712852) (lf 6375858207) (lf 6375858207)) (lf 14430134419) (lf 3350935) (lf 85769021325340))) (node (node (node (lf 1335443) (lf 1035926877456089140) (lf 1335443) (lf 1335443)) (node (lf 96768634421388) (lf 1130517868833275972) (lf 96768634421388) (lf 96768634421388)) (lf 123160269373598) (lf 1035922481355735084)) (node (node (lf 5435957261) (lf 981890280339488832) (lf 5435957261) (lf 5435957261)) (node (lf 12819316894) (lf 7010528436916257636364) (lf 12819316894) (lf 12819316894)) (lf 16108085478) (lf 1080980467862077524)) (node (node (lf 5972959257) (lf 131948912394340) (lf 5972959257) (lf 5972959257)) (node (lf 112163810721930) (lf 8560289140584953397286) (lf 112163810721930) (lf 112163810721930)) (lf 3178761) (lf 837753098406936600)) (node (node (lf 87046201075363972919787536) (lf 1130494776270176282) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 1761367) (lf 3539285) (lf 864785691287486508))) (node (node (node (lf 11074183301) (lf 1008908577555415098) (lf 11074183301) (lf 11074183301)) (node (lf 11216124835161333678096) (lf 5682227753418909384712) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 6778806309) (lf 1008908580441292858)) (node (node (lf 1812127763) (lf 1008923970718318664) (lf 1812127763) (lf 1812127763)) (node (lf 15235375299) (lf 792716001010778134) (lf 15235375299) (lf 15235375299)) (lf 132507124760752) (lf 1035947770391609434)) (node (node (lf 85231410240267290920763402) (lf 1130514566271811592) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 663631) (lf 8560226106682844512324) (lf 663631) (lf 663631)) (lf 3162391) (lf 8855355973274968883224)) (node (node (lf 12148121765) (lf 138002265882656) (lf 12148121765) (lf 12148121765)) (lf 53332287348761) (lf 3506539) (lf 981879283478380588))) (node (node (node (lf 352267) (lf 102261695742010) (lf 352267) (lf 352267)) (node (lf 3557072917) (lf 855758700152094728) (lf 3557072917) (lf 3557072917)) (lf 16175145191) (lf 1035933476472012864)) (node (node (lf 99516071190661) (lf 8265105231896812109908) (lf 99516071190661) (lf 99516071190661)) (node (lf 6912925769) (lf 8781505945485701529622) (lf 6912925769) (lf 6912925769)) (lf 8523800679) (lf 126450683117579)) (node (node (lf 1279038238836817932) (lf 1130517865075179532) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 132506252353741) (lf 3227943) (lf 774704904928591900)) (node (node (lf 96768164659336) (lf 1130507971215212582) (lf 96768164659336) (lf 96768164659336)) (lf 1794139) (lf 3506559) (lf 8855301945472603127860)))) (node (node (node (node (lf 1106053) (lf 8855401024664405458996) (lf 1106053) (lf 1106053)) (node (lf 26941055131685) (lf 1130517867491098672) (lf 26941055131685) (lf 26941055131685)) (lf 14832804045) (lf 83572212875288)) (node (node (lf 385035) (lf 954868682575216704) (lf 385035) (lf 385035)) (node (lf 1564735) (lf 8560289124092278980616) (lf 1564735) (lf 1564735)) (lf 69826572574827) (lf 1008918473160097803)) (node (node (lf 13745439023113) (lf 119855223963738) (lf 13745439023113) (lf 13745439023113)) (node (lf 58829174317131) (lf 1071961172301299744) (lf 58829174317131) (lf 58829174317131)) (lf 1720444884563509310) (lf 774702705502683160)) (node (node (lf 12819095703) (lf 1130494776001740822) (lf 12819095703) (lf 12819095703)) (lf 1531270608053633044) (lf 3227975) (lf 7822230229749414133804))) (node (node (node (lf 872488965) (lf 1080962875072053300) (lf 872488965) (lf 872488965)) (node (lf 7449485359) (lf 1130517869235929162) (lf 7449485359) (lf 7449485359)) (lf 53332689952801) (lf 98965106786356)) (node (node (lf 3288604689) (lf 1035933474257403968) (lf 3288604689) (lf 3288604689)) (node (lf 35738356162593) (lf 7453340366678639755276) (lf 35738356162593) (lf 35738356162593)) (lf 1958118) (lf 1008923970718318603)) (node (node (lf 119307280490633) (lf 131949851967594) (lf 119307280490633) (lf 119307280490633)) (node (lf 1679437) (lf 7969930282029413957674) (lf 1679437) (lf 1679437)) (lf 3293449) (lf 864774698050256920)) (node (node (lf 2886000675) (lf 1130511268944838682) (lf 2886000675) (lf 2886000675)) (lf 122610110881943) (lf 3490135) (lf 94564711465004))) (node (node (node (lf 1368199) (lf 1080966172667084858) (lf 1368199) (lf 1368199)) (node (lf 132504104607917) (lf 7674512142180183867400) (lf 132504104607917) (lf 132504104607917)) (lf 7047274535) (lf 102263037575179)) (node (node (lf 10403111059) (lf 123153758814280) (lf 10403111059) (lf 10403111059)) (node (lf 55530505183301) (lf 972859988789952534) (lf 55530505183301) (lf 55530505183301)) (lf 1666396739890462770) (lf 119855828156506)) (node (node (lf 102815008792731) (lf 1130534357481406472) (lf 102815008792731) (lf 102815008792731)) (node (lf 7449731147) (lf 8560262142076933308496) (lf 7449731147) (lf 7449731147)) (lf 3195163) (lf 8265105198911463276568)) (node (node (lf 1324114368627269666) (lf 138004682096672) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 48933972287513) (lf 3391859) (lf 94565114347564))) (node (node (node (lf 1400971) (lf 1035930177333149754) (lf 1400971) (lf 1400971)) (node (lf 12148048020) (lf 999873890375434248) (lf 12148048020) (lf 12148048020)) (lf 7449960491) (lf 105561572507659)) (node (node (lf 117110136283269) (lf 8855446078252865290324) (lf 117110136283269) (lf 117110136283269)) (node (lf 1468229559387799624) (lf 7969930271034297679894) (lf 1468229559387799624) (lf 1468229559387799624)) (lf 974951) (lf 9060728932)) (node (node (lf 86321998758028) (lf 1130485979774369812) (lf 86321998758028) (lf 86321998758028)) (lf 123159329734800) (lf 3260715) (lf 7527109337371195686940)) (node (node (lf 127555161325704) (lf 1130522264866586662) (lf 127555161325704) (lf 127555161325704)) (lf 1558297154224209946) (lf 810731504870522904) (lf 98962757976116)))) (node (node (node (node (lf 1597573) (lf 8855419039062914973748) (lf 1597573) (lf 1597573)) (node (lf 3288703013) (lf 1130534360165761072) (lf 3288703013) (lf 3288703013)) (lf 53332690034775) (lf 954848891969896476)) (node (node (lf 1187975) (lf 963875880487796800) (lf 1187975) (lf 1187975)) (node (lf 8523358271) (lf 7453160222693544607756) (lf 8523358271) (lf 8523358271)) (lf 69826572574799) (lf 1080976069815566412)) (node (node (lf 1677910025) (lf 1080983764853407834) (lf 1677910025) (lf 1677910025)) (node (lf 58829979607107) (lf 7969849215037097885734) (lf 58829979607107) (lf 58829979607107)) (lf 3195139) (lf 7822230218754297856024)) (node (node (lf 53328528793625) (lf 1130511268676403222) (lf 53328528793625) (lf 53328528793625)) (lf 121510599237781) (lf 3195211) (lf 810742498040643628))) (node (node (node (lf 2483134469) (lf 8043645209526441345082) (lf 2483134469) (lf 2483134469)) (node (lf 4228243495) (lf 1130534361910591562) (lf 4228243495) (lf 4228243495)) (lf 123709890961617) (lf 1035926879402246196)) (node (node (lf 11879456909) (lf 8855473088855513284672) (lf 11879456909) (lf 11879456909)) (node (lf 12953567408) (lf 8781559983183671934988) (lf 12953567408) (lf 12953567408)) (lf 62129856716849) (lf 117654858416139)) (node (node (lf 118757524668552) (lf 1130488177992351752) (lf 118757524668552) (lf 118757524668552)) (node (lf 114912724082829) (lf 7969876242132420296752) (lf 114912724082829) (lf 114912724082829)) (lf 3244301) (lf 918817891968155672)) (node (node (lf 11476983971) (lf 1130531060154433562) (lf 11476983971) (lf 11476983971)) (lf 1108004270019068054) (lf 3539291) (lf 8043735273822407524396))) (node (node (node (lf 1188989885118226436) (lf 8855401027962940342330) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 132504104607889) (lf 7010438362724686807048) (lf 132504104607889) (lf 132504104607889)) (lf 9076870068535266394278) (lf 954868679756480523)) (node (node (lf 29139004497941) (lf 1080990361923141704) (lf 29139004497941) (lf 29139004497941)) (node (lf 117111747289283) (lf 7010510428015306260502) (lf 117111747289283) (lf 117111747289283)) (lf 2023603) (lf 123152013983755)) (node (node (lf 8043618171440365453450) (lf 137998104789004) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1712209) (lf 8781695136252470034526) (lf 1712209) (lf 1712209)) (lf 3522845) (lf 8486484142194890063896)) (node (node (lf 15637733541) (lf 1130507971080994852) (lf 15637733541) (lf 15637733541)) (lf 15101272279) (lf 3449251) (lf 94566456573996))) (node (node (node (lf 80999653353768227677749252) (lf 954868679756546112) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228177943) (lf 7231979435594699227144) (lf 4228177943) (lf 4228177943)) (lf 925803) (lf 117656804573256)) (node (node (lf 7822230220957683957892) (lf 981902373625217110) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7047028805) (lf 8781650060673777647638) (lf 7047028805) (lf 7047028805)) (lf 16577798361) (lf 126452897923174)) (node (node (lf 120956816359564) (lf 1130494775867523092) (lf 120956816359564) (lf 120956816359564)) (lf 5839167571) (lf 3309873) (lf 8043645193033766928412)) (node (node (lf 58827831877675) (lf 1130500274902138922) (lf 58827831877675) (lf 58827831877675)) (lf 122610245066907) (lf 83571943997464) (lf 7896161325630509187124))))) (node (node (node (node (node (lf 286725) (lf 954862084163272756) (lf 286725) (lf 286725)) (node (lf 90068884532267570048622602) (lf 1130522265135022122) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 15101305051) (lf 1008889888475185176)) (node (node (lf 112711552835717) (lf 8265060184905422045248) (lf 112711552835717) (lf 112711552835717)) (node (lf 1414164371814629402) (lf 8191237149027105013768) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 925773) (lf 131950455947336)) (node (node (lf 711652314142883974) (lf 1080981566769725526) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 7047159881) (lf 8191120065332397817882) (lf 7047159881) (lf 7047159881)) (lf 2056411) (lf 131949851967499)) (node (node (lf 4228112411) (lf 1130514567077117972) (lf 4228112411) (lf 4228112411)) (lf 14698586323) (lf 3522875) (lf 8043744272225569259548))) (node (node (node (lf 1204363) (lf 98963160858676) (lf 1204363) (lf 1204363)) (node (lf 96768634470564) (lf 1130525565012131902) (lf 96768634470564) (lf 96768634470564)) (lf 105785658223678075989245982) (lf 94567060275244)) (node (node (lf 1187857) (lf 8486484164185122619456) (lf 1187857) (lf 1187857)) (node (lf 12886466746) (lf 7674539165976971395084) (lf 12886466746) (lf 12886466746)) (lf 110621361578709332567638062) (lf 116554944118795)) (node (node (lf 5972893717) (lf 126450951569508) (lf 5972893717) (lf 5972893717)) (node (lf 120410282221763) (lf 7969930279830390702118) (lf 120410282221763) (lf 120410282221763)) (lf 3350935) (lf 8855247886883911794712)) (node (node (lf 87045020344130017658339344) (lf 1130534358420930582) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 972894631594852500) (lf 3375445) (lf 837764095402262572))) (node (node (node (lf 10000375941) (lf 8855301948771138011194) (lf 10000375941) (lf 10000375941)) (node (lf 11215908654132681342992) (lf 1130531064717836382) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 123709823844560) (lf 981886982408585274)) (node (node (lf 1204243) (lf 963886874261880904) (lf 1204243) (lf 1204243)) (node (lf 614467) (lf 7674728321559367811092) (lf 614467) (lf 614467)) (lf 132506789224625) (lf 1008926172627337306)) (node (node (lf 50031738724379) (lf 1130500272620437512) (lf 50031738724379) (lf 50031738724379)) (node (lf 990906280989769868) (lf 7969930293024530235454) (lf 990906280989769868) (lf 990906280989769868)) (lf 3260687) (lf 1080947480969412632)) (node (node (lf 55528894341157) (lf 138000520839200) (lf 55528894341157) (lf 55528894341157)) (lf 48934106603593) (lf 3440993) (lf 963864884968865836))) (node (node (node (lf 1138699) (lf 8855419042361449857082) (lf 1138699) (lf 1138699)) (node (lf 12148170915) (lf 8559964864919107715080) (lf 12148170915) (lf 12148170915)) (lf 1908841) (lf 1008911876090232843)) (node (node (lf 99516339626131) (lf 112157300392012) (lf 99516339626131) (lf 99516339626131)) (node (lf 116561454579844) (lf 7010555464011580047382) (lf 116561454579844) (lf 116561454579844)) (lf 1728691) (lf 123154363039840)) (node (node (lf 15944730714125) (lf 1130507969470382092) (lf 15944730714125) (lf 15944730714125)) (lf 101553310987325458780586000) (lf 3178789) (lf 1035911484293300248)) (node (node (lf 15637815461) (lf 1130534359360454692) (lf 15637815461) (lf 15637815461)) (lf 14564368537) (lf 3383707) (lf 864790091213045812)))) (node (node (node (node (lf 548883) (lf 963869283015376948) (lf 548883) (lf 548883)) (node (lf 837764100167843978) (lf 1130507971886301232) (lf 837764100167843978) (lf 837764100167843978)) (lf 15101305045) (lf 1080947482513244184)) (node (node (lf 7527046280383705464964) (lf 954868680830386240) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1126004372998078634) (lf 8560226073697495678984) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 630829) (lf 963882479503720524)) (node (node (lf 963857191810515078) (lf 1035947767908565082) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 48933703852041) (lf 972874282441244704) (lf 48933703852041) (lf 48933703852041)) (lf 69826438225983) (lf 7084324427007554584600)) (node (node (lf 10671579287) (lf 1130488178931875862) (lf 10671579287) (lf 10671579287)) (lf 14698569923) (lf 3547567) (lf 1035913683316555804))) (node (node (node (lf 1597587) (lf 8855473082258443518004) (lf 1597587) (lf 1597587)) (node (lf 3288719403) (lf 1130522266879852612) (lf 3288719403) (lf 3288719403)) (lf 123160269340830) (lf 94567328989228)) (node (node (lf 2214731785) (lf 1008911876358930496) (lf 2214731785) (lf 2214731785)) (node (lf 1581121) (lf 7453250294686092181516) (lf 1581121) (lf 1581121)) (lf 16108085478) (lf 116556688949259)) (node (node (lf 5972893705) (lf 8456585316) (lf 5972893705) (lf 5972893705)) (node (lf 119860459298954) (lf 8781650069469870669862) (lf 119860459298954) (lf 119860459298954)) (lf 3211529) (lf 837753102030815256)) (node (node (lf 1335331) (lf 1130496975293464602) (lf 1335331) (lf 1335331)) (lf 5973401623) (lf 3359063) (lf 8043645201829859950636))) (node (node (node (lf 13221666949) (lf 102261292859450) (lf 13221666949) (lf 13221666949)) (node (lf 12953460909) (lf 5534689829625983565832) (lf 12953460909) (lf 12953460909)) (lf 57731139018789) (lf 1035930177937129530)) (node (node (lf 10134659219) (lf 117656200593480) (lf 10134659219) (lf 10134659219)) (node (lf 1017928978064244931) (lf 855766396733489174) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 1085498367650955440) (lf 119855827992666)) (node (node (lf 85232590831888008332066826) (lf 1130517864806744072) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 6376005711) (lf 8560262135479863541828) (lf 6376005711) (lf 6376005711)) (lf 3227927) (lf 7896161310237346398232)) (node (node (lf 12148056197) (lf 138002668584992) (lf 12148056197) (lf 12148056197)) (lf 48934106505241) (lf 3285391) (lf 981879283881033772))) (node (node (node (lf 614411) (lf 102263037919290) (lf 614411) (lf 614411)) (node (lf 1387137825643986964) (lf 882780298318970888) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1908967) (lf 105560230330379)) (node (node (lf 117110136316053) (lf 8855419056655101018196) (lf 117110136316053) (lf 117110136316053)) (node (lf 6912925763) (lf 7674728322658879438870) (lf 6912925763) (lf 6912925763)) (lf 8523800663) (lf 7114358795)) (node (node (lf 86322065875085) (lf 1130525561656688652) (lf 86322065875085) (lf 86322065875085)) (lf 123709085556881) (lf 3309863) (lf 810733701947621404)) (node (node (lf 127555161342116) (lf 1130511269750145062) (lf 127555161342116) (lf 127555161342116)) (lf 52232909840411) (lf 9060286475) (lf 864790092957876276)))) (node (node (node (node (lf 1138821) (lf 981883681524891700) (lf 1138821) (lf 1138821)) (node (lf 26941055131661) (lf 1130522265537675312) (lf 26941055131661) (lf 26941055131661)) (lf 14832803997) (lf 810733703893778460)) (node (node (lf 647199) (lf 8043744292016778559552) (lf 647199) (lf 647199)) (node (lf 4362592315) (lf 7010429357724455305228) (lf 4362592315) (lf 4362592315)) (lf 62129856929871) (lf 112159246549068)) (node (node (lf 1677910037) (lf 1035947768177016922) (lf 1677910037) (lf 1677910037)) (node (lf 50032947060803) (lf 972885277557686304) (lf 50032947060803) (lf 50032947060803)) (lf 1720444884026638398) (lf 774702705905336344)) (node (node (lf 14966579351) (lf 1130496975025029142) (lf 14966579351) (lf 14966579351)) (lf 1531272257522401300) (lf 3260743) (lf 7896017206044386557996))) (node (node (node (lf 1409359877) (lf 864793387868880954) (lf 1409359877) (lf 1409359877)) (node (lf 3154468903) (lf 1130522267282505802) (lf 3154468903) (lf 3154468903)) (lf 1585320401457315920) (lf 954862086109429812)) (node (node (lf 5436088337) (lf 105560230625344) (lf 5436088337) (lf 5436088337)) (node (lf 4362477601) (lf 7969876222341210996748) (lf 4362477601) (lf 4362477601)) (lf 1974385) (lf 117656804687958)) (node (node (lf 84122707067016) (lf 1130480481410842632) (lf 84122707067016) (lf 84122707067016)) (node (lf 44535388921869) (lf 7231979457584931782704) (lf 44535388921869) (lf 44535388921869)) (lf 3326217) (lf 8486367048604578218008)) (node (node (lf 6644129827) (lf 1130514567479771162) (lf 6644129827) (lf 6644129827)) (lf 1108007568621101266) (lf 3359067) (lf 918828888695078956))) (node (node (node (lf 1122313) (lf 102263037689914) (lf 1122313) (lf 1122313)) (node (lf 132503030833297) (lf 7969660047360073564168) (lf 132503030833297) (lf 132503030833297)) (lf 7449927719) (lf 102263910547514)) (node (node (lf 14161207443) (lf 7114358856) (lf 14161207443) (lf 14161207443)) (node (lf 55531042054213) (lf 999881586956828694) (lf 55531042054213) (lf 55531042054213)) (lf 2056439) (lf 119855223881739)) (node (node (lf 6862900449933387776138) (lf 1130484879725854732) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 778319) (lf 8781623070961850581072) (lf 778319) (lf 778319)) (lf 3244315) (lf 963853889852588056)) (node (node (lf 126455045701766) (lf 1130494776941264932) (lf 126455045701766) (lf 126455045701766)) (lf 53332287234073) (lf 3424627) (lf 1080958476085919788))) (node (node (node (lf 1663115) (lf 1080966172667363386) (lf 1663115) (lf 1663115)) (node (lf 516135) (lf 1044909887320227848) (lf 516135) (lf 516135)) (lf 7181262891) (lf 105562445430848)) (node (node (lf 6641530511650192507012) (lf 116555346903124) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1468229559387799618) (lf 8191291199919214952470) (lf 1468229559387799618) (lf 1468229559387799618)) (lf 974935) (lf 8456536075)) (node (node (lf 120956816408724) (lf 1130488178797658132) (lf 120956816408724) (lf 120956816408724)) (lf 131955422757008) (lf 3178801) (lf 8043618171436002656284)) (node (node (lf 1400875) (lf 1130525563401519142) (lf 1400875) (lf 1400875)) (lf 1558295504352788506) (lf 837753102903230488) (lf 98963160629300)))) (node (node (node (node (lf 1138823) (lf 981883683269722164) (lf 1138823) (lf 1138823)) (node (lf 97318390292645) (lf 1130511271360757822) (lf 97318390292645) (lf 97318390292645)) (lf 69825498701915) (lf 981870486713761803)) (node (node (lf 1302673) (lf 8855401031261475225664) (lf 1302673) (lf 1302673)) (node (lf 8523341883) (lf 693631310576697356) (lf 8523341883) (lf 8523341883)) (lf 69826572574767) (lf 112159246762060)) (node (node (lf 5972893719) (lf 119855224012890) (lf 5972893719) (lf 5972893719)) (node (lf 99739700883462732043010058) (lf 8191210143922015158310) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3219847) (lf 7896017195049270280216)) (node (node (lf 35736342732825) (lf 1130514567211335702) (lf 35736342732825) (lf 35736342732825)) (lf 119311307415701) (lf 3260747) (lf 810742499382820908))) (node (node (node (lf 9463472261) (lf 8265006138411358617658) (lf 9463472261) (lf 9463472261)) (node (lf 7449468967) (lf 1130525566220091472) (lf 7449468967) (lf 7449468967)) (lf 1013431976714764496) (lf 98965107228724)) (node (node (lf 14026940557) (lf 1035933475868033088) (lf 14026940557) (lf 14026940557)) (node (lf 1581232) (lf 675621310113693716) (lf 1581232) (lf 1581232)) (lf 62129454063665) (lf 1080981567373705302)) (node (node (lf 1269787) (lf 137997836353544) (lf 1269787) (lf 1269787)) (node (lf 112713566560397) (lf 7969930285327948841008) (lf 112713566560397) (lf 112713566560397)) (lf 3293453) (lf 954846689523990552)) (node (node (lf 12013854883) (lf 1130534358689366042) (lf 12013854883) (lf 12013854883)) (lf 1108007568621101206) (lf 3277151) (lf 954857685714108460))) (node (node (node (lf 1188989885655154697) (lf 963872583295090746) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 434227) (lf 7231799291609604079624) (lf 434227) (lf 434227)) (lf 1071984270166999206) (lf 963875882433953856)) (node (node (lf 46731190542357) (lf 126452293746760) (lf 46731190542357) (lf 46731190542357)) (node (lf 117111747289221) (lf 7231871356900223533078) (lf 117111747289221) (lf 117111747289221)) (lf 2056419) (lf 1035951068658057312)) (node (node (lf 8043618172539877081226) (lf 1130493675819008012) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 62128917192783) (lf 3178785) (lf 8855419023669752184856)) (node (node (lf 11879637129) (lf 1130514568150859812) (lf 11879637129) (lf 11879637129)) (lf 123709622509721) (lf 3187075) (lf 8264979113515059462196))) (node (node (node (lf 81000833945388945089052676) (lf 105559827742784) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 532533) (lf 7674701293364533772296) (lf 532533) (lf 532533)) (lf 876645) (lf 119855827861576)) (node (node (lf 7822230220957885309060) (lf 8855419057754612645974) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4899512329) (lf 765696601867157530) (lf 4899512329) (lf 4899512329)) (lf 2015464) (lf 126452293746699)) (node (node (lf 1302559) (lf 1130496974890811412) (lf 1302559) (lf 1302559)) (lf 6107603027) (lf 3522869) (lf 864776897476165660)) (node (node (lf 32438747488291) (lf 1130507971483648042) (lf 32438747488291) (lf 32438747488291)) (lf 122610245001371) (lf 83572212432920) (lf 8043735278220454035508))))) (node (node (node (node (node (lf 548869) (lf 8855392017465150701620) (lf 548869) (lf 548869)) (node (lf 90068884532267569981440010) (lf 1130525563669954602) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 14832853205) (lf 1008889888743620632)) (node (node (lf 112711552966797) (lf 918839883811356736) (lf 112711552966797) (lf 112711552966797)) (node (lf 1414164371814563866) (lf 8560172030501967134728) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 925741) (lf 9060728904)) (node (node (lf 7895918115861830975622) (lf 8486511200076538052698) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 5973286921) (lf 8781415875692177211418) (lf 5973286921) (lf 5973286921)) (lf 2056379) (lf 6641530511643681980440)) (node (node (lf 6375596059) (lf 1130517865612050452) (lf 6375596059) (lf 6375596059)) (lf 14295916739) (lf 3244351) (lf 8486484144393913319452))) (node (node (node (lf 1335435) (lf 1080962874132430900) (lf 1335435) (lf 1335435)) (node (lf 96768634470540) (lf 1130531062570352702) (lf 96768634470540) (lf 96768634470540)) (lf 123160269373654) (lf 963864887317676076)) (node (node (lf 1140957193) (lf 981890278997311552) (lf 1140957193) (lf 1140957193)) (node (lf 105565935583390) (lf 855760899175350284) (lf 105565935583390) (lf 105565935583390)) (lf 110621361578709332299202606) (lf 1035944471588290644)) (node (node (lf 2214797321) (lf 1080990361923141732) (lf 2214797321) (lf 2214797321)) (node (lf 119860459299010) (lf 8191291208715307974694) (lf 119860459299010) (lf 119860459299010)) (lf 3449251) (lf 810731504266543128)) (node (node (lf 87046200935750735069642768) (lf 137999044313114) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 990909030104334484) (lf 3391829) (lf 837764095804915756))) (node (node (node (lf 11074117765) (lf 864793391492759610) (lf 11074117765) (lf 11074117765)) (node (lf 11216124826914795126800) (lf 1130534363252768862) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 6913040483) (lf 981886979388424203)) (node (node (lf 1543675923) (lf 1008922871206674504) (lf 1543675923) (lf 1543675923)) (node (lf 13624713411) (lf 7969876226739257507860) (lf 13624713411) (lf 13624713411)) (lf 132507124957392) (lf 119853479051275)) (node (node (lf 50031738740763) (lf 1130507969201946632) (lf 50031738740763) (lf 50031738740763)) (node (lf 990906280989720716) (lf 8781650082664010203198) (lf 990906280989720716) (lf 990906280989720716)) (lf 3293455) (lf 83571340017688)) (node (node (lf 10773132750418740527108) (lf 138001460477984) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 48934106603545) (lf 3490145) (lf 8486466138791496826924))) (node (node (node (lf 106507) (lf 981886981804605498) (lf 106507) (lf 106507)) (node (lf 12148170899) (lf 8781325793804024987656) (lf 12148170899) (lf 12148170899)) (lf 57731273498697) (lf 105562176782400)) (node (node (lf 117110136283283) (lf 1080976068271964236) (lf 117110136283283) (lf 117110136283283)) (node (lf 954875284410613892) (lf 8191210135125922136086) (lf 954875284410613892) (lf 954875284410613892)) (lf 1126035161941164210) (lf 123153758814219)) (node (node (lf 18143888187405) (lf 1130511268005314572) (lf 18143888187405) (lf 18143888187405)) (lf 101553901283135817486237712) (lf 3162407) (lf 7895981168451274506268)) (node (node (lf 15637717129) (lf 1130496976098770982) (lf 15637717129) (lf 15637717129)) (lf 15101272217) (lf 3408255) (lf 8486367063997741006900)))) (node (node (node (node (lf 548899) (lf 8486466143189543338036) (lf 548899) (lf 548899)) (node (lf 102266058326154) (lf 1130511270421233712) (lf 102266058326154) (lf 102266058326154)) (lf 15101305037) (lf 83571944439832)) (node (node (lf 7527046286980775231620) (lf 8486457142587358347328) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1126004372998078618) (lf 8191327221019652587528) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1957999) (lf 981896874993221643)) (node (node (lf 1253401) (lf 119853881786458) (lf 1253401) (lf 1253401)) (node (lf 57729796874249) (lf 882809985133166624) (lf 57729796874249) (lf 57729796874249)) (lf 1720444884563640414) (lf 7527046284777389129752)) (node (node (lf 12819095707) (lf 137998775877654) (lf 12819095707) (lf 12819095707)) (lf 1531272257522516036) (lf 3178821) (lf 1035913684658733084))) (node (node (node (lf 1597603) (lf 1080962874132480052) (lf 1597603) (lf 1597603)) (node (lf 3288719399) (lf 1130525565414785092) (lf 3288719399) (lf 3288719399)) (lf 122610177982622) (lf 837768490630152203)) (node (node (lf 3288473609) (lf 8486511185782886891584) (lf 3288473609) (lf 3288473609)) (node (lf 4362592305) (lf 8191120057635816423436) (lf 4362592305) (lf 4362592305)) (lf 1966319) (lf 981902375571374166)) (node (node (lf 84122774184073) (lf 131949851967588) (lf 84122774184073) (lf 84122774184073)) (node (lf 981896882577490058) (lf 7674701312056231444522) (lf 981896882577490058) (lf 981896882577490058)) (lf 3227913) (lf 864774696171208728)) (node (node (lf 2617548835) (lf 1130500273828397082) (lf 2617548835) (lf 2617548835)) (lf 6376054807) (lf 3408215) (lf 864785693569187884))) (node (node (node (lf 1122439) (lf 1035930175722291258) (lf 1122439) (lf 1122439)) (node (lf 11879686289) (lf 666607513789169672) (lf 11879686289) (lf 11879686289)) (lf 1892455) (lf 1035930178205564986)) (node (node (lf 10403094675) (lf 1008926169741606984) (lf 10403094675) (lf 10403094675)) (node (lf 55531042021443) (lf 882787994900365334) (lf 55531042021443) (lf 55531042021443)) (lf 132506722107568) (lf 119853881704459)) (node (node (lf 85232590957989897477251082) (lf 1130525561388253192) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 647243) (lf 8560289157077627813956) (lf 647243) (lf 647243)) (lf 3277079) (lf 8265096191712208519192)) (node (node (lf 6912532515) (lf 138003608223776) (lf 6912532515) (lf 6912532515)) (lf 53332287332425) (lf 3309935) (lf 1008900881242652716))) (node (node (node (lf 1155211) (lf 1035930175990972474) (lf 1155211) (lf 1155211)) (node (lf 12148162724) (lf 936823494652723208) (lf 12148162724) (lf 12148162724)) (lf 1974505) (lf 1080969472745799744)) (node (node (lf 99516339626117) (lf 981901275455766612) (lf 99516339626117) (lf 99516339626117)) (node (lf 1468220762757857346) (lf 8191237156723686408214) (lf 1468220762757857346) (lf 1468220762757857346)) (lf 1040503) (lf 131950455947364)) (node (node (lf 121506572230805) (lf 1130531059214909452) (lf 121506572230805) (lf 121506572230805)) (lf 132505178579089) (lf 3195179) (lf 7084387479601361141788)) (node (node (lf 127554490237064) (lf 1130514568285077542) (lf 127554490237064) (lf 127554490237064)) (lf 1558297154224275530) (lf 702645113813434392) (lf 954862082686779444)))) (node (node (node (node (lf 1204357) (lf 8486484157588052852788) (lf 1204357) (lf 1204357)) (node (lf 24741897609229) (lf 1130525564072607792) (lf 24741897609229) (lf 24741897609229)) (lf 14832738461) (lf 864776894657298443)) (node (node (lf 9961593105864873607178) (lf 963875880085143616) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 69823350956091) (lf 5682272791614206427148) (lf 69823350956091) (lf 69823350956091)) (lf 62129856929839) (lf 112156897542155)) (node (node (lf 18143619768329) (lf 8855473103149164445786) (lf 18143619768329) (lf 18143619768329)) (node (lf 58829979623499) (lf 7231871364596804927524) (lf 58829979623499) (lf 58829979623499)) (lf 3162371) (lf 7084360455804573614104)) (node (node (lf 14966841503) (lf 1130500273559961622) (lf 14966841503) (lf 14966841503)) (lf 121510330785989) (lf 3293511) (lf 8043591158634331406380))) (node (node (node (lf 2483101701) (lf 7527136375461634375738) (lf 2483101701) (lf 2483101701)) (node (lf 4228243499) (lf 1130525565817438282) (lf 4228243499) (lf 4228243499)) (lf 1585320401457315872) (lf 963869285364187188)) (node (node (lf 5436219409) (lf 105561572802624) (lf 5436219409) (lf 5436219409)) (node (lf 12953567408) (lf 7674755338759085572108) (lf 12953567408) (lf 12953567408)) (lf 7584210993) (lf 1035945571099918422)) (node (node (lf 118757524684948) (lf 1130484879457419272) (lf 118757524684948) (lf 118757524684948)) (node (lf 114912724082885) (lf 7969849220534656024624) (lf 114912724082885) (lf 114912724082885)) (lf 3178765) (lf 8855301930079440338968)) (node (node (lf 11208532131) (lf 1130517866014703642) (lf 11208532131) (lf 11208532131)) (lf 999917878962176150) (lf 3391835) (lf 918828889097732140))) (node (node (node (lf 1188963496839159812) (lf 8043699252721969889338) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 16174817457) (lf 675614713043927048) (lf 16174817457) (lf 16174817457)) (lf 131407277777063) (lf 105562176553024)) (node (node (lf 14161240211) (lf 131948912345160) (lf 14161240211) (lf 14161240211)) (node (lf 55531042086981) (lf 1044917583901622294) (lf 55531042086981) (lf 55531042086981)) (lf 2023651) (lf 119856096591962)) (node (node (lf 8043492070650799079562) (lf 1130485979237498892) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 909391) (lf 8781650092559614853200) (lf 909391) (lf 909391)) (lf 3277083) (lf 8265123213309972791320)) (node (node (lf 11879637157) (lf 1130496975964553252) (lf 11879637157) (lf 11879637157)) (lf 123709622509781) (lf 3506547) (lf 94566456524844))) (node (node (node (lf 1155085) (lf 102263037968442) (lf 1155085) (lf 1155085)) (node (lf 516119) (lf 7010510420318724866056) (lf 516119) (lf 516119)) (lf 61030076604459) (lf 112159246352456)) (node (node (lf 7822122132367603810436) (lf 8265123247394833252438) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 5436416069) (lf 8191327228716233981974) (lf 5436416069) (lf 5436416069)) (lf 2023655) (lf 126450951569419)) (node (node (lf 120956816408716) (lf 137998641659924) (lf 120956816408716) (lf 120956816408716)) (lf 131956429430928) (lf 3211569) (lf 837755299711893532)) (node (node (lf 32438747504683) (lf 1130531060959739942) (lf 32438747504683) (lf 32438747504683)) (lf 12765570287405265141786) (lf 864774700399067160) (lf 8043699249423435006004)))) (node (node (node (node (lf 1204359) (lf 1008905279289163828) (lf 1204359) (lf 1204359)) (node (lf 97318390292621) (lf 1130514569895690302) (lf 97318390292621) (lf 97318390292621)) (lf 69825498701911) (lf 1035913685262712860)) (node (node (lf 1302667) (lf 963875881829974080) (lf 1302667) (lf 1302667)) (node (lf 69823216705583) (lf 6272586616372495335436) (lf 69823216705583) (lf 69823216705583)) (lf 69826438324327) (lf 112158642372619)) (node (node (lf 18143619751945) (lf 1080983765792981082) (lf 18143619751945) (lf 18143619751945)) (node (lf 99740291179273090748661770) (lf 8560145025396877279270) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3227907) (lf 8264952076524132401176)) (node (node (lf 53328528777241) (lf 1130517865746268182) (lf 53328528777241) (lf 53328528777241)) (lf 121510330671253) (lf 3178833) (lf 7084387488397454164012))) (node (node (node (lf 10000343173) (lf 864793389747929146) (lf 10000343173) (lf 10000343173)) (node (lf 7449600047) (lf 1130531063778312272) (lf 7449600047) (lf 7449600047)) (lf 123709958095064) (lf 98964502642699)) (node (node (lf 11879456905) (lf 1080969471202246720) (lf 11879456905) (lf 11879456905)) (node (lf 1597507) (lf 7010456383720266088468) (lf 1597507) (lf 1597507)) (lf 132507192074449) (lf 117656804900950)) (node (node (lf 50029859676187) (lf 1130493675550572552) (lf 50029859676187) (lf 50029859676187)) (node (lf 121510062301381) (lf 7674728344649111994430) (lf 121510062301381) (lf 121510062301381)) (lf 3162383) (lf 963853888912949272)) (node (node (lf 12013887651) (lf 137999715434528) (lf 12013887651) (lf 12013887651)) (lf 1108007568553951382) (lf 3318163) (lf 954857686116761644))) (node (node (node (lf 9731907717) (lf 8265123232001670463546) (lf 9731907717) (lf 9731907717)) (node (lf 483379) (lf 7674521149379438624776) (lf 483379) (lf 483379)) (lf 1108013067185963174) (lf 963875879145439243)) (node (node (lf 46732801155093) (lf 131948912394312) (lf 46732801155093) (lf 46732801155093)) (node (lf 116561924366530) (lf 8191102048734865047574) (lf 116561924366530) (lf 116561924366530)) (lf 2056403) (lf 123152416636939)) (node (node (lf 1286173) (lf 1130494775330652172) (lf 1286173) (lf 1286173)) (lf 53331750395977) (lf 3211553) (lf 981868290106933272)) (node (node (lf 15637815463) (lf 1130517866685792292) (lf 15637815463) (lf 15637815463)) (lf 14564384921) (lf 3219847) (lf 837768493851426868))) (node (node (node (lf 81000834017446539126980612) (lf 105560230395968) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 434201) (lf 8560145008904202862600) (lf 434201) (lf 434201)) (lf 876621) (lf 123154362794056)) (node (node (lf 1237015) (lf 981902374967394390) (lf 1237015) (lf 1237015)) (node (lf 5973352521) (lf 855768595756744730) (lf 5973352521) (lf 5973352521)) (lf 2015448) (lf 131948912394251)) (node (node (lf 2214846491) (lf 1130500273425743892) (lf 2214846491) (lf 2214846491)) (lf 5704933395) (lf 3359035) (lf 864776898818342940)) (node (node (lf 58827831894059) (lf 1130511270018580522) (lf 58827831894059) (lf 58827831894059)) (lf 9224371956933029675210) (lf 954846692946640920) (lf 8265096207105371308084))))) (node (node (node (node (node (lf 286731) (lf 954862085505450036) (lf 286731) (lf 286731)) (node (lf 94569476931722) (lf 1130531061228175402) (lf 94569476931722) (lf 94569476931722)) (lf 14832853197) (lf 83571944226840)) (node (node (lf 6346382602072256233604) (lf 7896161332227578953792) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1414162721943142426) (lf 7969930263337716285448) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 827469) (lf 8456306699)) (node (node (lf 963853893275631750) (lf 1008926170412744794) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 7047028745) (lf 7969930273233320935450) (lf 7047028745) (lf 7047028745)) (lf 2056413) (lf 702645109585575960)) (node (node (lf 4228112407) (lf 1130525562193559572) (lf 4228112407) (lf 4228112407)) (lf 14698602707) (lf 3277119) (lf 981870489130188828))) (node (node (node (lf 1597579) (lf 98964503035956) (lf 1597579) (lf 1597579)) (node (lf 95119165653132) (lf 1130534361105285182) (lf 95119165653132) (lf 95119165653132)) (lf 1008928926708973726) (lf 1008900880973791243)) (node (node (lf 2214731789) (lf 8855419045659984740416) (lf 2214731789) (lf 2214731789)) (node (lf 12886466718) (lf 909804095509102604) (lf 12886466718) (lf 12886466718)) (lf 110621361574202983892762670) (lf 116555346771979)) (node (node (lf 48930482233353) (lf 126452293746788) (lf 48930482233353) (lf 48930482233353)) (node (lf 981896882577490058) (lf 8191327237512327004198) (lf 981896882577490058) (lf 981896882577490058)) (lf 3383707) (lf 7084387477402337886232)) (node (node (lf 87046201075363972919820304) (lf 1130493676758532122) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 990910679573102740) (lf 3490133) (lf 837764097147093036))) (node (node (node (lf 13221601413) (lf 981886979388538938) (lf 13221601413) (lf 13221601413)) (node (lf 91882494649641645491191824) (lf 1130534363923857512) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 7181492323) (lf 981886982677020730)) (node (node (lf 1812111379) (lf 981902372551442504) (lf 1812111379) (lf 1812111379)) (node (lf 14161633475) (lf 7969930269934786052116) (lf 14161633475) (lf 14161633475)) (lf 132507124957360) (lf 1035947770123173978)) (node (node (lf 50031738707987) (lf 1130511267736879112) (lf 50031738707987) (lf 50031738707987)) (node (lf 5436465227) (lf 7969930296323065118788) (lf 5436465227) (lf 5436465227)) (lf 3326223) (lf 918817893578801176)) (node (node (lf 12148056227) (lf 138001863180320) (lf 12148056227) (lf 12148056227)) (lf 53332287348809) (lf 3514795) (lf 963864885371519020))) (node (node (node (lf 221195) (lf 1008908579568877626) (lf 221195) (lf 221195)) (node (lf 1482805) (lf 747672307484590088) (lf 1482805) (lf 1482805)) (lf 16175145191) (lf 105559827677195)) (node (node (lf 99516339658901) (lf 1080976068272013388) (lf 99516339658901) (lf 99516339658901)) (node (lf 116561924366468) (lf 8560145016600784257046) (lf 116561924366468) (lf 116561924366468)) (lf 2023543) (lf 126452897726564)) (node (node (lf 1279039888305635340) (lf 1130514566540247052) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 101553901350691461298454544) (lf 3211559) (lf 774704904525938716)) (node (node (lf 15637815433) (lf 1130500274633703462) (lf 15637815433) (lf 15637815433)) (lf 1008925627905638552) (lf 3441023) (lf 864790091615698996)))) (node (node (node (node (lf 9518817198302440800260) (lf 963869283418030132) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 1417261) (lf 1130514568956166192) (lf 1417261) (lf 1417261)) (lf 15101304989) (lf 83571339624459)) (node (node (lf 253969) (lf 8855392024062220468288) (lf 253969) (lf 253969)) (node (lf 1126002723126591642) (lf 8560262102494514708488) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 62129856929895) (lf 981896878281670732)) (node (node (lf 18143619768341) (lf 1080983764853358682) (lf 18143619768341) (lf 18143619768341)) (node (lf 1663051) (lf 972881979022753824) (lf 1663051) (lf 1663051)) (lf 1720444884563640382) (lf 8043555118842196099096)) (node (node (lf 14966579355) (lf 1130493676490096662) (lf 14966579355) (lf 14966579355)) (lf 1531272257522515988) (lf 3162439) (lf 810742495758942252))) (node (node (node (lf 7158066364012550996100) (lf 98964503085108) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228259887) (lf 1130534361507938372) (lf 4228259887) (lf 4228259887)) (lf 1843297) (lf 864790088797028363)) (node (node (lf 5435957257) (lf 8855446067257749012544) (lf 5435957257) (lf 5435957257)) (node (lf 4362592289) (lf 7453277316283856453644) (lf 4362592289) (lf 4362592289)) (lf 16108085478) (lf 1008923973335646294)) (node (node (lf 119307280507029) (lf 126452293779558) (lf 119307280507029) (lf 119307280507029)) (node (lf 119860392116362) (lf 8191210146121038413866) (lf 119860392116362) (lf 119860392116362)) (lf 3260681) (lf 8043645190834743672856)) (node (node (lf 2885984291) (lf 1130507970409906202) (lf 2885984291) (lf 2885984291)) (lf 103367511432038939215151126) (lf 3424599) (lf 864785694911365164))) (node (node (node (lf 1237127) (lf 102261695512634) (lf 1237127) (lf 1237127)) (node (lf 16174686381) (lf 7231790284410349322248) (lf 16174686381) (lf 16174686381)) (lf 7449944167) (lf 102263642112058)) (node (node (lf 12013707411) (lf 119855223881800) (lf 12013707411) (lf 12013707411)) (node (lf 46734412161093) (lf 936831191234117654) (lf 46734412161093) (lf 46734412161093)) (lf 679987) (lf 1080983766665396314)) (node (node (lf 85232590957989897410068490) (lf 1130531058946473992) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 6375989323) (lf 8191327260602071187536) (lf 6375989323) (lf 6375989323)) (lf 3162395) (lf 8043744270026546003992)) (node (node (lf 6912598055) (lf 138004279394336) (lf 6912598055) (lf 6912598055)) (lf 53332287332377) (lf 3359091) (lf 1008900881645305900))) (node (node (node (lf 1269899) (lf 8855473085556978401338) (lf 1269899) (lf 1269899)) (node (lf 12148162708) (lf 972852292208558088) (lf 12148162708) (lf 12148162708)) (lf 7449960523) (lf 105562176995392)) (node (node (lf 117110136348821) (lf 1008922871475208276) (lf 117110136348821) (lf 117110136348821)) (node (lf 1468229558850879554) (lf 8781532967083465801750) (lf 1468229558850879554) (lf 1468229558850879554)) (lf 7986798679) (lf 131948912345099)) (node (node (lf 121506572230797) (lf 1130534357749841932) (lf 121506572230797) (lf 121506572230797)) (lf 131956429430988) (lf 3244331) (lf 837755297430192156)) (node (node (lf 127555161342088) (lf 1130517866820010022) (lf 127555161342088) (lf 127555161342088)) (lf 1558297154224275482) (lf 702645114081869848) (lf 963869282075738164)))) (node (node (node (node (lf 1335429) (lf 981883681927544884) (lf 1335429) (lf 1335429)) (node (lf 26941055082509) (lf 1130531061630828592) (lf 26941055082509) (lf 26941055082509)) (lf 1826911) (lf 85770967253020)) (node (node (lf 1187979) (lf 8486466149786613104704) (lf 1187979) (lf 1187979)) (node (lf 4362592303) (lf 6272568601973985820684) (lf 4362592303) (lf 4362592303)) (lf 69826572574823) (lf 112157300195339)) (node (node (lf 2214797335) (lf 1035947769519194202) (lf 2214797335) (lf 2214797335)) (node (lf 58829979639883) (lf 7969930278730879074340) (lf 58829979639883) (lf 58829979639883)) (lf 3187075) (lf 7527082313574408159256)) (node (node (lf 999903581552459926) (lf 1130507970141470742) (lf 999903581552459926) (lf 999903581552459926)) (lf 121510599237829) (lf 3342663) (lf 8264952087519248678956))) (node (node (node (lf 4630585349) (lf 7896071256936496496698) (lf 4630585349) (lf 4630585349)) (node (lf 7449468971) (lf 1130531063375659082) (lf 7449468971) (lf 7449468971)) (lf 123710025179345) (lf 981883680853491723)) (node (node (lf 9731940489) (lf 1035933474525855808) (lf 9731940489) (lf 9731940489)) (node (lf 1581246) (lf 8191264172823892541452) (lf 1581246) (lf 1581246)) (lf 62129856913457) (lf 1035945568885194763)) (node (node (lf 118757524684936) (lf 1130485978969063432) (lf 118757524684936) (lf 118757524684936)) (node (lf 121510062301387) (lf 8781505959779352690736) (lf 121510062301387) (lf 121510062301387)) (lf 3195149) (lf 864774699795087384)) (node (node (lf 11476967587) (lf 1130525562596212762) (lf 11476967587) (lf 11476967587)) (lf 9076798002144061571222) (lf 3490139) (lf 8855355984270085161004))) (node (node (node (lf 9740205143287027277828) (lf 8265105217603160948794) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 16174686353) (lf 6124994647185017716744) (lf 16174686353) (lf 16174686353)) (lf 1108016365787996386) (lf 918839882200645643)) (node (node (lf 1220629) (lf 126450951569480) (lf 1220629) (lf 1220629)) (node (lf 97926681079912863791333380) (lf 7231862349700968775702) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 2023635) (lf 123154362826848)) (node (node (lf 8043618172539944263818) (lf 1130488178260787212) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 7449862223) (lf 8781650096957661364312) (lf 7449862223) (lf 7449862223)) (lf 3375389) (lf 981868288362102808)) (node (node (lf 11208532105) (lf 1130500274499485732) (lf 11208532105) (lf 11208532105)) (lf 14564384981) (lf 3252619) (lf 1080958476085968940))) (node (node (node (lf 42334217805837) (lf 1080966173606936634) (lf 42334217805837) (lf 42334217805837)) (node (lf 319511) (lf 8191102041038283653128) (lf 319511) (lf 319511)) (lf 13355938164155175485482) (lf 116557292929096)) (node (node (lf 7822230218758660702340) (lf 981902373222563926) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 5973286981) (lf 8560289131788860375062) (lf 5973286981) (lf 5973286981)) (lf 2023639) (lf 1080990363466727526)) (node (node (lf 990878240020267148) (lf 1130493676355878932) (lf 990878240020267148) (lf 990878240020267148)) (lf 1728595) (lf 3244337) (lf 837755301054070812)) (node (node (lf 58827026571307) (lf 1130534359494672422) (lf 58827026571307) (lf 58827026571307)) (lf 122610379350171) (lf 864774695634010123) (lf 918833287144243252)))) (node (node (node (node (lf 1335431) (lf 1008905279691817012) (lf 1335431) (lf 1335431)) (node (lf 95119232770189) (lf 1130517868430622782) (lf 95119232770189) (lf 95119232770189)) (lf 69825364451415) (lf 85770362912779)) (node (node (lf 1302663) (lf 8265123235300205346880) (lf 1302663) (lf 1302663)) (node (lf 8523341855) (lf 7010456379322219577356) (lf 8523341855) (lf 8523341855)) (lf 69826438324303) (lf 1008922873824018516)) (node (node (lf 2214797333) (lf 123152416669792) (lf 2214797333) (lf 2214797333)) (node (lf 99740291233317385855918090) (lf 8781505954281794551846) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 3252619) (lf 810731502521712664)) (node (node (lf 53330676293661) (lf 1130525562327777302) (lf 53330676293661) (lf 53330676293661)) (lf 990910679573217476) (lf 3244369) (lf 837764093523214380))) (node (node (node (lf 11074084997) (lf 8486367067296275890234) (lf 11074084997) (lf 11074084997)) (node (lf 1450033) (lf 1130534362313244752) (lf 1450033) (lf 1450033)) (lf 123709958095056) (lf 864793387331960843)) (node (node (lf 14026940553) (lf 105561572851776) (lf 14026940553) (lf 14026940553)) (node (lf 565315) (lf 855765297221861396) (lf 565315) (lf 565315)) (lf 132507192074417) (lf 117656200593419)) (node (node (lf 32437539397651) (lf 1130494775062216712) (lf 32437539397651) (lf 32437539397651)) (node (lf 114912724033677) (lf 7969876249829001691198) (lf 114912724033677) (lf 114912724033677)) (lf 3211535) (lf 1008889885857742872)) (node (node (lf 15235113123) (lf 137999849668640) (lf 15235113123) (lf 15235113123)) (lf 1777753) (lf 3375457) (lf 8043744281021662281772))) (node (node (node (lf 10268778629) (lf 8486484160886587736122) (lf 10268778629) (lf 10268778629)) (node (lf 417811) (lf 7969669054559328321544) (lf 417811) (lf 417811)) (lf 1108016365787996326) (lf 981890277923356683)) (node (node (lf 46732801187861) (lf 8456585288) (lf 46732801187861) (lf 46732801187861)) (node (lf 954875284410613892) (lf 8560036930209727168534) (lf 954875284410613892) (lf 954875284410613892)) (lf 2056371) (lf 1080987064931844192)) (node (node (lf 18143888236565) (lf 1130496974353940492) (lf 18143888236565) (lf 18143888236565)) (lf 62128917192781) (lf 3244321) (lf 1035911484024848408)) (node (node (lf 15637733513) (lf 1130525563267301412) (lf 15637733513) (lf 15637733513)) (lf 15101272277) (lf 3416479) (lf 864790089333997620))) (node (node (node (lf 112710479126669) (lf 105561572573248) (lf 112710479126669) (lf 112710479126669)) (node (lf 532505) (lf 7674728314962298044424) (lf 532505) (lf 532505)) (lf 876589) (lf 9060515912)) (node (node (lf 5838675991) (lf 1035945568885309526) (lf 5838675991) (lf 5838675991)) (node (lf 7047094345) (lf 7010528444612839030810) (lf 7047094345) (lf 7047094345)) (lf 16510681304) (lf 9329164394)) (node (node (lf 2214846487) (lf 1130507970007253012) (lf 2214846487) (lf 2214846487)) (lf 6107619411) (lf 3391803) (lf 981870486714122268)) (node (node (lf 90067113590792198824411146) (lf 1130514568553513002) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 9224371956933029609626) (lf 963853892201398296) (lf 954862083760619572))))))
set_option maxRecDepth 524288 in
private def p22224 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12b44d3893903c20d5c5e64c3583b213ea619c1dd09f530c60e182b7116530be14882b503aa30b613989a898570a4414d8293056e22fa5d3c18b174d309e03785030a0a309a614c06f0a061414018803312c625fc613c0cd02d60562612c18d1765308e12e829b0505308608a811112e9160e2c1858b0b720fba60fc4bd095930764d5847513652d9e5b38938983708fc2a74c1989b6134c25884ad08d2117260bc505054530564a08a07022a304e183805a982302dc5f947b1813602743d84973982225cc4a9815f12ad25ce0b2816112e530464ba89a502c62562604c977021e263a10bc2171812257a607c03100f5085e10b821313a930362eb852c97c31414031806700d226a44f2818d17c1302e28183a9075a10b44f9457d8bc615f25edc0b1015a24ea45bc8b717b6125c45f4c098422256a603c03300a9301622989ec98071414281891d10ee07e40a28ba397460912600c45313512ffe24b848f12352ff605d8045808a021a5fdc12d17e5159e03481b117da08042b385dd0ad92fe6248891697ef05f40b0809500f62fd629e85db0a692fce036803b010d2fc62828871092221b2096c04f0a0e04b40bbc507007600f40bb45238b2e148604a85230a8d145e2b2856b0a2e1484294859517a5147e04a853d0a82145c28f85290b222f4e5e9805897df025417785410bae164210fc21f04112fb60d881d097d702cc4e147c180da140c3e04be98156270a5f3c10d00c12f9616183ad05e52f8e22982ee97c314945efc02904192f7623a82c307d60c825d3c06f174d2f565ea809497b7230445e849d11712f6605882b317492f5e2a585d70a812f562a282470a4215e25e9c00505dd2f46033806913552f3e036815d02be021c0218976979b00d40558115173f015404a8b9f0a51153e282854e9797141404d85268a9f0aec15141f78a0a2f320f0c50503ee0784036854f178a2f2c1118bcd837208325e5c1f70a0a2f2612582a2978f11341794bc593ee1414154819104ee268a5d7c22d0a0a2e945d5c2ab0545153e2a7817b03c207dc10f8a0900d2088450c822b032a29141a989d10162025429e85170ae6083c12189d103c207dc1108bae96db0134030454f83c207dc110851b8a0a149a0f0c1e1013a2eca0f0c96f03ee2db44e880a700ca153c5048227176606540c8818d148a268c4dd81610a3604540f0451b86a62eac28d8095046607544fb41e183c225422a7c96f03ee2db44e880a71756019410785050a06086c10689e3005200b401c8bb91376058403c85350a2e153c5e282a5032a06441978a45134628e406483eb02952f160fb824b16db14141128229071f01c41c7459b84520e3e0db820c86770cc4281833b067228bc51f8349057e0bd41608a45085210b421783a916d90c6e2ed858e85830d240c280950a7a150428b851f0b3a16441b1841905d907de1c78bb7141201a44e88bab1766026c04e81950322063452289a313760d4c08b87c3019207dc05380ab016625bc4a88a3f0076022c1988339067e28e451783eb0582052c18d85550b96166a0fbc0c900d21414281851b012a07d40fb8875029221842a7841b0a2e156c0d2451b8192146a5e1c06904560acc05881a3178302545cf855a825b05cc0968060977f14142818bbd80de055a3e1c7c302c201b44b74bbb8192025428dc53d0a7e150428b851b0a3e156c2a8854b034a052c20c81009773063429247658a92176c294438f871e2ecc28184dd09a606540c88a4513460ef41d687be871f1d941c7847b0fb12ede2828bb580e208223e0c33906551d965d985070a061374269809b013a06540c8818d148a26ec4e8841f08360fac3e18a3906560ef43b287c102ea0ce421f4bb38a0a0aa25d8c56b012a14842a24baf856628625d3c5050a062e9a5d6c50504112eae0bd85050a0605f40bf89bb13462ea60378ba781a2056a5d2c243174702545d0c573173f176c29e4b9d816a090c2b985170a7a0d2404a41e383c60aea3e1c15d02be05844c4896f0f63010c04345e78a0a027c15445e189a613ea2d7c39b01ed149e15d82a48a4b1414281851380de056a1c7c7b10a061f243ea8291173a144c2f085e70a4e14942d185af173e0efc1ec83e507be1f0c38887bb13a213ac1bf83af021e0e3a5cfc4d309f92e7628187c90faa134c20f87c307b213f23d8c5030f921f543e6841b0f6229125cdc411073d1ec60ca87b105512e661eb84fc972f13dc1ee84fc972b13b42884b9384c209ba075c0eb04dd1ec60ca87b108552e4620385088f63105c3e682910a0a1f5427685110bc2149c2df84f709fa0efc1ee87110f6210d4219819d06ba1d9c5b087b28ba7174c26845b38b66178c2ab4b8f88ce2e3627a84fa8b0316dc2e385809717168c5c4c5e30b6516ae2f185aa84b309640504b8787862e161bc838c97070a3c103c071036e081a5c0cb8105fe2a1a5c0c2fd06062a2a5bfc5650bb615ca147c505051d2df62c98b7b8b9615325bcc26104d92dde039832e96eb13dc2124b73881a0d125b8c50510e92dbe27a84fc96db0bb41b18b6b8b1e0eee2ed859c864f01cc19343b58776135c1da4b6986ea026c2144b6792920fac4a64b6380e60b145b14b65809a02fc0304b63866a0c9a5b0c4150a112d7e206850896bb178c2f040d581aa055224ac493092a02525adc1b903a5) (ReplayFast.packedGroup 6 0x15442eb85dd0a9615740808c5b834a31661d4842f0849315613a89e898a700d402a4c2f806230ba628c44d096130be0b0807897a7282410d89e2978f12c450c46b18a0e134c26e806900ca01ac4e0895f13fe1f041d683bd087e280421886b0852f08d41158a0a81232f4c0c7818d012209d4511409197a602440c6817b013a140c2828bc7185e27a44df811506a6315462889e5175a08341078029005a0564197815d13da01ac14b85dd0a6e01e44ae821d13ce0ac41178ba4852f14fc2ae8095052e068a628c09106a62f4c0c689e9185e04ec0ab817b00d208d404a85410bae164462989ed08ea31444fb4c55806200cc4ae8c2712f1314e048835317a60274281832f057a0b141d682ed05f627aa5e3c35317a606345e3858f0bb614a4629803518aa2714055811500a9315e11e8a0898ab09d45e94c5397a60634629827513b1314e0ec85e0989f0ac41244be584ea28725e3cbd3031a2f9413a809f013a140c50e832f005a0af41d68bc703a52f966108bd30276055c0c68be508ea09d44fd4be597a6313c5f2809f03a612c40da89e2989f01ac6108bd3031a05ec6278c5197ca12c2627ca2713a2282411a8bcc97cb11345f24bd3812204ec0ab818f031a2e9c0bd8991131a265c4cf8c2101560d4c4c98069046a025429e85410bb6175c2948591189e266c23a8bd31345313e04f809d0a060cbc01682bd058a074c4cc844d18970bec1774bd389621eb422689a1060e2f4a3e3c43106cd1eb622a84b0823b273c25f89d08123024409d8157031a2e9c282898d132e02ac11c811d0572311c15887ad0c7e0a6c33847ad974e26340c689970562063c4cf835302f6141404a8ba50a7a083c2ed8bad0ae6264c12481f909661eb4422411d974e063c4cf8353031a265c11c898d015604ec0ab817b013a140c2828c4b012a14f42ed8535023a25540188c4f0f8e25c4066815902ba01ec03c8331041e0cac5d6899b13260ccc23a899d0b62268a627cba7023a2554018818f133e0d4c0c6899704722634055817b18962e7a08ecba7031e267c1a9818d132e08e44c680ab02f6312c04a853d0bb614a461389710066047402a4c4b80d201944c9852b843a2552048c18d013a140c282827918522714055811500aa14a429585db0bba14f42a48537189602441168233141627ec5d6821d041a083c4b1802900f205740ac4c4b831a271408a818f144605ec625897f018a0eb40804c4d869e0252625c18d138a02ac0c78a2302f6309c4b1806518930d4c04a4c47941609e44ca4c458fba2102621c4bf0955310628289d7071e27e261fcc3f1375086e0db821a987f0a045044c35865e283a2cbc54705e216242cb421d80da141410e8208986312fc2564bf597ea02521ddc09506ce0eec29e4c2f815626fa615c9f90502282a610c07103ed086e28280710436082a3e3c1110f8d25de0528c2092a700c4019897712a601144be4c2180f2015c6068538982f17942bfc5df0afd15c62e58570976f14940668ba7184225c43e3c11d131908860c682a4808b01b405c82210089148629085a08f5b2e9c0c784ad133e142c4d145b58a0e13743d645b1898212b22d2c5e50acf177c2da4527935e2e9c4cb41f58b62171c2f441c18bbe16920abc5030a0a07040e181f50ace149c5d387c71416265c4e2817f02ae063c5118bb713f608340fb802d13d20cbc1168a1d00d60d3c5ec4bb7816201a41158bb7144e12b4259835317452ede1ab8c1682af2e9c3e38997138a05fc50585670a0e140c282815b02ae00a400e802b019a05e45db89fb1792289c60b8351184b0cbc50e4c17845601a45ec4bc9814212b425880bb178b11a42664bb78a0a08325b8c20d13f51f1e3e387dd85561f7462047c7856a18ae282862a8f5b0f541d047138a0a1e943ec82950f5918ae3ee88408a4f070c0fa82b50a4d159e038806d044a18aa293c1c3135a07d44d78505187e07d43ee89ae83eb070c2938c1b1359070e0e081c3184a07040fa81c30a0614144d282a30552092c12a8191032a1f2c5db87d7131626dc4d58117083e106c2b387130f8e1f3c0ed83db026d159e4d482330ace113424b84ab178907d60e1850517921f620e1c1c303ea26bc5b8824b0fb92dc60fa89af03860a6c3ec47dd85260a6c45f41f5974e0adc26981c30fba22fc14d81f5132d1f760e18293132e134c0fac277186627a20e1c4df0a0a2dc43d2824b1082305c0e18ba70532265c13b827b13d21f740ea826c838731044d741c1985e309461781f50a0a07040e18c2b1861070e26f850503aa269c13681c30fb930c64c58277135130be0e08c35135e141426f8c41108230bc4d3826d18621f72620c29916e130d65b884df09a614145d382b710820a644cb827b04ee1f744f48c3504d907d60e0854f03e9070e0e1886883eb2dc428282b510820a640fa8a0a987f0ab442045278a0a06342934c3d89d610742884c2b83220aa20fac2b31389070661581f50382309461dcba7187309dc4cb4c37943a0d445134bad80de2eb20e0cc2509a627a40e08c3513b107065d38c25132e01bc10784df0a0a07041368209138a27ec08b8211042a282c4b181db184e04cc4bf82690e4107d6615820f0a0a26bc5db82a913562f440c881f5131609dc4d78505055226940ca89b70322262c0bd82a313520aec12a81d503b6)) (q (ReplayFast.packedGroup 6 0x2ec403589b298cf2f444d58c2f83622ec2290c56f063e12c422684ad02f6019c2908c67185e02b405789c30982272a633c09d0a0a06ac0d88c668a430c7c25884db09a61484231845c8a4302ac0338b710ade0c7c25684b302f60d4c2908ba1812a0ac45d082488a43024418f8c7300ce1234256811d0ade05ec2908c6898e726b461889b8823b04744e14c69863e12b42598c41142e12f4508843118970c041b34c418962136c2698c6897770a0442e4b718ade0c7c258844d0a56064429d8bbb02f6149c4e28b711446019c0558c2f86a62ec22b7c31f095a14ac0c8809d0a0a30bc11c822d046627ec2b78a0a985f0c7c256852b0322027428289e9046a08bc4f289e70adf093c104431f8a56064418f835786ae08ec11e89e886af27dc11c8a26863f15bc29581910a7602440bd809d0a0a0c7c4fb89bb13a2289c522835300ce025429e85db0a520d5c504820d036e278c5f1c12518a50d5e04889bb00ce05ec1a980950a7e17742b68551013602742818281036207fc10787c302920534005800107d628e4195832f06620b145fb8a2f12de0bec3e082c1147d0c7e2b7852b032214ec048831f13e6288c4db8357140a0a041aa8357140a06c404889b700ce05ec04e8503012a14fc2a085dd0bae15b42c8820508ea28d419782bd058a114c45bcc4b14590d5e04889b700ce05ec04e85030a0a083401681ab065e28d41a88c72863f15bc295819102f6140c1ab8c2f05720c7c45b8067012a15042eb859117c631044df89e913da279c2858c76988331d40c882b9013a140c28281ab035a2dc41068c410a1627044ff8c7785620fac4544c7586ae05ec0338c72916f14ac0c882b906ae02440bd809d0a0a26a44d789a5135a26ac28582b1041a19c40d588b6863f14ac0c88c2f05720d5c048817b00d20c7c4d489af134a26b40d882b1116d30be1ab856f012205ec04e8503185e055c4d48c7517a2307404a832f0a82300415e82c50bae26c42c88c4a98eb02440bd809d0a0a083410e81ab12ae0194639c453176130be1ab856f02f6019c04a85410bae164418f8be30a7e17742cc852b0322136c2698461185e27b41f582c318e311bc1904c2f86ae05ec03380950a82175c2b4809d0a0a114c6178c6b841a06ac0e84c2f8a0627ec4ff850b07d6245a5f1c09d0a061414197802d057a0b1410689fd185e279218fc3570ade05ec03380950a82175c2b485910a7e17742cc856d0a7a176c29a852b0322027428184db09a60c7c195832f08c20cc415e8be3058a1f046358c6d18df019c4f5895d006e058403d4c6d88a62fb2635c9bf138e30be2298c4a97c70274281852b03220d5c0bd8067012a14fc2ee856d0b320c7c19782bd0a82175c2c88c2f137e272c1808be2985f14ec2958507087e0274281819106ae05ec03380950a7e17742b68599063e0cac198853d0bb616742828c2f0a160a0443888670862114c4f74c2f943e10c41808362863f019c1ab8c2f13d22dc450e83eb08ea0c7a617c5050a160a0423888748ad7140c282856b138915be29581910a7602442818505015602b405280af134a27144e689d1138625644e5821d0f8227042b5c9c9050211d41f588608a5714ec5dd809102f6262c4c8899f00ce15bc1a9856b132630bc4d1823b08a62ec405680a50a562652617cbbb0122262c29d899f013a14142b58993132208241a9856f00ce05ec25884ad089a31ac5d8822d049e26525d8cbb103a115ae5dd853b133e0d4c4c8856f0122262c033817b046630bc4d184b1095a11340e8856b0b7a151404a8c6b815a02bc4ca84c1133930be5dd8991046614ec4cf83530ade02444c5806702f630bc4cd83eb08ea263405580950a7e17742b68599063f0804245831e985f15bc04e8503065e0af4162845313320bec17785950b0b16f42b581d08a772eec0c98195132e26341578bbb032626442b78195132e08e429d81d1089a12c422989a28adf027428281ab036208344c9453b9776064c0ca89970122262c4c8898d0156019c11c817b0ad615942de85db0a8a15cc29d8c470572092431584b3092a12b44d1453b83262eec4c680ab0122262c0338991032a265c11c817b0ad616f42a280950ad2175c2c2856f0a76136c2698c2f132606c414082a1040a127c4d184b118d312b425f845c985f02440c9898b00ce2634055809d0a0a082410e820f185e255245bc23b015a025429e85410bb6175c2b9856904920744259848f089a22da5bfc22d096212b422684b303a22dfc1244bbb84ee2eea633c20d1381177e0ca89c48ba3177c2e884d098cb083c0ff4bbb977626fa62ac5030a0a0a4c14c886497c3140c28288a9053620e25ddc0910a0a02ac08a8c55032a09dc4d48be113e631941518c6713ee092c1a9817b013a141410489e5046e2eec0ae815f02c225e43d8895c98cf09542564c658a9e3152631c20f0f61315613b8c5498c330342bb45538192019c2a9814898bf02444d780c900ce0454055809d0a06015c29485db0a2a003c607c2bd065e0b0c50e4b71813a14140d581b116e115761808a1f0aba0bec50d455d812226bc064806701fa065c08a80ab02f6026c2ae81010a92176c29a855b18be0694217837106620cfc607896298bf026c04e815f02c225fc4b1804318bb0cfc044455d8a060ea42128437075628822a9c5030aa6) (q (ReplayFast.packedGroup 6 0x14c25684c109621134048830d18422f440bd855c8b2f02740bd830d184202445e884b1089a047418384bb00a612b426084b30f8e157650082350a3d12ee281859f0b42175c2c485910a8e0bbc04a82bd058608d424ac32f13fd0eee21883ba823b014c25684c10962113418687ad012230845e8817b0a0e134c28284dd023a055c4d789ab137226d40c88195060e269421f83bd131626dc21883ad0a3e07f442b411d80a612b426084b1089a0c343d6848d047e05ec24a8a25147a06440ca8301023a268425d8a42892b125424c855d138915de08c81008abb0c1c0bd8191131a046406483ad00b61d9408044998bbe273224ac30700a612b426084b3096211340bd8503092a105c0ca8247143e0454064849905de163c2c985db0b9616742a6836718b2040224cc005001a317a24ac3070962113424a812500b614a42ed858f05de0b0c1224495860e014c25684c1096612c4226817b0932064424a84bb8192124a24cc09d0a06287c21883670b3e175c2c88c0f05dd125602984ad098212cc4ce8431024a0d9c02d8c0d0b3d124e08a849480a7014c249854f141512561d6810116fa0bc2249c30d1842014c4fc8091135a141c282828109260d5450c84ad0f5a133450b8307069a283c3e089c302ea258418ec1610edd080e101848b06390c6611a8281001600340a783190409124e048830d18422f4402989f9046a05ec04a85410bae164404e85030926285c183849505de0af41618c34892b11342278bc68927150c2e585870122014c4d6830d02f61eb450c89c3092628540c982751329124e61089f9046a0a0428582af05410c7e183851e80a7124c117831f095a0c343d684cd09621134029809118422f440bd8505134a27044e78281060e147c1a689c90f8208944ac82130f3d124e18f830d096211343d68053012230845e8817b0bbe27044e289cf139a08ac0c8830706a6263404a83ad0b2d0c7e029854f138a124c1868c210a9e14ec029809117a205ec28289d106aa02542a089a513820ae42eb8281108a21042c88475063d124e029854f055a271218fc355013a140c24e89c9065e0af416282ef05f6271a122c09d0a0628d419782bd058a22da100c30d184227ec0488bd1013a140c01a81af001e080415e81f988ea3092029c2b300a60c34256854f057209140fc8c210a7602445e8817b0a061414249831f1376282461f856f107221041128ba5173a0c5c51f87c114710c7e048830d18422f440bd831e892702441868c2117a205ec513831f974a124c24c88be83f312b41868c2103f2289c4fd84b7042228940ec89d883f309043158241041e12b41868c21012205ec04d85030a0a07e441c8845092226ec50487c30422084c4f1896f03b2291c25d8125147e2f0c3e08317147107e62568091061a30845e8817b187e07e424a84b70a7a281c0ec85db13aa14a45f14245861a014c2a782b91842141412282b31182210c45e81f9053627ea122c30d1842014c256854f0a760ae4048817b05662f442828bd51182210c45e849f187e289a029c30d18420c7c029854f098e0ae429d824503b2088a290c355069a28e2122c1250489091e5118193132d09162598091061a30845e8817b0a0e09141238521032601d401881750aee084c3ce89af132e15740b089768f3b1414158856f0e262f543d7849f137515de283809100ea05d40c9830d184205ec4d589fb1326058415885530a5b0a6c3be4245806a015429685d70aee0914627821113f514861868c21012205ec04d8247032614844c789d9134e256c5e789d50502154a290c1d90619091e0ec89de80a70c7c048830d18422f440bd87ad099a091c029822b042604942908195148625ac60987c10a5228d42ed834d0aeb14f404a4521848e014c109830d0f5a1334259809118422f440bd8575182614844b6834d0f8228da2bac24700a6084c115830d0f5a1334259809118422f440bd85290a5a176c2eb853d0aee0254627834d12c614c63e08a1c80a70c343d6831f096630840298a05032a064c29d89fb1326313c6308c14848f0c343d684cd063e12cc0488c2117a205ec3ce82250f82091c50289ff032a0d3429d8ba2848f0c343d684cd18421e7411287c1063e12cc0488bd102f608ac2ba81950a62091c15889b3069a2f522bac30d012230845e8817b146a0d345d1424784560c343d684cd18421e7411287c1063e12cc0488bd102f6140c28282b90a620ac41408bd5048e20e442085770aea0c5c2eb85dd146e14b42b6830703fe000c02c479d861a0c7c2598c210a0a306c15c853b0a620ac43ce829b0f5d14c618687ad144628940c98307132e091408a857900b616f4298456f85620a043ce431f86a612cc048830d18422f440bd854f063e14ee14b822f13f514ae04a8ba30a7a176c2b98c4f13f608444ec45219842281c115831f812a14f42ed857305660922186c09102f614ec2958191063e12b4259856f0a4226a44df89e913e60d4c03380ab012a14f42ed8573061a313c4f3430d8a4226fc05580911352019c2b7817b0a7627cc1a980950a7a176c2ce831f095a12cc61884c113ea27bc218830d06cd148618f853b013a14145b88521139a02ac6208a1505622dfc0d581b1041a2812290c56f063e12c4226809102f6027428185050a422694055835318ce083401681ab065e) (ReplayFast.packedGroup 6 0x5ec079811d144e27ec11b8095013a140c2aec32f0eca0b1450d413f828604fc2a9c201032a047410081e103220c34610850309a613741de8045094308dc4c98a05075a23e425088fc808b08040c88053061a0574079844b012230845e8817b012a14f42a085db0bae14a42a5849902c2154c3c383ad12d601145e689de8aa72554092804518a6263a24cc17b093226341d6857684030574079844b023a014c048830d18422f440bd89fb144e271411b815f02c202544bf89630a7e01143d885dd13b2083c28c856d040103ce225811d01220c346108bd102f61dbc04a80f303a90cd60ee84c483ab0474048809d0a06212c1978765058a26c2079c33501220c346108bd1089605ec08e876f012a150c2e585bb0a7a176c2ad80f30aba282450089c103aa154c502850b086210822aec0f301220c346108bd1089605ec08e876f012a14fc2ee856d0aa214f42ed852900a60a040a4800903fe083c45f41d581e60cd4048830d18422f44225817b023a1dbc04a853d0bb616742ad809d0a0628044e083010aa628141f5843113fe0d8c0d7c331065503ce048830d18422f44225817b023a1dbc04a853f0bba15b42a8809b013a057407981af12e60754140879d029e002406381ff1302083c023808683ab27040af897a835f03cc0ae833501220c346108bd1089605ec08e876f012a14fc2ee856d0aa2014c04d809d035e0a040ea814f0aba00242b581ff041e021c42b830112d106be0ae833501220c346108bd1089605ec08e876f012a14f42ed859d0a52014c04d809d14022704180816112be0114021808913aa0cc401a8363033a015a079c15d01220c346108bd1089605ec08e876f012a14fc2ee856d00a608fc0a181d50aba03cc001803512a627544ad8c6303fd03ce19a8091061a30845e8844b02f604743b780950a7a176c294850701e610bc21f81930f5a06bc4e5898d12ea0c040888056835f057c0d789708f5b0cd428380f3087e064c217830d184202445e8811d0ede112c0bd80950a7e17742b6814300a607542ae815d0a7a176c2ce809b013a15ac3d681af1396256418080890fbb0cc41b141af866a02441868c2117a2112c0bd811d0ede025429e85db0ab614a408a805703520c043ee8a3f08e22802079c30d184202445e8811d0ede112c0bd80950a7e17742b6814300a615042eb81d50aba05040ae854b0a0603cc0c98425075206bc45b898d12ea25960888100916f057c3c38970835f02441868c2117a205ec3d6878712b227040d789bc8f5b264c4aa898f035f1ec40d78c648f0f0454080455d82c227044de81af042a07fa079c053023a112c048830d18422f440bd876f012a0cd40a181d50282057429f85dd0ada1464148809f013a141c28184dd032e15740af81610f5a032c2b580f30f0e22dc1cf82d9065e00bc1a181ab0f62003c10782c303fe27fa45bc0cb09be09b407c47ad8a0a26144c489870862142c43340f389be032c097856b04da03ca3c3c09b013a140c195808912ce0fac4b5456b861a308408e876f089602445e8817b0096010c3ce89648abb0c34610811d0ede0a44225809117a205ec04e850313a227044e6879d0ad6271c162832e83ab0754186433581220c346108bd1089605ec08e876f012a14fc2ee85990a7a176c2ad8335109622dc50489ff058627043c3855d0aa628141f58c708abb14f42ed852900a60c34610815d02be01144bd89d5008600d43d6855d13f922de08e8335109602441868c2117a2112c0bd876f012a14fc2ee856d050222dc0ff820f12ed22de08e8091061a30845e8844b02f61dbc04a853d0bb614a40298003116e0c1c02c4977823a0cd4425828101220c346108bd1089605ec3b780950a7a176c2948053117f215c45ec307116f07540ee89e117c6273a42bc091061a30845e8844b02f604743b780950a7e17742a8853d0bb614a4029809b03aa01640008031006a05244de8bcf12b5212e1868c2101221f0e0ab8c1d13751ebe23a83208f5b026c04e8c5c8aa702441868c21135605ec2a94787861a30844e08091135605ec283895f02ea05843c38a050aa7064c4c981150aa60a4c0d147878a06142c1f587868edf08d462b433588960474048830d18422f440bd809d0a060cac19a87c106621dbc50489fd047a1e763b280948edf112c048830d18422f440bd8235012a1d944d8896500622fdc4e347658a7a176c2948597806e157617d8058889704741868c21012205ec1aa8353069214844dd8a0903c2291451f87c1144e064c4b7828113a2268c0b08245822a154a08ec053061a3084048817b013a141c2818505095a1eb4260811d06a60d341a48a3b140226d451e8a31032a064c183832b065e272c50f899d058a0a0408a8a29068a154c425815d089601144ee411d80a612b426084b30962113418687ad012230845e8817b013a140c08e8245140e28f411a8301012a12ec2a083650bae0cc42c8832b05de0b0c51b4245823a12c42268091061a308404e8503060e09142ae82ef057a0b0c19789c88abb2f440bd85910bae150404a82351381091604e817b061a30840488bd10962113408e8307097612b425985030b2e15741b3842f048a16442c985d70b9615042a68095046a26ac5028193084a264c1d4811501920402122c50305e20bbc1d482c3084a09122aec307023a)))) (q (q (ReplayFast.packedGroup 6 0x219a424c50500e207dc10689ed035608ec310cc05176101fe022850300fe1884039832b065e0cc415e82c5145a0bec4248a3b0ad701cc281832f004215ac2564849869202bc25684b1096611341b28b6b10951886424807f146a019c02284ad098212f450a834b14862814310822b0962113445bc0ad069a0c7a424c07f14762124502862100fe28d40228505116e14da45fc3470586212a45bc4b1089a0d1c0578067046a025429f85410bba175c2a8856d0b220c64425c30105dd212625684b1008a14140388209041a007c050825317891eb62498a228c4305f44e64579815a02944b045538b2215a417782fb17da27aa160c59d06c901fe1f5818500ce011428282c100fe12b425984c10696153450e89ff141e0a94056822b055609242bc85bd0a8a31222a6c5030aa501fe03f85070a061534039832f058a10fc310879d86020bec51446218a0a214c20d88488a9b0b042a64493808a2eca12cc5e704b10b061f5807f008a140c1608359095a12c426084bd089a0d2c249851d0aa701cc19780210ad5147602284ad09820d2c3c0851d0142014460c451d941e14143104493830a019c10081d5140e0d4c052822f063d0d2e2828071041a007c2a942c1808a141c28182c100e60cac1978021058a028428e834485830b0411a834a85830fac0c280670a060b04249807300420cba310c06d12ce089410986208f03283c4ff82910a0a02ec4e482b90bbf259c112856f842615ba2b5c50300e6212c19545538a0a01c4104820d014206dc2ef451d81722f221a5c3eb030a019c51880af0696025429e85410bb6175c2ce8591095a12c4259844d09430d2c057830106ce1064178449585da015c082c3a9021a0412249c18509410b0628289ff00e207dc10681ab0ad501fe0a2807f008a141429b85050502147450281fb803e006c106407f80fe011428184ad0aa601cc195832f06da051e01080a080ff154c03985030656141c19782c5068a0af401083310aee12540fd8147028a011425880a1089a02e403f84930582287c60d8a1089272704500899306a60c042494553892a15361f588b6892b0fac28185050502153400f801b0042083424a41fb828a0114282804f03f6147429bc2a91445147603380450a0a0a04502807103ee08242bb820d13e628d40d581b7047214743ce8a3a8a3b02bc1a3855283f7013c2a683eb028e050c0a28067008a140c1a987ad0f020d645d98203143a0294018807306560cbc19882bd00f614e429b85d70bba147429f800f03f602523c0c14507d6013c2a683530f5a0fac45b80730a060cac283832f058a0d1415e8331009e011405080b900fe0b045e58a1e8583050c18082c103fa1e0245bc0450a0a215e1548a1c8f5b013c02285030f5a14c44ff8073065612b4425c36d01411eb602780450a0e140c3d68073065615dc19789fb058a0d1405080b917951eb603380450a0a27fc50e8a3100e207dc10482a5015e27b41078baf0496283a3cec4ad014213042efc0bb045115de2828071041a00b4281832e8ad728c44f680af069608e42a9c4b1089a2ec22a6c281028a12861a983eb00ce140c25083590a6227fc4e0820100e60cac055803106622fdc11781d5095914c626d84d300e207dc25684b1097a1172250c35307d6019c02285070a06141424c807306560cbc198802d057a0b141a2807509420b0410682008583019c057830105811286282822f0142083405c89f8893314144e489ff146202ac03881f7041a0c044f681b70472276c04a80350a82303402c444b948a0eb44d1430d92d61f0451d424592de1f0451f42039446287c4b183eb0a610806502895f14020fac3e089fe83ab27e42608a00808b011405680ab061a134c61989c2834b0a040a7413f8502047623a8319040503ce4cf83eb133502462eb851c80a71dbc3d6404581220c346108bd102f604742258045137626ac0ea823701290116079811d061a30842818505027e01144308053032a27ec513856b08ea2872029c503027e1414022886110ca15dc225811d00a602441868c2117a205ec26d84d3032e12840f08095093a12440d2885f10c6154c22b80c90986211c180899c808b04fc2bb80f302f6011410081950bbe09144cb42018aee112c08e8091061a30845e8817b032e07841008095046e153406489928403011424c80c90f3901162bb844b023a050410081950a9a011209fc13f0aee03cc225811d01220c346108bd102f6215c0d280951096128628184d309ba0ef40cb84a103c106962bb80f300a602441868c2117a205ec04d853d0a7e176c2ee85290ab615440a580010192265c4c68195133e04940d28057085e10c4183899d06ea130c4d04857827e15dc079844b023a02441868c2117a205ec0a38499012a1534425c1950f5b27ec11b8a268a9b0c34610809102f60274281819703c208dc4e08993140a0eb41f5878713fe153419785cb057a0b142c982ed05f627f224cc0f302f6140c29e85410bb6175c2ad854b0932105c0ca85df048e045462d8786893315042eb854b0a7a176c2ad857701e602440bd8505032e12643ce81151756068a3cec577013a140c4cf83eb13360cbc3b282c5133115de079844b023a02441868c2117a205ec07e8191048e27ec5138237012a14fc2ee85990ad62f7450e456b81220c346108bd10896) (ReplayFast.packedGroup 6 0x25411781d4865b31041b5832d09330d341a489ff0a6228c21b5c22f0472279a196c18300ce02542a085d70b2204fa100c9e504f2264a09fc503008a10b41d4813f0586314417941b5940210dc501413f93fe14c424c407f80fe06d409f82010f5a0c36186806703060a04196430d814a02bc186432d948a08dc1b5850306aa01cc04a853d0bb614d41968a150a3e128c51d87c1066a25aa251c50506b212e42648877093a21ca196c36b148a0d5411b80950a7a176c29485410bae1644251853f0bba15b42ce8045028e28ec196884b089e0774521432d846e01cc28182bd001a0cb4102833112e612441b244a3948a0d5402284db09a614144f9846108a6192c17782f104f200141d4899f00ae115e0868108840301fc0da8a45027e0d540398067140a07dc4f9823b08a608042498a230306115a100c201027d115e28f836b8a060bec1808a2d16c628ea09fc1b5027e02ac4e64313889e21b2150c9f3148a136c2698505043311840a0c45310d904fe0da8a35008a141429b807f036a29141a88067030608f404a853f0bba15442b685990282308409f8a04828301fc0da8a4506a2019c0c1823d012a14fc2ee856d13e605045028475050206c41024141836a01fc522835100ce060c11e80950282285425a820380e208f42828ba3041e082c0db821913bd0506038853f0bba146429e85db0a6a06d40338505043a0824106896b041e06ac018895b00f20c4c0a0800e836b01fc02287810eca0dac0da82a1015602940578203094e153a150c76500fe1e041b581b503c208dc0398353030a019c28180950a7a15042a285db0bae16f429a859d0b221734150854f1416115c19a820288af25d425c845709450a8603f835300ce06143b2878106d606d40f08237012a15042eb85910a7a176c2ce80450a0a051c15089770a0a25d443a845780e6140c1808457091e154a22bc30100e6140c25242a1808a051c0338185046e025429e85db0ab614140a182a1143e0a9425382ab13310a8604a853d0bb6156c2ce85410bae164415080730a060c0422b854d0aa70d9c1b2841906620bb415e832c8a9b123c46f4457812a14f42ed855b0b3a15042eb8591054215142de85cd125d0a8602281470a0a106c4ba8a1f054a129c15581a6836b0614033828100a201cc02281b5014602820dac23503e6140c1a980450a0a025429e85410a86176c2eb85cb0b3a16442c381b508ae142c15085530c9e1f045b1854d044a21dc3d38241141a0bec429464f855a28422a9c50510ea140c039835306b2132443b848f0602129642582f1057a10643ee832c88af0d4c11a80950a86172c2c385410bae164429e85db0b3a14d450c845712ea212222bc0730a06091419ac213035e256a0dac353012a15142de85cd008a14140a381b50a1621d422b848f066a21da22bc4a50966115a0dac045028e0d4c04a853d0bb614a40288a3f0602154c22681d3036a278c01a80588aa702542a085d70b2201cc281884b057a0cba1b5c781008a0dac05580ad015e219c253c14713950dae3b2807f0c9e078411b85030f0201cc1a9818500ce025429e85410bb6175c29a859d13020dac25389870f822d8c195832f06620af42a9845318de26fa253c35300ce06140f08237012a15142de85cd0a82175c2c8853d0bb616744908453094211e4253492186b213240f0823700ce279c25c8c0312610dae2c8823700e60114281841b12ea261c5b1854d06560cbc01082bd0142154c1b5849d092e24824c0c07f06a6019c0c287650c9e078411b80950a82175c2c8853d0bb61674269878109b611840228505028e261c4ba899710e221d42478980932f019c0c28237012a14f42ed855b0286265c4d0c0450a0a27a415282ab137e266609281a2932f15142de85cd046e114c497414780e6140c0a34987808a14144bbc2a9143d193e03f87810eca0a044bb850b0a0a21d426984db08c221c42478877008a1534264850b0a0a21d4269850309b61184438848f10ee193c03980450a0e0cac19780a10a9a261616280b90689260622983010f8e26fa4bbc27313ed051e0608147065d25d618080730a06107c20d82ed06c60af4198832c92a70aa44fd47658eca15dc3c041e183c2289a3b2c765092627ea433c5790f8228422cbc597145d1d963c0807f06a6061403385030402219c610876f012a254c5b1876513f925ce282885292a73084500830106a6019c0c2876f012a15142de85cd0a7a176c2ce8a090a1624bc2278a0703ba13244fc84b9126211f41b2492f92a6129a100c073008a141405180a5015e0804106801f0141219e03f829106ae140c3c0807306a606140338505012a14f42ed853510ce24bc106802d065d256e018807c925f142c03f835300ce06141488357012a15142de85cd09a6136c23089e508a624bc4a9c4790949219e0398067008a140c2828a0904120834107802d036e0cb44f18331067600d403e896e90930ab4150478190ce01fc1f58a39008a1414424885713fe1414140850b0ca6193c05080c10f01115e282887509b6134c43b81dd091e115c43848f99472136c269850511f1212603f83eb14720d4c0c28067109202b40528a0f043a259a47cc461180a21c2433c3eb146202bc03f8a3906a6061403380450a0a21244ff885714720a042858a310a0e141421f89c90862)) (q (ReplayFast.packedGroup 6 0x1154266856b0b0e2ecc5058297144a22dc50e44a3846e00c4006807f00ce30640f0835500aa17342c885d70a8202540be854f13890c9626d84d3095a12c422e84bd13de08b45084259857a0b0c3b28a308477287c21b8a20846f00c4281807f008a10a4217842d075200340338349060208ec610807b03c2153c4fd8a0b046e12e41b3859f0b42175c2c485910a8e0bc404a8145094508ee18083490062140c03f8045085210bc21683a9001a019c11d81e10b9a09640a280950a6e0c9212cc4d309b61184327879e84770c0403d40318a0601fc0228429085a003403385050062154c11d825903c214841b182370b0e025425388568b0f14140be82a91389129e16183a90a7a15042ed85d70a52164445e82ec86c73084282895284b301142838505095a130425f8a1f1396110c51e82a507b60c1c12c81250bf508ee022850300fe10a42a9800d0a0a215c006807f0a06011421683a9085210bc018830100f607841a480670a0a0b0c176858f0b22176c2eb859d0a820d9c1b18333062a08ec04a8145109d08ee61082370936257c37f813d817216ba03dc349095a12c42598075889a1e02018c00d00fe019c0228c4103c20d54325823b00aa16442eb8541012a05f401884a7139100c60068c4103c20d5403380450c9608ec03f80550b22175c2a08095027a05140be858f0bb614d409d85070a0a0c3c2c3824500ea00c403d831502ea1dd202ac3550a06011421683a90852015415e82c30eca301423882f08ecb140c5bb423b846e08ec1ab89e513de01c406085e78bce028202ac3550a06011421683a908520bb4179830508a60152325c00d188207841aa850300fe0114214842f085a0ea403383010c960c943b284530f4e08dc04a817d137d1d9603f8503008a10b41d48429085e003462081e10602192c192835509a6136c230806705e21e7c2c781450286176c04a855b0ec91e9e2818505180a114c039832f13ca00b4106479f86aa2fc43c0c2f116d60d9a192c3550a0614f42a085db0bae16742c8836305da0bc419882bd064a3012325c301001a31040f0835509a6136c230850300fe0114214842f085a0ea403382c305da163c2c885db0bae156c2ce854106ce0d8c18a864b028a050c04a876584762682325c4b30a0a21d424b864a8a6f15042eb85910a7a176c2ce83010a060b0c45f82ed08a60ea44f38425097214da327c4530946279a325c50517e221ba2e6c2310476279a2dec2791319003600680ab014a02bc4ac806d015a270c1228281014601142d785870f82272a2d7c0510141161e26d84d30a0a310423089c913a226fc23a8140848b270410e8958827f25a410e8a00806b11fc0ff400d827e140c03f8045001a10a401a8281046a0d541a482450482154c18ec56b06330c64256424180e6140c19782c5008a10a4195828103e60a442828c4106761f0421b8369044a0ae418e856310a21e7c12088328ac70c1417d8a2a863b141c09d81750a0a28344b089c305f60c7219dc27313dd09160398503065e0b14022832b00ce04ec2838505145e0cec12282fb13a205d418e413f8a0601fc022800d085210b41d48073065e0b1415e832b066200d411a818300ce025429e85410bb6175c2ce8591027d154e0398503065e0b14010832b028e028405c8b72827f04fc176830505f628ac21b8a28801b00d408e800c8a8b09e44fb41f78562210208ec281069a0d24290851d1461003601a823500ce060c04a85410bae164429f85dd0b3215b42a8828100fe011428181f7023a10b421483a908e200341764471860a0c045198437146100362b68067001a11c41024537885e0d9a08ec281046a060c033811c863312c422a84cc83ef00d411a80670306025429e85db0b3a0a0403f80450a0607dc51c84ad0a3a10a42598a31085e312a0fbc035046a019c0c180950a82175c2c8853f0bba15b42a8807f063207dc0e24267860a29020fbc0450a060c040fb82ec838b0114281842d08520ea417682f3060a11342588a3f086e290209fc50306020bb462c8362806b060c03f80670a06141401a8073065e00b409f820d036b01141aa8349141215ac500413f8a0601cc197802d0a0a08342818045085210bc039832f058a0af4195833113fa06d417d858f0b22176c2eb859d0a820d8c04a8a010ad61dba01ac13f06aa04fc11e818300fe019c04a85410bae164401a81b7984227fc61082c3036b0114281842d08520ea41768305060206d201ac13f00fe14dc038823d00ce060c04a85410bae15a4282803513da3014635403580ce025416184b5006901564f8843713dd00d6038853f0bba146429e85db0ac614a40338505041208341078017005206ac0db89d3006a003c02a81c500b2031c0868267060a0bec4bc89f10b5e27aa25ac2c3012a15042eb8591008a140c25a4537847a019c0c180950a82175c2c889ff13ca011428fc503058612d6229821f85e607de1d4842c827f01fc09f8521141201c40fb829106ae060c03380950a7a176c29480450a06087c1828301148228fc252c4370851087e038850500b200c401a896f043e278a196c53d0bb614a4504807103ee27dc022850517a6314c106810d003e00a413c8103134504fe0c18067008a140c214842f065a308425684b1093212cc22a813f140e163c2c883070bb6175c2ce854106ce) (q (ReplayFast.packedGroup 6 0x1409341a5869627e2082c0051416060c03381fd143208f404a85410bae164429f85dd0b32014c508800d008a140c12c8c2113f204140d28305033a129450942599432015414e41fd800a282c0c18053142207f461089f9095a041425e8307142d07f60028a0b0306019c1b580950a7e17742a880051416060c0298a11001a019c29889f9185604140a7814d060a0bec06180c7019205745098a0d12fa2654097804b073603d2029c34900a507564f681af84f2266a0c2c067001a31545d24053800a153c029407597f2244a029c359000a09642648301001a0114281830d184207540298183030a0784216842909720cb41d4842f00e9014e12c830d1842014c006800506b213240ea830100ce140c04a853d0a7e176c2ee859d0b3207f40f089fb0972099c3678365035e28720fec259061a30840298067012a14fc2ee85510a7a176c2ce8529001a00141ac84c903aa0c040228363050207f21b1c503141212e448e83670a1610bc2148a04861b0d6400282590992003403384db09a60d5c230830d012a060c0f0832d14150c3626984db08c20d642648301008a140c29e85410bb6175c294859106c60ea4216829d065a112c027830c865b12e40db430d87520114225845700b50a7626984db08c2140c50589e7143228542858453122d09661ac800506323062082c067000a0a5c04a85410bae164429f85dd0aa214f42ed852903e6003402285030a0a30ac321814f0186002c00080c905da015c0828994847f019c04a853f0bba154429e85db0ae614a400689e513f6000c02c844d000212a40a784b3052609220fec00d00ce053c000805883ab140c2828c2b1432218443281c58922218a0dbc503123a246424e8914834b282c01a8a18800b01140028349069a0d4c0a581470b6214820a5c503147628c42a98428800b01140fe8004806b140c28282810a162192002c0450a0a0aa401a80051842003403380450a06075402980950a7e15042ee85d70b32164414e814b034a06742148553036e11c416182670389052e0338005184200d40ea8053012a014400680450a0614140a5828110ca191c28580a1018228fa0eac23f095a12c42d884bf03aa113450f8259147a08d41838bee853b27ec50f81e1028e099c50e414b806a0014610800d008a140c1968a010a16051c48d846f13fd00d602281fd008a141415480051842003403380450a060c0401a814b00a6025429f85dd0b3206944fd81e11446099c2148553143906962a085d70b2214fc2ee85990aa20014610800d00ce0114281819d085a10a41d4855305da06dc00581a4833b00340338a45140a0c341338a3482970c040028c2100f6052c511407b86020114281842d08520ea4217807a829700342818505033a281201ac005184200340338503006a014c04a853f0bba16640a589fb03c2099c50e80730ab9052e2a185cb0b76105c0028c21001a140c282814b0a16219421082810862270201ac301000a30840068067095a12cc14e803513890eee199868e806b105c01a83ba853b0014258844d095a12cc610841706020d6400680670a0e140c282843f053a06744e0429d8a0610c43e386c30975099e16187ae83fb060c2c341b78a82175c2c881b6830b060c0c28a22806b0d642838431087e140c282885d1212241c0fe829d13f5001602285050552001401a8a1f0182003402285b1046307844f4850309b6134c22984610d8e1b240504035800a00d4620804506aa14840a38a3e806b060c0028067006a31041ab80950a82175c2c880550a06011421683a9085228fc21b8267046100d6002800d008a140c620803513e627bc4fb850b01821b4436a80a0806b060c0338c4106ae00d404a44a394762814060851a806b0d5c00680450a06136c269850508c200d422986c71226217c48b82810a1612445028321122900d629f85dd0ada003403385030a0a0cb414081b1006a2182175c50b05d6245c17488ce800b0d2425189e9000a00340228503085a10a462083a9085e078428184db09a60c041b1845308c2163c48b89130bb612442ce836689470d240028c4106ae128a28dc0710141128e2818045085a0ea46208067030602542a085d70b220d8a211c07306550d8e18082308007025429e85db0a5201640018bb086431414038820904a7094c05042eb8a16108a002c00d00ce140c26d84d306920c04620835708c2001451189e903c206142298095122e244c29e85410922176c2eb859d0b220d9c20e8230800b31041ab834900ce060c0028094846f279410e895c833b0a04423400586920c0462085410bae1644118853f0bba16642a8853d0bb61674294818309a6136c230800d0a06052c002807306560cbc19882bd06ca2ffc425400586b2141c21f830106920034033800510963014229832113e626fc24787c682970d64283843f001a140c2828a4513a20cb42188bba800b00340338503000a002c16182eb00ae052c4e4819d120908c617682f1057a0b0c3b28c05147100c64b1821d13f50036022800d0062028c05580a5138a256403685e6824f011428d407f812a2f5c080403180fe140c022842d075210a40068067006208dc251836303c2153c1aa8a0b04762714118830502fa049c04a853d0a82176c2eb85290b22129e02b800505d90d8e022800d00ce12b42588363089a) (ReplayFast.packedGroup 6 0xf6c1718bb70f3a08f2004c36b000a014c0ea806b069a00245008c2f13dd02960068005135a26cc117806b183212c42268455137222dc0c089a480f70a5c29d89f880ab0444603400d800a055c02285030a0a003403d89af03c201bc0ad802b03f2015403dc00d008a141c28180a5184201ec0a3821f06b201cc195832f130a16ba052c00d000a011428180a5085a0ea40a5807306560cbc198802b057a0b1429289b11376300401b82fb06aa0bcc2c785db0b1a0b5c002847b02ad052e2818045014a10b41d4800d06ae01ec0a5423d8a0a1d1414d87288297148400289bb135226cc10f84530586086c17989a70b2a06b42c240a589a6003426d846106ae0014022850300a608f4039832f00560af41628525136226ec4db8c0105f60d5428582ef0df616442eb8541012a02940a587c112ad08f60068045047a01ec11f4241974e07f211fc4d309b611840028045136a26ec4d489b7043e0304285845300e21be4050423d801a00140298357008a01ec0578521000a26ec4d489b308a6002203dc5070a06141403d421f800a1f0a0a3c00502ae01144da89bb028e30720fec545134507160c389a3133606d623a89928173282422989e4801b16c400280450a0e140c28280b9001a16c400281c5095a06d462041c58a0e140c037806d00e6255c1a183bb136506d602282570b5d06261d68964827f08e44f2400d800a011428385030a0a003403d89ae801b16c400280450a0e140c282800d017326d403dc06f177e056c00e80cd01720282006c5b1029612b425984b1089a04fc11a8069000a140c1a4830100f6014c04a800d0a7a15042ed85d70b3a16442508365136e28d4198806f0655052e05580af139504fe00280450a0e140c2828c41184226ac0378bbf02b603342d780b9817205e2093c2ed020b0c6c2944055800a01142818505135e27ec0378bdf02b500360028157062a0032029c1870312267c5d389b6801b01ac1808009012a113429e84ab0bb612cc160400980d6148c45f400589260414022800d000a02b405280af00120154051850300a6258c0f0806d0f82287423a86cb014104764f481e10a06136c269846108a6244a029c503008a00140518505001a0414140864700a5041600280ad17d2001405280ab048901d628184db09a6114c23086c7122e142c25140558a0614145088a1f147e04fc140803510c211d40a54009808a00242d88005015e02b402a8a0b050214140068503014615e403680538c860282004c005015e02b42698a1118660cec50f4005800a049c0048005001a140c282807500a6041408e828110c2219424f82b913a20ac441c411d8012014c1aa81e080a701d40048045038a014c028856b023a0d3450e411d895a01142b5800d0a061414140851d10c2191c18880a106da2152029c1c5036a01d4004800d027601142838503069a0d4c0298a23143a10a44e287c116c610dc0ba89630ac605843bf405380120d4c1a68053000a003414081fd048204720fec1f30a06141451a87c1044a25ac10987a0838b01d40298a1f000a002418c8053069a0d4c5188241147506d60028a0b001a069615c819d98aa2f8203ac009000a003403a810506aa078415c89d1030b0ac45f0410586aa286203ac00900ea06d424c40758aee126202ac1a5142100260028127030a01d402981fd00ce04140028055184214ec04a853f0bba166429e85db0a6a00342818009143e07841338a1d00e61f0419a89628013061403a805303fa019c082800500aa308429d80950a82175c2c8853f0bba16642b68551001a01142818505050221844328647029e05340058009018e05740ff820f042608440e2823d006a127410f819c847b26244b789e3009208f20e2c5050a06219443084c9038a28fa0c2c07503fa019c082800500aa308429d80950a7a176c2b9800d141227ec29d8503056a0ab445288a90922092203ac1fd00ce04140028055184214ec04a853f0bba15b42a88075030a12c42268455063e28920c2c051000a003403380450a0614141408647029e00240ff8213063215ac25880a10a3a113422a80bb116e25b203acc210962113422a831f140d015602981fd00ce06141ab80950a82175c2b4853f0bba15b42a8853d0bb614a40828005001a01d402a823f050227a463681e0847f134c26d8461001a019c281850510c22194323814f029a217c00480c702ba12740ff89890b2e083c109804b12de08f605d808680ab134c0c284db08c20d5c0fe8105001a019c281850500aa27a44fd81e100e2114c4898bb1122e06ac248820b041e2e8a02ac00d00a6061426984db08c207f40338357012a150c2e585bb0a82175c2c88503047a27dc02a82eb13e508f6006800500a6061403a84d309b61184022834b0a061414504845310be0a6c48b407589a6136c230850313de132451f845300ea24520c2c18503fb060c0be89c4830b06140fe8005052e041400680670a06141404a853f0bba15442b6823d13d20a04323814f029a00240ae81ff041e084c108895d17fa274a11ec5410bae15a429e85db0ae62fb42268451095212cc25e824918aa28920fec00500a600342818505143e0a0415a8c55107106160828053000a0614298832513f6060c11f8307183e281a0c2c10500a614144f78a01143e08e403882090306083c0c24105820a))))) (q (q (q (ReplayFast.packedGroup 6 0x5ec04e85050b6212c44da844d068e023c10e820d12ae06ac03f408f936616c44da8347096211344d4817b011e02cc4d2408f8472319a03fc0a9176101f623a8c4480a7141c282834302ea0804140807d04f227bc4df805312b901f6282898d133a014c4aa40798a0a25ac4e68a3b00a705841998770803f141c21f80030a0614145b3894d129624ec218885c800b001c0028a1d003e01fa018c27713d1007e4f48c4103c2114c26984db08c2141c28180fd048e27141f5811d08ea27ec018821d02c205d43c24005800e00144f681af188228e460284d309b611842838503032628d428588f9122e0a040a189ff0f1a08740ba4005800e31041ab852100ce05ec04e8505000a07f400f81f304360874104820d041e06ac0298991137e08dc4e982c30192058401c80a7001e023c03c405384f226344aa8453014e2ec200fc4d309b61184282804503ce007c4f289f5050211d41894005800e064c15b80050339007e13c80530502264a003c0030a0a001c038820d003e01f4051893880fb14140038071041a007c001807d0146251203ec505000e01c4106801f04360874104820f0122019c0c180a30a42000c4a4809300f9028e05e80a0812703040504091800e1414038820d003e0c84256408f812214e203ec003127e252c49e8933047200e419980a900ab2fd403e400789b6134c282800718821f0c0c18a1d13d227ec0f0847508c20474229814510d9001e003807f04e6015203fcc3913d101d614c876c80ab09d44c840538a0a09e44d181b502810116001893f04f224da019c0a51365001e0038c410f86134c26d8461006602f42828045143a27a40f0823108a611d4029404589a6136c23080bd009e1414140804513da28e4229864d0141011614084d309b611842818505008a10b41d881e700aa11d44368453089e27d202ac4d309b6118428289f71482291c1818451109901161408505008a11d443a850b0541011626984db08c229141f581e70089014e4368143025a1e2a022c5030a0a0a0401a885f13ee114452340338006136c2698505127e25144a48951050211d410c400d946202cc4e44009800624ec059894a800f27fc6208a0906a2000c4a080bd1356013c0038bd11382002404a80a712be01b4050400994120d4428185410bae1644004842d07520b0c05c82f28013150c2e585bb138228241a889e513f6281428583eb084210c403a4007800e08d411989e8800f04fc4fd400587d609cc4f940038926001402285030a0a000c4d7806f02b600ac61280050006149c4d785030a0a01bc022815b019a25fc088800d014630a4035800713d2308403d834d00122e7a003c0050006149c003800982fe2712003c00d0006282c0028527135e140c282806f008a056c066897f0222028c60385290bb6152429e822d00d6030c04a8101069e0ea42168a228007003400280450012000c0288c2100f60c74003818102962e9c4d240078a0601cc02285050066001c00280450a0626b44c58bd1137602b41aa80950a82175c2c88765057a0b144d882fb05da0ea41d6842d136d00ce0028045174e26b45e889bb015a0d5404a853d0a82176c2eb85290b221d9401582bd058a26c401b82fb0929000e2818009000a0114001808f0126014c216876502960ea415e82c5174e0ec44d88563006e049c02c4003801a00242818073008a1414001800782b600ac197400386d600cc00289bb135a26a46008355015a1d9416289b105f6000c28b800703a100ce00280450aee1d9401582c50a4a26c44d689a917a226ac01b82fb015a016429485db0a7a159404a8bed0692113422889b5095212f44dc400980120034002815700aa308410f8ba70146071410f85030a0a01bc022815b019a2e9c3b7852100fe07544ff899b130601a40198111012a14f42ed852900ae11c421441d58a061414037804502b6030c5d3876f000a055c03581b5012a15042eb854b085a0ea45db810083130ac40d1407f843e140c282806f008a056c06680c3174e1484002815700fe01ac04a85410bae152c0da818908ea112c4b28988831325ec0c48a04836b06d44d1407f93fe266c4c18a3500d204441d6807e828f283c4fc8475143101560ea8ba702960034004835703aa140c02284d3174e028c29084dd00aa10b421483b9086e0f6c5db823d060211c451f89ef00d612d202ac00906ae00340ea806f174e028c2818505008a056c06180cd0a4208fc04a85410bae152c0a38009001a0d5c0ea8ba7047e028c2908055188e2eb410781f8847f137426983bd09b611840358a39133628d460283ad0d6d07e626984db08c209045d28ba308a60a4c5f8405583aa2e9c051852100aa08041208069036218820eac005185902964d5847302ad002600680450a0e140c28280a500de2efc0ad801d019a002418c80a1017605e2004c0a5001a00220a5c18703022632051c0ab015a270a02ac2c3069a01ac1b585030a0a01bc022815b019a030c5d380950a7a14fc2a085db0bba175c29485190a9601540518147932225e460589648147140c282806f008a056c06680c3174e06c4007803304f225c202ac5030a0a01bc022815b019a2e9c4bd805513250026281850500de01140ad80cd0056005400e8029174e136c26984dd096212b4050820d089a117405184bd001210b421483b90b6a) (ReplayFast.packedGroup 6 0x15842eb85cb0a96150c080809507520d3c216894c8013000c4a08943184e24cc112821308e61c4a003c0050276000c00381c303b625140038c21000625244a0800908ea2542004c003127606040358c210b6200346288008800f0014003813b0062149a003c00509a6001c0f384fa800f2e9c0224005800a30840038032801b11546214007800a30845e88007001a28744fd801f03c211d40f08c2113f6282c001894503be075c2638a2513b2088c25b82110fad007e50589c5016205f40018945184201ec1a684ad0966075c295400d800e0ae40028c210006141400f8949141e27244ff809105620a0401d80b7108a210403c800d1472124424e8843107e11a4263400d807630840288319095a00340eb8222803f001400382b9003e134c0ef84fa806b02c40538960801b02fc03080bf0a0e140c26984dd00da2fcc0458173025a0da4098800c803f308400185030a0a25044a1893b00fe0a0405282b1108220e418c84ad062a12f441a894f067e20cc17c8946800f00140018035000a000c003801e801b0ee42124007800a001c0ed800312a2000c6108941056e014a003c005000600d400280070962113425684bf096616c46108bd10a06060c03e89ff1462003451b823506920bfc04a853d0a82176c2eb859d0b220d9c62c82f080fb060c00284b1089a12b425f85b118422f440ed800980062504004894b129e08d41a382c305fe2fba003c0050006001c01ac1db1289001e00280070006007e0ed8948800f00146108007056e007c4e68a0505020abc047401f87d6007c1408035011e0abc4e8401f8a0628244e0850b055e22a2003c005184216c40ed800312820a0400f4005800e26a44d9806b000a26bc1b589ad02ae141415c89a503020ac4058807d0f8626ec0388351012a14f42ed8573174a313c107848f041606ac5d8407d935e055c03e80a3862e061203ec06b00fa02c40c08ba0814301045b24007800e27a40028a0b045a28740338503138a05f405880a103c230dc04a853d0bb6156c2b980a30566092425984b9143e2da4217823b025206a2051c9c502fa019c50580b113d208b461b80950a7a176c2b981e10572287400189450a06288c1f580a303ca27640d682b31762092424788a48147078450584db09a6131c22c8a25096e06da050ca0b138a02c40be89e9045a019c15980b9016208b429e85db0ae6092403ec4b30959014e282828100f9001e60c800506d60ae4003805313da283c4e482b10162028451a8193035d014e003809d000a0ae460c850500a6064c0518209016603244e140b3841e06741b5818300ce024c15880b10c560c5c5d240a38572028c05985bd137d02ce158862b036a11bc2a2408f8a06141441c884107d611d45224007800a0ae460c836b0306019c0018503000e25245078a3913920ac4058808f014228d405a80a88143000c4a4804d139228e40c180670a0e140c28283530a16025445488450a7a050c2ed877d0ab605dc0ba81a3016e2f9a047c9c90006252402682b901420242003c0050572306400380b3011e02a406180c9855a2744237862a81870dac0c180670006140c15880b1018627dc49f80b586aa10a45e080b48187030c0c1806701620d4404a85410bae164428f40c381620ac40c180670006140c4a88429016a15842e5854301730d3404a40b5885e02dc01d804d17ce06a2047c0050572306405a80c3017202dc01d80c90306019c058836b06a2025429e85db0ae6156c04782b1009a03cc030810d0352313c21784b306e903ce1a8818300ce28ec25c82028193023c52240c38006140c4a8893b16ce2534158850b115102d615c850702ea02d405cc08f139902d615880b5011e25ac0b0846f0ef502d62818a4512de0fac0b08778816709cc4f340a980e214142cd8208814301b405040a5800614144a88941127611d414081f6814714140a38c2b1889028605b80a08127311c4f3407f844a000c4a0807f1285014e002827300a501e62818505107221140018949009a141c51a841f083620dc41d8079087902464ff8a0f0a0a177a003c007000a0dac0c180670006140c28282b904e624fc4f289e7137e013405f8281056202c44208839062e0fac04a89f30a7a10a42ed842f0ab6069c0d4815f02c204344bc895d0086018203fc0030a0a24ec2b7893280ef150c04a4053811e27ca003c07713ca0a0400289e7000e013428385030a0a0ae402989bf016e00ec158883907d601fc4f9408f87d6069203bc005000e01341b585070a060ae402980b7007601dc03fc429085a110c03cc3db00c101de05b818300ce01dc14081b100fe14fc2ee85510ada07fc1078bf300f205740a68149019203ca03fc07f1422272c51d80b1189901fe1a38095016a2faa03cc0b717f501de283843f0a0627e44e08a0514020ac41f58431113d014e00282b90a0e140c1a1817500ee10a421684430762014a03bc2250a0e140c282843f00fe0a0403c83eb0ee6215442e88390f4201dc0cf895880ff141c21f89f912be27045028a0106660ac42188882800f000c49f89410502000c2838503003e10a4216844304f20ec449b40058a0a001c04e809b02f600144d789b3135201ac11c807f0f8626ec10d821d04120d444d38957041e00e40478055014e2692047c331066626d4127837280ff26a411c89b300d6)) (q (ReplayFast.packedGroup 6 0x13d4133868115ba114457b428784fa18c2140c0ff0cf2096627b84fa8483180c1b0860a843b0874028804f04822bd413b8b26843b011412084fd009e0ed427a850108da12bc1408259043a0c2c3418681092e1a12140c2fd0cf109e627b804f07020ee2133c09f09ee10aa12cc04f009a2a341d58a60843b013c5ab83ab15f1011602282410132140423683750439090604f81a7085508f608d8a54808b08f4120804484930484124811f04af045c5254249809e0484026824794aa044c5264121824a048408c8aba8483027c12084288463140c04c82308483140c04c8231046908ee1cc8508808b091c0268045047a026411d804f009a0902123c23d021a0f9c27b84fb013208d42368374848b014422684af048a2ca42278b2a848b11442298b5884832bcc08c8a88847b090411e83bf048a0f74301860d09d210cc2df8b5d0a1a125c236860a848b090411e809f085611b4226809900a20dd42578b2508a62d52120c23d048218242338232848308f404f83e307ba10ac04c8051009e0084008821d06ea119c34086a50dce0b8c1698b2104ee2bb210ec051009e087211ec23d171a027c1ee842b077e01440278241054e080c123824909e20ba412242498d0a0a6432a42478cd20a6437c424187ba0efc27d84f504820ada122c09f0856014435e86af0d6a10cc2df8b5d0a1a114c2278b2884830a44122824705d21af412086ae848f1be412086da848b1a1433e824189ce08fe0a28510847b0efc301860d047e0adc148823c847f180c30683bf0bea0a6411ecb95028b05142f440db8cfa17e40d0865481b3036406d423b81f60dc211cc4050a1108de30485f905d217fa08ec11d0b8508d6027804d046a297408b8a6c846b049408c8ace8467182c240860684632e441b8422d8d060896240867e843f1204373421d964a09dc579421b8a5e164c18084a68433104c1cf42178592139206ec47d08f6239206dc5ed0bfa037c2f840d981b2184c06e861881b3036c06c863282cf16cc0b342158a0a1422109c41b07d9083e0428224841b0f8c27e420b95d209cc570420984ee2c7a102cad704ee2c520a7c06d00de053a101cae504ee2c6a100c2a9056d07fe1ec81a681ab0354081838c83fb040c06a41f985520012051c07300de1014051410f821e16a2051c383014507ce149829b0ce5058e0e4822682bf07cc0af8abf02c62a920f9c1f315f907de20d83ee83e72af40b28a9e82bf057c0b08a9283c3008c04e8093172e023a0dfc41b0c8d06f60de81bf09c903a6074827083b7013c1da41d783aa19d4169869283ab0b54167867e820b041417641d38316034404741d1887a11042068372838b0f0420e8c3d086a070e08485e8836f039c13741b5881614220d8c40b073d06be28181ad881214220b9c1730dd106ae16e801905cd06a619c836e811702ec04541a789ee13f20d2c4d709f9068e130828e833b107c1fa4187852a0a120c2c5030a11060e0e0841d0b8210ca0bfc41b07e105f6267828682f7095415d417786b210ca0b9c47b0de9057606f816882b7094415d415980ce01940cf816682af0dec1f9415580da05d2044c4070145011e0238088820b041402b403b8076022203dc3f900f5051e025814682a7104c284414f882605d20a6c40f0a1103ee2088508819f03d407d80cf04d9052e065808e829300545b6414787360b8a0a2c109086500fe01f8b6c828300f45b6413f882e1ac209dc463170104b60bf8786823b17642e941118bb615d2007c5db001d043e2c5857a8217162c2ac41098b8e1712083c5c70b6d040e2e385a68193178c06441018b121682079c5cb0ac103562ea84d08193173c268400f8a2a003a062c4f71731030e05f8374811b01b4046408b80da022a05cc073065102d602881d2816701c410640a980e2082a053c5050519029628183fe8147140c20040958a060ff2049c04f020502460278108811f013c085408980da0222043c06d010d01fe027810680fb1414145407b80de035203cc06f02a90186037815280ab01bc0ac405380a22d6a022c003129900e60018946806b000c49d4033800624ca018c0031271007e0018944801b00ec05b8b6c800f019c0a7800704090026214842b070e1002003c5710aa900160028ba7000e2f944cd400780d6001409d8007003e002429389c5141605fc61d89e91842075c03d89fb13b208441a68bd880130014003801f0276055c15a819d062e002461081d700f609d4035800c80130014003801f001207942f0401f974e000c4a28275126d002615c800900d604ec0ab836b033a0c5c18a800d0062026c019818706d62e9c01a8c27012602c41588095174a14f410785db175a2fcc2ad815d003d00d601a80a900720ac410b8ba4807325844eb89f9042a00e402a403186d60034018803384f226fa018c5030a0a01bc0ad80cd177e05740c3836b174e024c05882b1012a2e9429e820f0bb62eb42ad801f8346043c604821112f500365d3898d132a263c0c080b105622e941078211175a264a004c06b0276055c5d38003128a250c49b822f030e0ae45ed893b00120ac45d6820f01462e92004c06b174e000c4a18bdb126e24ec0c382b1001224d4062810f001a063c4a6834f012a14f42a085db0bae156c2a581a9020210640ce400d80062e9c49b806b0a062efc0ae81a30abe) (q (ReplayFast.packedGroup 6 0xdf6059822686d7106c5ca415580de055217cc10d15020be4547435786ae2cd41598b0e82f302641b840e382f205d4071806f005d0d9e25884ca814b06540534009801202921b2c09b06e103460c580d101250d8e016802917720d7e3b28004858f0b1c193435d81c600ba132c26304ca00ba1adc193026d0a1614a8511182e0a1218fc6e30da2106435e429185220c7c3fc40e781ce09c2140c29505020a121abc2ad055e2c2a18bc2930e550a2e145831686ab2d842848409064d07de14c81f686a709ec38c435184f61fe21a7caeb0602296a1a6c09b054d0d2e26c84fc83d707bc01f81ea868f0dec1bc88fa86570cac136433b912209ec403433587ca13f2199c40f04290cc62448790865f0b641d241f583ea0eba196c4cf07dd09060e082408657071c0e5802e83ef106c0fb85a5172907f60fe83908653169413c4325971e2052188c31108f211fc23d87d286430b4416f431f878e1fb218bc31711860f2439d4319863223241e2873e863b13cc1d7431b81a601fa120c5c10bca090218cc3c307a21d4218bc3c707a61d2a18ac3cd03062e1a173c4fb0a0213dc1f3424189d6107417341f786f607da08dc11b04810c4e0a2850c84270dec10943118622121424087d0862324a424487d6861b102c10a430b853230f2184c76909121e22173c50d05ce10ca176c47b05d90bfe244879885e7103410a42f1883a1432084c25b09e20322081c10308fe122447941038f7611ec3de41018212040c1bc841d02010bbe1ee84f709fd0bb623f876685d70da426242e786b212342624217858e085a172c46d09f50b7e16f82e50912121c3da42e58fa2122c47142df88fa11ec23f87b285bb093c26642d79046121c3fb42d58dfa11ec37742d1882a0852166c40d06d210fa164c58102ad0b0e059802d16ed0b0627484970a190aee12582ba857f0a9c05342bd8922127446c428b879e0a2a080c38d05ea10ca05bc101016d084e1098b8b07190ae61228136856b111c24e8476852f0a5442c413b82762372148c3cd07821fba146c0cd01f10a2e1e683c10e79061620381848503305c287421b8436208c23c88248437120423d882c815f02bc10d419d817e050201cc307007104fe1bf819c81fb03f409f4225831e089213cc2991729099e033806b136601a42bb89aa84bf140c282805500562ef45bb818d000907e6282809f0042140c5bb81f884b30f5c13c407b831e01ea124c46b17190916048814b0271037606e824509061204471424581ba24a424388e681bb11e406e42418242297c0898a528247102c1d0411b8242046c0918a4a846f04ec2a688da8277125c24888d68203040409d40b782022a2c17e8a8e807702dc01d422587f610a20ccc04f03320bec1808aea843b10441d2420386f60e320ebc4390a1107560108011080e0e5c16f41cf94d60bd453641cd809a00e454282f515150666027804d14b6049e17a8a5c80730bfc01c411d89c613641de410d85f60c1c1828b4a82030c14180830716a1036e17b8a84808b075c34482d10d4100e617c8a7e806f117c26a845a800700e401b8003043a0114235846d01b609fc08e83dd024e0d840e640db8cc20d84336405b88ce015e1748668807300dc236822c806f096401b803902320a340018037021a036c04f804f08562b4a01cc04d00ae00e45384057851a000c01b810d01b500e613384fa806f0a34001821d013e014402782a70d0a19542fc829907ba10ac101400380060874022803707ae0f8c2fc8241051a119c11b40378006011401c84fb09ea099c14580370d020664057824509660a2c028802100220d2402b805b0a6604041b2833105c9015e5a68451164100de14586770d0209142598349033202bc01b80570a6604040ea836483330144026829114ed00e60228003023a000c022821d0332073c010801105c6027c02683dd044a119c34186a90dda0d74169869900721424203842706022a0a112c21d07ba089433f86e705d21aca112c199044a1a0c0ad84890c45089610e83dd0332049c0ad822509120ba43124225891218a20e7c21d0c0619f436f83dd08ce1abc17486da833301140cc81cd89021b5a0ccc3610449049e37b82e90d75047623682410bf103fe180804d05ea293a007c04f009a0922001c04501fe0c0407f800f0502011433e800308da1a0c1af80fb0ce903fe10e800f07ae047407f8678823b087400783d70502011408e8361033203fe07f8126833311b435d4127843a0f5c04f804f009a10ac530411d8d5e0ba423586da801f0a04027804d00420044093800f05c6066433e869f023a1b5a0ccc02100220114171846b03321a04236804f009a09dc257845314c906661b0846d009e013435486ed023b0b4c13b8a5a8223296c02cc11714d5003e02280af0502049c10e83bf056a17ac33e86770cfe11ac23686810d0613c40e781cd088a0d6c14b8037059a01642948111001e066412f837d023a10d215ac309052f008400882e30232013c180846b08da1a04257845315dd049e0228051009e0a5c1d482b5024e046414e8ada824f00dc18480af00b20d2415f8126856b0144026804f14ae0a8608b8a66853b008400882e2852f087408683e68523013c026827714c10a06146828085170134145428d808a013427d826705170c0417f8a9085030144027828109f6) (ReplayFast.packedGroup 6 0x4b60228051009a092c09641e982f6011209bc3e5026d0716022809900a20a8412a846d07ca07aa091c4e30245058e0428228825b07240f4405b8c4a1224359404580b611b4116805b08d6027c153804504120a640e2827f00a212bc0b186f70c1604b413b830505d22c641ee86ba82c7011414c821f00a2058a104c70109021bc20b1c497041204b209bc04f009a04da06ac1f9003a00440a680f480b7027c153804502c6035402d8307038b0144027804d14ea09dc52c40d580a2013c02680d504ea09cc1838a5682c719fc0b186850532140427d84d909ee19e413d827f0c6217e40db83e307ca185c0e2867682c7140427d84d909ea13dc0b186b50df20a6413d827f0c7218240db83e307ca187435281c5806e067c0e2416388ca035402d4111809e01340b18110808b199402284810cd90356028804f04ea09cc56f405b80a2013c1918b1c80af0de406a40458caa01140ff865b00b613d402b405b808a07fc32d865500b613ea022c04505c90e063e9848b11c903ae07584d904190da62408804821f02dc06f810e868701940358aa0854b027404a82a4855f0abc1598ae285ff0724138407580ea0bfc3bb432f88361064465432384ee2b9a18fc18f0a4a00ac3b243198b7e10ca187c29910a509760a1837b0b060972163c2c7077101d603a82ff852614b213cc369099909ae17f827884831d1c2408748821f043c135423d847a09020dec4d909be138c0de42f185362e52080c3c302010b5e27582f080c30c8c0304251881a09420a0c13102810876208832e827b01b409e420b80ca082a0c5c18b1751011e05d80468427231c467841d119905b6206844280f3063c066816d00f1080e18f830505fa0bdc53f4177883a08fa057c2d702ee200c057821b02a6070626982e482ef1fcc41180af082a087418c881f05a612243cc8085035e205c41782030426106c0e0830f0b8205dc1a140af87021c84057827f0fcd0e063b5821d0632207c05787e7172e203c4178313883a0c2c17fc1c3070102be10d8823015e087610e8313101d02be172846d09ee203c18c881f105e107405782fe86270c4c3f940af8632207c27680ae8697106c11f43138632207c1e9834a843b0c6440f83c70fe502be057821d091a0d64189434b972e1c82047c08f02960e8218cc21b03fe2e3c40787f305d220a2145c28b063223143a683cb11d106360c682a6865b0d2c136400186920002141c5e50afe159c196828285b70a4c14d887e84a3134c284421d84a213320d1c2db043904ae2058442825304a4569811914e104a6092811714c103060608374817304a4095408b83460a6414d872680330ce40458019017101e61fb80788777102c0d543b58a120e361b9840d06e906f60de80b28717026c1ba431f863e2a041808b46863f0bd417d8a86862f1c44147c48b0e8d095e243870c848f0c7c1498870848322d4149886a847b0a6414d883c83f70a6418f41a3862e1cda095c12b14de0464568412b825608f20b1c12502322b32090c28f031a01f2071c4890f51028e42d8293113901ce0908257048d01c61bc82410719009e1f283dd08490096036807102c5006e051801b00da009c0118013004a03d407b840901c50026281809d00e601bc004409580e201bc0d14089844e07ec28d406180560e2c044806101290ec62408830875f1224384433f8e3e121c38b4047867e011a126c24d045102960c780a48487090c62941f589d607d428843a786f213ac61e841d078207d21d2c3e1074d0d7e1af82c500090e4e025839e863f22ec14d883e854311b4280429791360a5c4814129822e04940948a5e84873184121403184be00c2069c09b06e5023e069808e83df00540f7425d84ba0a0a030c18f00c102460c9809084af047c0908256841701a40338a9c83df00ac17041d58e3a1c6c20e87248293024403f809b029106b600681e88197032c03f40e184ca00bc070826e82671114082c4ef01a903e601b800303b600e40ea84fb0266000c11c8037020a03e40f7823108da06b435d40f983f2007400880f88267003c09941d5826600dc001841d04fa18ea0d6c361046904ce00181cd020a04cc0fc801d002208e407cc3e3035a03e2099c1cd009e013409941cd806e07bc0014105807213f2022c037000613dc337841d0cb500e627b8037007218d4001841d0c7500e608284f7006e000c10584f9047200dc0ed8115009a07542038231039a01141808039169108e601b831f083a106c356420b813e013413e82b903df183420e85fe83b719e420e8684825b01440278ae908a62b62082c4f7020904560fc8508820b00dc00184f5020a1be434282e90d7904160fc841d083608e435640b781be0e4a01bc0370006105c028804d0cfa041405b86af03b60f7430181190541041601b8051009e013452b8307022a2b7a05bc3ad000500de13b81050c060454028804d03de027c04c804f04e602dc1ba825509820a9c01b820b15ce113c36d40b78cfa04540268021002202dc0cc83e305c50416082811588da02641ba867d08d61b6c010801103320ba417182590d5d0416028804d03de1b5c13f866104aa120436f40af84a2131a005c4f70749000608a80af06022dec096800b000204120f8c24f039207c21d2c3d909fd0e5e0e4826c87230f84091438383922de21c0c19f0869)))) (q (q (ReplayFast.packedGroup 6 0x82400f82df06220b942698509080e008c11e8167020600bc23f87c90faa1f343d1841b04b900be434892b123e03dc486402382ce11ec24487a50f9e1f2c07b87d8801303840868b448007002403080230005007e075801a803b1224147401b803600fc02e801d019e072400d803f00ba007406781e5017e02f412483670621007600d803f017e0824006801f069a08040da401b803e082400d826116f22e4c0e5801d05420c3407a80cd057e026c05281d0803b007c00d826117262de40e5839707be03d40668b828037007c10482a3003a004c011809d0062006c07a840b07be07fc216843c803b007401781c9065900be00e801f054213f42698050803b007401a82ff0392068c1cb84df0156082400f81ff019600bc019406d8482016624181f8806b007c01a826f09b20b9426f805196be08ca01ac01d028e007c1248035062211b40964035803e09240ff80cb04120a8c119846d006a035408b8050806b0a8c02c8199022e00d43af82e90ea500d6232813280670a8c08c401d803e00cc00e812304dd0076019801f0816082415180e501e200d41cf801d05c20b140028508806b138c0c6401d85b20072019c3df003d00be0eb802e803f082400f8097012a0a9401f80310036078404e84290066045c09481f30c9206fc32940338c0a18442f985ef01ee1802018c1e100da01bc039808b02be17ba00fc01f039200c41cb8261047202ac04180dc8063007c1cb84d909fa007c17f839903f60e5a00fc01f05420c4200fc01f046a0c4200fc01f005708240bc401f86220a8409381c70396050c00f81cd05bd007e09381c70396050c015831104120e6c00f8c11011a021c3d8836d012600bc092401f87320824088819d0a120a8c00f8031006a00cc0b0807482230e641cd81f080b3022c02c811083e30d1416f4125877e0a8c06a83d7022e1cf4396873f0e8a0c4c383411981aa084408bc119024a045c52c41199596046453440ab839202ac23481f0847300fc0068237817a08a211ac11507cd01660768465047900be151813b00b2022a004c061080e00240174185891e0612119c233090a120c24087b284670e0424384890f6d00fe01f8b6d007a09c206dcb6105bd016606d80588403141c281800506be0802118c75b045b12043ab422b890223aa10fc8f1090223ba04cc2f90606026209dc21f05f604ea10fcb3d060229e210ec13704d9073e169831482770bd453d412784da09c426f823a80b3073c02c8117024d0436086813a8427075c28042118e8212043a1420982f607aa028c0510e81081619b837083570cf40d54111843e0442100c3450845033e067827081c30384109832f11a107ee26f850883f3121c3b0410d846e07e206dc11905f60d3a02cc059069d026608680da803b026400e41f9857a23820f5c2bb062107a61b783370595051e0258147005603d20d1c1a304e104ee09d88de83c7094427d40ad8456084405641ad8902223a055c24f044608a402981ac8133138c04c400181560002022c40f00890186203806083b7019c1a141cd870a0872056c0ad048507163b283548347012c0674081810209320ccca7d05f62d02041c1c905fe0e5c1318037019e020c1be4037816600da07cc38d0879026613180f903460262014c099005106361c2801c8053000c014801c81d3072c07441858922249a076c1fb048d003e07681cb038e003a076c26d04e203b404c400f8132003c137417984c22de40bc818d170505e61308b79040e01f20b3c2ed0611050e04c80f904dd04de26f814c826711ec3b1412d89620baa095c3e10255044e07f802e81f303c407c40ff87260e8202ac0cd00a903e6072802e81ef0a6c1b5841b02860a0a070c2130836107c46440d9810a10540ba404f881a034a010c04f0041035606a82db10650356149830e813f059c1f940038006038204cc00304c9016e0018252805f000c0174051890e1ce2027c47b09022372026c379026501161f28442807312243c74037810a089a010c8d508f2234a00ec0030655004616c8b9a801f000c076835c8007027c007827100060cb41ef813701a9000e0018417001e004413682090401004601c84fb001e0264028804f00420074008846d06ea03e412c8b9701ee0b8c06c80ff0332044c2fe85f10c0e0b4c1348204801f013404f800f03fe04b402d400f830a013401b804503c6003a08ac4f705c9003e173825902f2003c2ff40378006105c01b804d009e19e427b83bd070e19ec20d8684813f061404f80d9850e17e204fc185009a027c0ff82590022007407b829d013207ac1ba819901fe044c119409f8bfe09f431a404d809e036402680b901b2027c1d483df006e000c0bc800f03b503661d48185039a027c0fc81b4813f027c1d48230813f03640228185013e045415b8261055103661d480f9038a03640fc814c81b30a740088185003a03dc0fc809901b203fc0f483b4838b0ea407c81c5045908c600180370472076c118802100220b8c1d68198830b04dc0018037172e08e411a841d0de2121c0c2869a846b2e5c09b800304721acc24381850d150456137811508160352088ca63024a2b52007c04f009a02e4007839b02220bd411a421f8232045c539417983f203ec0bc40ff809a03fc56182fb14a10806022809f01f22de41004209809e04720f5c03905c9) (q (ReplayFast.packedGroup 6 0x105c27b83d7041a00a41db407380e601d434b84870dd501d623e847b0d2901ce20380b2808f102c09583e1010e0e440238b63087a01ec0ed4001841203c4000406384f618f200cc2990031016e13d86368033019c035817f0b4a0daa000c01900020c8200cc0190002001406d401980ce006420b805b00c618fc6118c1705e1018e001805b0032105c033806904f603ac316405b8002016c00c82250dca1944338806705460a4c1038afd0342183c13d80e70c79016e00c822500ce01a402d86710ca20a8c1498afe80b70064112805b0c7e019c03482a305362bfa02dc019044a019c03482a305322bfa016cb8f02e50066034802d0032018c06c805a80c701a4016801900c618fc1518299165d018e0348019005a0a8c14d8b2e80b70a8c597401981ca00b402d8173003201940348b8f05462aa40d48b0908622cb200cc02d003201cc031405b805a00640318073003201d402d816b005a01a41518b091582047c5cb85f704f6033203ac019005a018c032806900e60a8c554407385320a6c31f4063810a1944338806500d208841498aa880b7000402d806300e601d435f408582de03bc284407585d21a1a039c06700d2107427486410502197202dc02d003201d415180fd00d22c240398b2d0862016a03ac06500d203f41108aa8805b0004054802d0389006600080750031016e000805a8033019c0348b03010a006202dc62709121b6200cc06900ce2c1400c86e50a160a8c57f401980ce01a410580010032016c580408580ce01a4581848d04160004033806915f6018c2188b0100e70ce405d837080c7019c03486630dca0254313828109d205cc5c784850dc1016e2188afa800301cc0d7805b010a018c0ed818b000201ac0328ab701ea13dc06283bd0712144c1b28aa7156a10c408286e481eb0214032806b00c6016c0ed8221156206bc0c58a99000203d455b4073810a01ac032806312ce2d82031c00100b606bc042806304160194034895f04422aa45b0806900ca082c0c58a97155a257c03980f5875a03d207ec50b01b319c4149865080c7016c0d782c2800306bc042806700ca2dd4031809b031e064c0ed80d902e205d454d8a95084a0ea41638141040a29240008aa280c706bc214405b85a2016c0d7842280b70214032806b03b601a45558289156205440d78063085203f455b805b021a2abc55382b10cbe106c33140fd80ca01ac256842915722adc285810081eb197435f82950c81021607a8267010a019c0358153035e043407e86910cae1a340bf841b065103f624386d901fa199a086c69d090e1bca082c06700d601a433186c1012a024c16481868203040434e410380ce01a42be81030cbe1b4c0c38644820715f45c4806700d601a40bf83f302fa1942080c4830e0501ce0c584f7023a01ca07ec0670d4607dc36240f582de02ce059850881e30534059c26706c6141405980ef84ce2e9c0358069132627fc07e831f140903b604b805881d713b414240e984be099a072c6dd08f61b62071c0031001025e071817b04fa038c17284f7171e025a071c27d04fe08243f484810fc50016282800481c3102c1ea843c801b003411b8b6c81ab024421e40d18a0211b40f540cf88da0b72066c00300b102fe236800a817b11b41278278811b060404640ab80061fc4010827b02f621ea052c0351039028e3cb84891039025610480030fb609ec41d40838922020a02cc71f0902025419f40118022044a00ec4eb06f207f2005c00b03c60074005805903c61d1c24080a30e910276240875280b3027402c80a385ba13ec269821280b3002c02c409d8016122c24387108017002c10484fb09ea000c13e809784fe1f7c3f082e90fc9017602e830a812b1c8c17284d316be0254172872509ee0a841df84d30e2a1c740ea826b16c21c1204ac15b075e1c7a049c21f012605ec444409384f6000c3fe408d81620622045c4d9066902260b1838f041d021e20583a4810710740a282d681031c8c13d8734804b06ec012407d83ce140203cc40d087901d61908bb4800b0a8c0024073842e0c9a030c36100c101be20e80618866070c160405d820217a202ac497125501461bc8104807f1224385403789121e6a01ac47b015d00ce244879280230e14008402b89d605da00ec317003a095a014c0d1057e06440534027814a01e415f402580fa0484153401f87c60a8200dc35b0571003e06a801b05d203b2001c00f003e000c0e08b5e8007000c0e482de8007000c10e800e803f007c1cb8310803f003c09b8002801f000c0078261072e0c82007c003003e003c0aa8415029e009406e401f8006007c013402585420b940128234804f000c06e802d0622072401b402589b206da00fc2a105ca13640db826f01de08d200dc0a305360a6441b400981c621ea001c003070600aa001c01f03920cb400f839709b20b9402884ab003603a401a802500520bfc13181c90066000c02a808109be082415183dd026204bc01381970a1200fc004803f09c2138c151805d0682022202ec1e90275014600d80e9003e00d417f839704c60724019800300aa0824151846b16de06f4098812f004e088c11381ed032e04f201fc23d01aa03b424082e9052d00d600f839709b20b9406e403387ca0cb2018c1e7045100be58882b3166d007e00d801f0622008e1f282a0803f) (ReplayFast.packedGroup 6 0x82402688c1090222d202ccb6f0412013402c80c503fe019c04c806b115d0166104801d00c6019c04f803f00c204ac456404d841200fc5c78115003a0a8401ec209077e0f8c1f2806706f2013445a88ab007a107418c404d86f201ec5c285a300c2082445d803d115900fe10480190006016403f80cf009a00a401f408980b21204026407f841200640018059009a1204040404d8412013203bc479015d007e10d801f01d901d613d80e280df09ec40240438086000c03783e516de01ce104806704f60184400406f8412000c03b806680870824021806700b709ec0414057841209ec033404b8412000c19d40438006010c104806704f60da2024c20906a2019a021c20900ce000c08a83508083096c278807b088a015a01ec5ab16ba1074058403189d213ac0394017811601ba00ac33305a20dba009c00d01960c6c1d0400d8a02003400b84fd09ae004c1ce84130822005409c40178822016a008c0a306ad0036208805b001a0694009400d882203141ce80b7001a079400b400d88220e5400880c5016e0e740068017823601d2009c1b104322e6c0098501008e005601d81e50061004e150836e802303fc2058017002600540088041074600f4021404181fe01041ce80170026005400880c5027201fc08d82a100d9010e02580490086011c114836f0986022205bc41103de01fa059c195012902c602a8c3c81570d341ba400985ea0022054c2fd0011028e17b8008813f0f1c0044099879a002204ac3e9085900162018004811b0e1c002402583720092014c0970051017613d805c802310440084081812e0202045c361001100e614c802a8043008401c400181620002044c0990011021e00188268107000c3ff4069859e0022031c3c300110186174800880b711b4119404d84f61cc2023c2030011011659982b3161900b60b683bb088500760348894800b08240048005003a00b41ac805b008a227c1b08047114d00b6104800511420134453802d04120024002846d00b6008c177801f113e224c0e7806680b7000c002820900c10136104804d000b000c002827b1025001613d80050006120440c4005803a00145b0827b0006121c3fa400580b60aac00e8505000a093c044842280b709ec02d805d84fe033202dc02d04f6000c011801f172e028c00487fb00ba202200ec0630912020c2438481003a016c043827b110202f445340878006016c40c80bd0fe9020e00e80030f2a09ec3d54063803a000c031881280b7000c04b800900b6000c04380590106007c3fd40838006021c02c802d014a020c02e8b971011021e13d80838106007402d8047971e228c5cb80470011020e00e800300c3025c397405b8006018402d881880c30074030806384f62282030c27b003a1204453401d80c2034400e83e5003202fc3ad406181a200741f2806104fa08b2030c00300b71204409401d8012000c0308063172e021c00e87fb1012016c40c83611026073c016401d81060024030801d172e23dc4878b8f05d2242a041c00900c2021c00e8b9701a20efc1b0802d11ee020c486401d80c2018c00e822b0912056c3dc401d80c2002424082d3172e00743c182e904921e1200ec48901a20efc05b85a301be00b412d84ed021e1124064801d068e056c3df408780c22e5c00488f504920ba448240618006025c068806107ae08d41184061810e018401640878006021a030c08b083a002406883bf003209243ac80610eb6056c3ab84890e1d022e00180970ea9021e04b874e810b0c14004407b85a6002202ac27506390086010849d091e24b201cc923030a2492010c05512510026004803902b6008201cc0ab007211ec00180ae807302ac23d827b10f90026055803904f6002201cc00300710026004817b004101de04b835280eb11b4036407380e6225c001827b101901ce03987c5091223fa039c15b1202120447f4067911606b45c7888d05ca13dc033888680030604117808d01e6000403b406b890222aa034c47b1131019e174887880cb02ac41082e91015018e1f180d080b70ba4192404d89022282023c2e9112500b64678911005a120448e402d808e000c40d802d003e11b41778b8f11da23f448b82d304b60132023c003012e1d72016c00310360efc068827b115100a613d80588033000c04b400180e60004104806700d6019400c80290da6187c33886e5005a1aac0ab837b0b72027c085819b02ba05a4307863d01ae022c137402d803200a437280010c3e082433880730da6019c0358065018a1afc1bf83f3013e16e40cd810b0c1e05a406b804680530064072807300ce01ac01485c9020e00b402d83f1082e11ec23e84790dde0b3434a405b80e611ec362402d80ce01ac3668157027e0fc435386b9082e0382014c06b00d200a423c82b5005a0b52014c00101d21bac2438b5f0d2d00660398001041200a430a861f0032186a014c2090052016c031867080b701cc014806700d601d40ac8557171205fc02d407580e60824033806b00ca18bc32f817f0b72042c0ae86590cd60004074820908fa03ec32b402980e60824033806b00ca00a403a865f02fe16e4085816901ae2e4c07b863e80eb00a4039806700d605642ab8b8902fe1b1423d86cc805301cc104806700d60194369867102b2067c2ab809f1712040c1bb837b06fe0fc413086ab0d7e))) (q (ReplayFast.packedGroup 5 0x9c00882a10006003427e84d90356011400780a7002a074c14681348037000c04a40138002001c150801300360ae404d80f90715004e0138357001200ac0168013012201e4145402d86ae021405c809d07560abc52a402b8002001c15080d3048a02e403640278542037403e80090002001c150800300560e2c15c8245004d00ae0048003081a10f400d80d5004f02e404440098002001c5b782a10006002404080270a0207fc047802b00c600b41ab81e700360ae4027843c805b0a840138001000e015404182f306e500ae00182a10102009c19a84d300d1009e00182a10102002400080070716009c06280c30571009e043827b014a201404c80c106ad00261508b6f0056000c0d380a88003069c0004005812e00a4019400186b22dbc1508003012e00b404f8441088614040b684fd001a103c00284d9008e00ec04a81e700c602cc004808d06ae009c02c800081530184047402d86b22dbc1508003005a027e04f807304f6028e015808b00ed027e030809480e70294045882a80c7018c0394095811e120400e827b1015023e00e827b10210236007800880032d1c5628b3916262acc1a48165000100260468b4300122cfa046c0a901462cf2034c00d0a110166033807b00d20162043c2090155003e104800e8103082404040278412009a041c209069901de10488ac80d70824459401d84120072033c20900cd0166104888480ab08241514053841222aa026c2090e61012e10487348087082439b403f84121f9201ec2090fd100de10487ea806708243994031841222c2015c2091171008e10488b4803f082445d40078006001c011827b003e012c14c802b004a010c052402b800e007c011827b000604544028481010500963fc82910055007e003827b0006007a011c00704f6000c01182490066009401f8003000e09ec01884ed053213dc0ff83dd014a026411f834b082e02341d94033800e09ec00180768063001c13d80870006008c003827b0761008e01f800704f6000c08a846d0a02033c01183bf014a00c401b808680630a6401580331015009641580611021001e1048249007e001c1ee803d0039001e5b78059000e00c459180250a0100c600680c504e609dc5a18af10322023a003c20900ce069c003402580b2006402981df03b207745988a87162e02b459d4007841201ac02c804d0006007403087e504b6001c2578b52800f082445c801d06f2126c2488007168600945918277074e07d44568417083e001421d402584120a8c01280b4800f00c4285829f04ea09cc14d8055169e2bc459185ad03a6064c0a580530ba22c1c04a8ac7166206cc063800680d7) (q (ReplayFast.packedGroup 4 0x2c0088009000a0924001800f001a09ec052400d801e018400083bf001a24940458038801b00041df800300f6003413d8072801f00041df800f00c2028c018807b0019003e03b800f00a5002600282490022000400383dd00160efc004801d0026005403b804100a5005600a807b00c200c200ac46d00e1004e0018061007d0026001800904f600d2004c2490002001c1ee800304f60192002c001000e0f7400580050022024c033800900b6019c001829900ae00941ac80cf0661002600880050016019c04982490002001c1ee8003077e0124004801700dd001e00c801309ee0b9402e80068027000400583e7000b000c00083e3018a0924002802900c20072008c01104f6000c01a88268023004400e84f705ca00041ee8019000d00461248001077e000c00c801f006e008c021825b088a0f8c033807b00a1001e003804a801f0de400083bf0006111403d8481170a00f408485a2801b060c5c2400b80020f94005846d00020f9403f400980ea019a000c0010012120423c806a800f12040264001854200340418001000e0e3410a8054801b069c00080070542000c013801106ae004c00681490142011401083ab012900365b7802700120a840068015042a003a010c2af055a2b2200ac4af005e1204010400d8026017c000800716de) (ReplayFast.packedGroup 0 0x2001c1ee80090036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22224 : (runProg 6 (evenMask 217) (s22224,get4 s22224 0) p22224).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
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
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h35 h46 h54 h64 h80 h84 h87 h91 h94 h100 h103 h114 h117 h124 h127 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u99 := (R u35 Z1765 35)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s22224 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5377,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1046,Z6476,Z1046,Z1046⟩,Z2346,Z4020⟩,⟨⟨Z289,Z5600,Z289,Z289⟩,⟨Z1461,Z6859,Z1461,Z1461⟩,(R u62 (R u54 Z2783 54) 62),(R Z4494 u100 100)⟩,⟨⟨(R Z515 u3 3),Z5808,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u35 Z1825 35),Z7338,(R u35 Z1825 35),(R u35 Z1825 35)⟩,(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),(R Z4726 u127 127)⟩,⟨⟨(R u7 Z713 7),Z6140,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u121 Z2112 121),Z3595,(R (R Z4998 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5403 u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1114,Z6588,Z1114,Z1114⟩,Z2425,Z4200⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),(R Z5626 u114 114),(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨Z1577,Z6926,Z1577,Z1577⟩,Z2840,(R Z4566 u114 114)⟩,⟨⟨(R u28 Z560 28),(R Z5847 u117 117),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1897,Z7609,Z1897,Z1897⟩,Z3326,(R Z4795 u117 117)⟩,⟨⟨Z777,Z6228,Z777,Z777⟩,(R Z2185 u122 122),Z3696,Z5227⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5517 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1197,Z6700,Z1197,Z1197⟩,(R (R Z2505 u80 80) u128 128),Z4387⟩,⟨⟨(R u71 Z370 71),(R Z5651 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u1 Z1666 1),Z7109,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2914,Z4623⟩,⟨⟨Z606,Z5984,Z606,Z606⟩,⟨Z1968,Z7774,Z1968,Z1968⟩,Z3385,(R (R Z4843 u100 100) u114 114)⟩,⟨⟨Z864,(R Z6304 u80 80),Z864,Z864⟩,Z2243,Z3759,Z5278⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z5562 u117 117),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u121 Z1268 121),Z6761,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2665 u99 99),Z4442⟩,⟨⟨Z469,(R (R Z5706 u100 100) u127 127),Z469,Z469⟩,⟨(R (R Z1761 u100 100) u114 114),Z7226,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u121 Z2962 121),Z4663⟩,⟨⟨Z654,Z6060,Z654,Z654⟩,Z2047,Z3472,(R Z4891 u114 114)⟩,⟨⟨(R u84 Z1008 84),Z6396,(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z2281,Z3880,Z5343⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5382,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1073 u87 87) u117 117),Z6492,(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,(R u126 Z2384 126),Z4030⟩,⟨⟨Z295,Z5610,Z295,Z295⟩,⟨Z1487,Z6875,Z1487,Z1487⟩,(R u62 (R u54 Z2790 54) 62),Z4514⟩,⟨⟨(R Z544 u91 91),(R Z5822 u127 127),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1831,(R Z7425 u80 80),Z1831,Z1831⟩,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),Z4768⟩,⟨⟨(R u7 Z725 7),Z6168,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u121 Z2125 121),Z3613,(R (R Z5043 u114 114) u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5408 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1128 u94 94) u118 118),Z6612,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R (R Z2451 u103 103) u127 127),Z4234⟩,⟨⟨(R u7 Z338 7),(R Z5631 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1605 u87 87) u91 91) u127 127),Z6973,(R (R (R Z1605 u87 87) u91 91) u127 127),(R (R (R Z1605 u87 87) u91 91) u127 127)⟩,(R (R (R Z2872 u103 103) u117 117) u127 127),Z4578⟩,⟨⟨(R u28 Z565 28),(R (R Z5857 u114 114) u117 117),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R Z1920 u103 103) u117 117),Z7630,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,Z3351,(R Z4814 u100 100)⟩,⟨⟨Z783,Z6244,Z783,Z783⟩,Z2189,Z3715,(R Z5235 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5525 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1207 u20 20),Z6715,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u54 Z2567 54),Z4396⟩,⟨⟨(R u1 Z398 1),(R Z5673 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1704 65),(R Z7191 u80 80),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2928 u118 118) u128 128),Z4632⟩,⟨⟨Z620,Z6008,Z620,Z620⟩,⟨(R u35 (R u7 Z1984 7) 35),Z7810,(R u35 (R u7 Z1984 7) 35),(R u35 (R u7 Z1984 7) 35)⟩,Z3422,Z4856⟩,⟨⟨(R u84 Z901 84),(R Z6328 u80 80),(R u84 Z901 84),(R u84 Z901 84)⟩,Z2249,Z3808,(R Z5286 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5573 u114 114) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z1302 28),(R Z6784 u80 80),(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u84 Z2699 84),Z4450⟩,⟨⟨Z480,Z5754,Z480,Z480⟩,⟨(R u35 Z1773 35),Z7264,(R u35 Z1773 35),(R u35 Z1773 35)⟩,(R u57 Z3029 57),(R Z4675 u114 114)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6084,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z2070,Z3501,(R Z4933 u117 117)⟩,⟨⟨(R (R u84 Z1017 84) u92 92),Z6416,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,Z2295,Z3885,Z5349⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5387,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1077,Z6516,Z1077,Z1077⟩,(R u126 Z2391 126),(R Z4048 u127 127)⟩,⟨⟨(R u7 Z309 7),(R Z5616 u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1553,Z6881,Z1553,Z1553⟩,Z2827,Z4527⟩,⟨⟨Z548,(R (R Z5827 u114 114) u127 127),Z548,Z548⟩,⟨Z1874,(R Z7460 u80 80),Z1874,Z1874⟩,(R (R Z3234 u61 61) u64 64),(R Z4778 u114 114)⟩,⟨⟨(R u71 Z748 71),Z6184,(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z2161 u46 46) u58 58),Z3645,Z5198⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5416 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1139 7),Z6656,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2463,(R Z4266 u100 100)⟩,⟨⟨(R u7 Z342 7),(R Z5638 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1614,Z7003,Z1614,Z1614⟩,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z4595⟩,⟨⟨Z587,(R (R Z5870 u117 117) u127 127),Z587,Z587⟩,⟨Z1924,Z7678,Z1924,Z1924⟩,Z3357,(R Z4832 u114 114)⟩,⟨⟨(R u1 Z823 1),Z6264,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2222,Z3722,(R (R Z5252 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5529 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1223,Z6743,Z1223,Z1223⟩,(R u35 Z2623 35),(R Z4419 u127 127)⟩,⟨⟨(R u65 Z424 65),(R (R Z5692 u100 100) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1724,(R Z7198 u80 80),Z1724,Z1724⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4646 u127 127)⟩,⟨⟨Z628,Z6028,Z628,Z628⟩,⟨(R u7 Z1993 7),Z7844,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3443,Z4869⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R Z6348 u80 80),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,Z2257,Z3835,(R (R Z5299 u114 114) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5580 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z6790 u80 80),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,(R u54 Z2723 54),(R Z4467 u127 127)⟩,⟨⟨Z486,Z5771,Z486,Z486⟩,⟨(R u35 (R Z1790 u3 3) 35),Z7283,(R u35 (R Z1790 u3 3) 35),(R u35 (R Z1790 u3 3) 35)⟩,(R u57 (R u27 Z3033 27) 57),(R (R Z4690 u114 114) u127 127)⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z6104,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,(R (R Z2078 u100 100) u103 103),Z3522,Z4968⟩,⟨⟨(R (R u84 Z1022 84) u92 92),Z6436,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,(R (R Z2319 u46 46) u61 61),Z3986,(R (R Z5357 u100 100) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5394,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u54 Z1089 54),Z6532,(R u54 Z1089 54),(R u54 Z1089 54)⟩,Z2402,Z4082⟩,⟨⟨(R u71 Z319 71),(R Z5621 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u27 Z1560 27),Z6911,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2833,Z4542⟩,⟨⟨(R u28 Z554 28),(R Z5832 u117 117),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1888,Z7601,Z1888,Z1888⟩,Z3319,Z4789⟩,⟨⟨Z765,Z6204,Z765,Z765⟩,Z2175,Z3663,(R Z5204 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5513,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1146 7),Z6672,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2491,Z4294⟩,⟨⟨(R u71 Z363 71),Z5644,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z7026,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,Z2888,(R Z4607 u117 117)⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z5968,(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨Z1954,Z7708,Z1954,Z1954⟩,Z3375,(R Z4838 u100 100)⟩,⟨⟨(R u65 Z849 65),Z6288,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z2239 u99 99),Z3741,Z5269⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z5556,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨Z1228,Z6755,Z1228,Z1228⟩,Z2661,Z4431⟩,⟨⟨Z452,(R Z5699 u100 100),Z452,Z452⟩,⟨Z1743,Z7218,Z1743,Z1743⟩,(R u121 Z2957 121),(R Z4651 u114 114)⟩,⟨⟨Z650,(R Z6044 u80 80),Z650,Z650⟩,⟨Z2030,Z7852,Z2030,Z2030⟩,Z3458,Z4878⟩,⟨⟨(R u84 Z1000 84),Z6368,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u124 Z2274 124),Z3861,(R (R Z5309 u117 117) u127 127)⟩⟩,⟨⟨⟨Z268,(R Z5588 u100 100),Z268,Z268⟩,⟨(R u27 Z1358 27),Z6848,(R u27 Z1358 27),(R u27 Z1358 27)⟩,(R u62 (R u54 Z2774 54) 62),(R Z4478 u100 100)⟩,⟨⟨Z491,(R Z5792 u117 117),Z491,Z491⟩,⟨(R u35 Z1821 35),Z7291,(R u35 Z1821 35),(R u35 Z1821 35)⟩,(R u124 Z3105 124),(R Z4706 u127 127)⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z6120,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,(R u57 Z2086 57),Z3550,Z4983⟩,⟨⟨Z1032,Z6452,Z1032,Z1032⟩,Z2334,(R Z4002 u100 100),Z5373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5378 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1047,Z6480,Z1047,Z1047⟩,(R u126 Z2377 126),Z4022⟩,⟨⟨Z292,Z5601,Z292,Z292⟩,⟨(R (R Z1470 u30 30) u61 61),Z6860,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u62 (R u54 Z2786 54) 62),(R Z4502 u100 100)⟩,⟨⟨(R Z540 u91 91),(R Z5815 u127 127),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u35 Z1826 35),Z7340,(R u35 Z1826 35),(R u35 Z1826 35)⟩,(R u126 (R u121 Z3156 121) 126),(R Z4727 u127 127)⟩,⟨⟨(R u7 Z719 7),Z6148,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u121 Z2115 121),Z3596,Z5021⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5404 u114 114) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1124 u94 94) u118 118),Z6592,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,Z2427,(R Z4206 u100 100)⟩,⟨⟨Z334,Z5627,Z334,Z334⟩,⟨(R (R (R Z1601 u87 87) u91 91) u127 127),Z6927,(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127)⟩,Z2849,(R Z4567 u114 114)⟩,⟨⟨(R u28 Z562 28),(R (R Z5853 u114 114) u117 117),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1902,Z7623,Z1902,Z1902⟩,Z3328,Z4796⟩,⟨⟨Z779,Z6232,Z779,Z779⟩,(R Z2186 u122 122),Z3707,(R Z5229 u114 114)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5518,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1203 u20 20),Z6704,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R Z2506 u80 80) u128 128),Z4390⟩,⟨⟨Z387,(R Z5663 u100 100),Z387,Z387⟩,⟨(R u35 (R u1 Z1672 1) 35),Z7147,(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,Z2923,Z4624⟩,⟨⟨Z609,Z5988,Z609,Z609⟩,⟨(R Z1974 u118 118),Z7787,(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3386,(R Z4846 u100 100)⟩,⟨⟨Z882,(R Z6308 u80 80),Z882,Z882⟩,Z2244,Z3760,(R Z5279 u114 114)⟩⟩,⟨⟨⟨Z194,Z5563,Z194,Z194⟩,⟨(R u121 Z1270 121),Z6762,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2666,Z4443⟩,⟨⟨Z472,(R (R Z5739 u114 114) u117 117),Z472,Z472⟩,⟨(R (R Z1762 u100 100) u114 114),Z7239,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u121 Z2963 121),(R Z4670 u127 127)⟩,⟨⟨Z657,Z6068,Z657,Z657⟩,Z2052,Z3488,(R Z4894 u117 117)⟩,⟨⟨(R u84 Z1009 84),Z6400,(R u84 Z1009 84),(R u84 Z1009 84)⟩,(R u124 Z2284 124),Z3881,(R Z5346 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5384 u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1074 u117 117),Z6500,(R Z1074 u117 117),(R Z1074 u117 117)⟩,(R u126 Z2386 126),Z4038⟩,⟨⟨Z296,(R Z5611 u114 114),Z296,Z296⟩,⟨(R Z1495 u94 94),Z6876,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u62 (R u54 Z2792 54) 62),Z4518⟩,⟨⟨(R Z545 u91 91),(R Z5823 u114 114),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1836,(R Z7440 u80 80),Z1836,Z1836⟩,Z3231,Z4771⟩,⟨⟨(R u71 Z742 71),Z6172,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u121 Z2126 121),Z3620,(R Z5047 u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5409,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1132 7),Z6616,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2452 u103 103) u127 127),(R Z4240 u117 117)⟩,⟨⟨(R u7 Z339 7),(R Z5632 u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1606,Z6976,Z1606,Z1606⟩,(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z4587 u127 127)⟩,⟨⟨(R u28 Z566 28),(R (R (R Z5859 u114 114) u117 117) u127 127),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R Z1921 u103 103) u117 117),Z7631,(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,Z3352,(R Z4825 u127 127)⟩,⟨⟨Z811,Z6248,Z811,Z811⟩,(R u35 Z2198 35),Z3716,Z5239⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5526 u100 100) u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1219 84),Z6731,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2576,Z4402⟩,⟨⟨(R u65 Z415 65),(R (R Z5679 u100 100) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1706 u99 99),(R Z7193 u80 80),(R Z1706 u99 99),(R Z1706 u99 99)⟩,(R Z2929 u128 128),(R Z4634 u117 117)⟩,⟨⟨Z621,Z6012,Z621,Z621⟩,⟨(R u7 Z1986 7),Z7813,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3425,Z4859⟩,⟨⟨(R u84 Z904 84),(R Z6332 u80 80),(R u84 Z904 84),(R u84 Z904 84)⟩,Z2251,Z3823,(R Z5288 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5576 u114 114) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z6785 u80 80),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u124 (R u84 Z2701 84) 124),(R Z4455 u117 117)⟩,⟨⟨Z482,Z5765,Z482,Z482⟩,⟨(R u35 Z1779 35),Z7267,(R u35 Z1779 35),(R u35 Z1779 35)⟩,(R u57 Z3030 57),(R (R Z4679 u114 114) u117 117)⟩,⟨⟨Z683,Z6092,Z683,Z683⟩,Z2071,Z3505,(R Z4948 u117 117)⟩,⟨⟨(R (R u84 Z1018 84) u92 92),Z6420,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,Z2310,(R Z3927 u100 100),(R Z5351 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5391 u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1079,Z6520,Z1079,Z1079⟩,(R u126 Z2393 126),Z4058⟩,⟨⟨(R u7 Z315 7),Z5617,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u27 Z1554 27),Z6892,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2828,(R Z4530 u114 114)⟩,⟨⟨(R u28 Z549 28),(R Z5828 u117 117),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1876,(R Z7464 u80 80),Z1876,Z1876⟩,(R (R Z3235 u61 61) u64 64),(R Z4780 u117 117)⟩,⟨⟨(R u71 Z749 71),Z6188,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z2162 u46 46) u58 58),Z3647,Z5199⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5509 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1141 7),Z6660,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2475 u46 46) u64 64),Z4274⟩,⟨⟨(R u7 Z343 7),(R (R Z5639 u114 114) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1623 28),Z7012,(R u28 Z1623 28),(R u28 Z1623 28)⟩,Z2878,(R Z4598 u114 114)⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z5956,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨Z1928,Z7697,Z1928,Z1928⟩,Z3359,Z4833⟩,⟨⟨(R u1 Z830 1),Z6272,(R u1 Z830 1),(R u1 Z830 1)⟩,(R Z2236 u99 99),Z3733,(R Z5262 u114 114)⟩⟩,⟨⟨⟨Z141,(R (R Z5531 u100 100) u127 127),Z141,Z141⟩,⟨Z1224,Z6744,Z1224,Z1224⟩,(R u35 Z2632 35),(R Z4420 u127 127)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5694 u100 100) u114 114) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1726,(R Z7199 u80 80),Z1726,Z1726⟩,(R u121 Z2954 121),(R Z4647 u127 127)⟩,⟨⟨Z646,Z6032,Z646,Z646⟩,⟨(R u35 (R u7 Z1995 7) 35),Z7845,(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,Z3445,(R Z4870 u114 114)⟩,⟨⟨(R (R Z969 u87 87) u91 91),Z6352,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,Z2260,Z3837,(R Z5300 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5581 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 (R u27 Z1346 27) 28),(R Z6791 u80 80),(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,(R u54 Z2729 54),(R Z4468 u127 127)⟩,⟨⟨Z487,(R (R Z5775 u114 114) u117 117),Z487,Z487⟩,⟨(R u35 (R Z1791 u3 3) 35),Z7284,(R u35 (R Z1791 u3 3) 35),(R u35 (R Z1791 u3 3) 35)⟩,(R u57 (R u27 Z3034 27) 57),(R (R Z4691 u114 114) u127 127)⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z6108,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,(R (R Z2079 u100 100) u103 103),Z3545,Z4971⟩,⟨⟨Z1023,Z6440,Z1023,Z1023⟩,(R (R Z2320 u46 46) u61 61),Z3996,(R (R Z5359 u100 100) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5396 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1103,Z6572,Z1103,Z1103⟩,Z2404,Z4091⟩,⟨⟨(R u71 Z320 71),Z5622,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u27 Z1566 27),(R Z6917 u80 80),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2834,(R Z4550 u127 127)⟩,⟨⟨(R u28 Z556 28),(R (R Z5834 u117 117) u127 127),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1893,Z7602,Z1893,Z1893⟩,Z3320,Z4790⟩,⟨⟨Z770,Z6212,Z770,Z770⟩,Z2177,Z3666,(R Z5207 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5514,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1148 7),Z6680,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2501 u128 128),(R Z4310 u127 127)⟩,⟨⟨(R u71 Z364 71),(R Z5646 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z7038 u80 80),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,Z2897,Z4610⟩,⟨⟨Z599,(R Z5972 u80 80),Z599,Z599⟩,⟨Z1957,Z7723,Z1957,Z1957⟩,Z3378,(R Z4839 u100 100)⟩,⟨⟨(R u65 Z851 65),Z6292,(R u65 Z851 65),(R u65 Z851 65)⟩,(R Z2240 u99 99),Z3754,(R Z5271 u114 114)⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),(R Z5558 u127 127),(R (R Z166 u3 3) u20 20),(R (R Z166 u3 3) u20 20)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z6756,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,(R Z2662 u99 99),Z4434⟩,⟨⟨Z453,(R (R Z5701 u100 100) u127 127),Z453,Z453⟩,⟨Z1756,Z7219,Z1756,Z1756⟩,(R u121 Z2958 121),Z4654⟩,⟨⟨Z651,Z6048,Z651,Z651⟩,Z2038,Z3469,Z4880⟩,⟨⟨(R u84 Z1002 84),Z6380,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z2275,Z3866,Z5333⟩⟩,⟨⟨⟨Z269,(R (R Z5592 u100 100) u114 114),Z269,Z269⟩,⟨(R u28 (R u27 Z1395 27) 28),Z6851,(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,(R u62 (R u54 Z2777 54) 62),(R Z4482 u100 100)⟩,⟨⟨Z492,Z5793,Z492,Z492⟩,⟨(R u35 Z1822 35),(R Z7295 u80 80),(R u35 Z1822 35),(R u35 Z1822 35)⟩,(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),(R Z4707 u127 127)⟩,⟨⟨Z705,Z6124,Z705,Z705⟩,(R u57 Z2089 57),Z3570,(R Z4987 u117 117)⟩,⟨⟨Z1034,Z6460,Z1034,Z1034⟩,Z2336,(R Z4004 u100 100),Z5374⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5379,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1049,Z6484,Z1049,Z1049⟩,(R u126 Z2380 126),Z4024⟩,⟨⟨Z293,(R Z5602 u114 114),Z293,Z293⟩,⟨(R (R Z1471 u30 30) u61 61),Z6861,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u62 (R u54 Z2787 54) 62),(R (R Z4510 u100 100) u127 127)⟩,⟨⟨Z541,Z5818,Z541,Z541⟩,⟨(R u35 Z1827 35),Z7342,(R u35 Z1827 35),(R u35 Z1827 35)⟩,(R u126 (R u121 Z3157 121) 126),Z4735⟩,⟨⟨(R u7 Z720 7),Z6152,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u121 Z2117 121),Z3609,Z5031⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5405 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1126 u94 94) u118 118),Z6596,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R (R Z2448 u103 103) u127 127),Z4218⟩,⟨⟨(R u7 Z335 7),(R Z5628 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z6937 u80 80),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,Z2850,Z4570⟩,⟨⟨(R u28 Z563 28),(R Z5854 u114 114),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R Z1918 u103 103) u117 117),Z7624,(R (R Z1918 u103 103) u117 117),(R (R Z1918 u103 103) u117 117)⟩,Z3333,(R Z4798 u127 127)⟩,⟨⟨Z780,(R Z6236 u80 80),Z780,Z780⟩,(R Z2187 u122 122),Z3708,(R Z5231 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5520 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1205 u20 20),Z6708,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u57 Z2509 57),Z4391⟩,⟨⟨(R u1 Z389 1),(R Z5665 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1692 65),Z7148,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2925 u118 118) u128 128),(R Z4627 u114 114)⟩,⟨⟨Z615,Z5996,Z615,Z615⟩,⟨(R Z1976 u118 118),Z7795,(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3388,(R (R Z4848 u100 100) u127 127)⟩,⟨⟨(R Z885 u20 20),(R Z6316 u80 80),(R Z885 u20 20),(R Z885 u20 20)⟩,Z2246,Z3762,Z5280⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5565 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1271 121),Z6763,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2669,(R Z4446 u114 114)⟩,⟨⟨Z476,(R Z5740 u114 114),Z476,Z476⟩,⟨(R Z1763 u114 114),Z7262,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R (R u121 Z2964 121) u122 122),(R Z4671 u127 127)⟩,⟨⟨Z663,Z6072,Z663,Z663⟩,Z2053,Z3498,Z4928⟩,⟨⟨(R u84 Z1012 84),Z6404,(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R u124 Z2287 124),Z3882,Z5347⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5385,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1075 u87 87) u117 117),Z6504,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,(R u126 Z2388 126),(R Z4046 u127 127)⟩,⟨⟨Z298,Z5612,Z298,Z298⟩,⟨(R Z1496 u94 94),Z6878,(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2825,Z4523⟩,⟨⟨Z546,(R (R Z5824 u114 114) u117 117),Z546,Z546⟩,⟨Z1837,(R Z7453 u80 80),Z1837,Z1837⟩,(R (R Z3232 u61 61) u64 64),Z4773⟩,⟨⟨(R u71 Z745 71),(R Z6176 u80 80),(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z2157 u46 46) u58 58),Z3632,(R Z5050 u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5412 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1135 7),Z6620,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2453 u103 103) u127 127),Z4259⟩,⟨⟨(R u7 Z340 7),Z5633,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1611 28),Z6979,(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),Z4590⟩,⟨⟨Z574,(R (R Z5861 u114 114) u127 127),Z574,Z574⟩,⟨(R Z1922 u117 117),Z7655,(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z3353,(R Z4826 u100 100)⟩,⟨⟨(R u1 Z814 1),Z6252,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u35 Z2207 35),Z3718,(R Z5243 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5527 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1220 84),(R Z6733 u80 80),(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2613,Z4404⟩,⟨⟨(R u65 Z418 65),(R Z5680 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1720,(R Z7194 u80 80),Z1720,Z1720⟩,(R (R Z2930 u118 118) u128 128),(R Z4635 u117 117)⟩,⟨⟨Z623,Z6020,Z623,Z623⟩,⟨(R u35 (R u7 Z1990 7) 35),Z7815,(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,Z3427,Z4861⟩,⟨⟨(R u27 Z932 27),(R Z6340 u80 80),(R u27 Z932 27),(R u27 Z932 27)⟩,Z2253,Z3824,(R Z5292 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5577 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z6788 u80 80),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,(R u124 (R u84 Z2710 84) 124),Z4458⟩,⟨⟨Z483,(R Z5767 u127 127),Z483,Z483⟩,⟨(R u35 (R Z1787 u3 3) 35),Z7269,(R u35 (R Z1787 u3 3) 35),(R u35 (R Z1787 u3 3) 35)⟩,(R u57 (R u27 Z3031 27) 57),(R Z4682 u114 114)⟩,⟨⟨Z685,Z6096,Z685,Z685⟩,Z2072,Z3519,Z4966⟩,⟨⟨(R (R u84 Z1020 84) u92 92),Z6428,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,(R (R Z2316 u46 46) u61 61),Z3974,(R Z5353 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5392,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1082,Z6524,Z1082,Z1082⟩,(R u126 Z2394 126),Z4071⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z5619 u114 114),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1557,Z6901,Z1557,Z1557⟩,Z2829,(R Z4531 u114 114)⟩,⟨⟨Z551,Z5829,Z551,Z551⟩,⟨Z1879,Z7493,Z1879,Z1879⟩,Z3317,Z4786⟩,⟨⟨(R u71 Z751 71),Z6192,(R u71 Z751 71),(R u71 Z751 71)⟩,Z2167,Z3649,Z5200⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5510,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1143 7),Z6664,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2477 u46 46) u64 64),Z4278⟩,⟨⟨(R u7 Z344 7),(R (R Z5642 u114 114) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z7022,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,(R u54 Z2882 54),Z4602⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z5960,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨Z1951,Z7701,Z1951,Z1951⟩,Z3372,Z4835⟩,⟨⟨(R u65 Z840 65),Z6276,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z2237 u99 99),Z3735,(R Z5264 u117 117)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z5534,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨(R u84 Z1226 84),(R Z6749 u80 80),(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2646,(R Z4422 u100 100)⟩,⟨⟨(R u65 Z431 65),(R (R Z5695 u100 100) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1729,(R Z7200 u80 80),Z1729,Z1729⟩,(R u121 Z2955 121),(R Z4648 u127 127)⟩,⟨⟨Z647,Z6036,Z647,Z647⟩,⟨(R u35 (R u7 Z1996 7) 35),Z7847,(R u35 (R u7 Z1996 7) 35),(R u35 (R u7 Z1996 7) 35)⟩,Z3446,Z4876⟩,⟨⟨(R u84 Z997 84),Z6356,(R u84 Z997 84),(R u84 Z997 84)⟩,Z2269,Z3840,(R (R Z5302 u114 114) u127 127)⟩⟩,⟨⟨⟨Z247,(R (R Z5583 u117 117) u127 127),Z247,Z247⟩,⟨(R u28 (R u27 Z1347 27) 28),Z6809,(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,Z2735,(R Z4470 u100 100)⟩,⟨⟨Z488,Z5789,Z488,Z488⟩,⟨(R u35 Z1819 35),Z7287,(R u35 Z1819 35),(R u35 Z1819 35)⟩,(R u124 (R u121 Z3046 121) 124),(R Z4695 u117 117)⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z6112 u80 80),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,(R (R Z2081 u100 100) u103 103),Z3546,(R Z4975 u117 117)⟩,⟨⟨Z1025,Z6444,Z1025,Z1025⟩,(R Z2321 u61 61),Z3998,Z5365⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5397 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1105,Z6580,Z1105,Z1105⟩,Z2407,Z4102⟩,⟨⟨(R u71 Z324 71),(R Z5624 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1568,Z6920,Z1568,Z1568⟩,Z2836,(R Z4551 u127 127)⟩,⟨⟨Z557,(R Z5836 u127 127),Z557,Z557⟩,⟨Z1894,Z7603,Z1894,Z1894⟩,Z3321,Z4792⟩,⟨⟨Z771,Z6216,Z771,Z771⟩,Z2180,Z3689,Z5222⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5515 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1149 7),Z6684,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2503 u80 80) u128 128),(R Z4311 u127 127)⟩,⟨⟨(R u71 Z366 71),(R Z5647 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1659,Z7059,Z1659,Z1659⟩,Z2910,(R Z4618 u127 127)⟩,⟨⟨Z603,Z5976,Z603,Z603⟩,⟨Z1961,Z7771,Z1961,Z1961⟩,Z3382,(R Z4840 u100 100)⟩,⟨⟨(R u65 Z854 65),(R Z6296 u80 80),(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z2241 u99 99),Z3756,(R Z5273 u117 117)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z5559,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z6759,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,(R Z2663 u99 99),Z4435⟩,⟨⟨Z456,(R (R Z5702 u100 100) u117 117),Z456,Z456⟩,⟨(R (R Z1759 u100 100) u114 114),Z7224,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R u121 Z2959 121),(R Z4659 u117 117)⟩,⟨⟨Z652,Z6052,Z652,Z652⟩,Z2041,Z3470,(R Z4882 u127 127)⟩,⟨⟨(R u84 Z1003 84),Z6384,(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R u124 Z2278 124),Z3868,(R Z5336 u117 117)⟩⟩,⟨⟨⟨Z270,(R (R Z5594 u100 100) u117 117),Z270,Z270⟩,⟨(R u28 (R u27 Z1397 27) 28),Z6854,(R u28 (R u27 Z1397 27) 28),(R u28 (R u27 Z1397 27) 28)⟩,(R u62 (R u54 Z2780 54) 62),(R Z4486 u100 100)⟩,⟨⟨Z493,(R Z5795 u127 127),Z493,Z493⟩,⟨(R u35 Z1823 35),(R Z7298 u80 80),(R u35 Z1823 35),(R u35 Z1823 35)⟩,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R Z4711 u117 117)⟩,⟨⟨(R u7 Z707 7),Z6128,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u57 Z2093 57),Z3589,(R Z4990 u127 127)⟩,⟨⟨Z1038,Z6464,Z1038,Z1038⟩,Z2342,Z4010,Z5375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5381 u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1072 u87 87) u117 117),Z6488,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,(R u126 Z2382 126),(R Z4026 u114 114)⟩,⟨⟨Z294,Z5608,Z294,Z294⟩,⟨(R (R Z1472 u30 30) u61 61),Z6874,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u62 (R u54 Z2789 54) 62),(R (R Z4511 u100 100) u127 127)⟩,⟨⟨(R Z543 u91 91),(R Z5819 u117 117),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u35 Z1828 35),Z7388,(R u35 Z1828 35),(R u35 Z1828 35)⟩,(R u126 Z3198 126),(R Z4739 u100 100)⟩,⟨⟨(R u7 Z722 7),Z6160,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u121 Z2121 121),Z3610,(R Z5035 u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5407 u114 114) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1127 u94 94) u118 118),Z6600,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R Z2449 u103 103),Z4227⟩,⟨⟨(R u7 Z336 7),Z5629,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1604 u87 87) u91 91) u127 127),(R Z6940 u80 80),(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R (R Z1604 u87 87) u91 91) u127 127)⟩,Z2851,(R Z4575 u117 117)⟩,⟨⟨Z564,(R (R Z5856 u114 114) u127 127),Z564,Z564⟩,⟨(R Z1919 u103 103),Z7627,(R Z1919 u103 103),(R Z1919 u103 103)⟩,Z3341,Z4813⟩,⟨⟨Z782,Z6240,Z782,Z782⟩,(R Z2188 u122 122),Z3713,(R Z5234 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5524 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1206,Z6712,Z1206,Z1206⟩,(R u57 Z2518 57),Z4392⟩,⟨⟨(R u1 Z392 1),(R Z5672 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1703 65),Z7163,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2926 u118 118) u128 128),Z4630⟩,⟨⟨Z618,Z6000,Z618,Z618⟩,⟨(R u7 Z1981 7),Z7808,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3390,(R Z4853 u114 114)⟩,⟨⟨(R u84 Z892 84),(R Z6320 u80 80),(R u84 Z892 84),(R u84 Z892 84)⟩,Z2247,Z3763,(R Z5281 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5571 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1288,(R Z6780 u80 80),Z1288,Z1288⟩,(R u124 Z2697 124),(R Z4447 u114 114)⟩,⟨⟨Z478,(R Z5747 u117 117),Z478,Z478⟩,⟨(R (R Z1764 u100 100) u114 114),Z7263,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,Z3018,(R Z4674 u114 114)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z6080,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,Z2055,Z3500,(R Z4931 u114 114)⟩,⟨⟨(R u84 Z1015 84),Z6408,(R u84 Z1015 84),(R u84 Z1015 84)⟩,(R Z2290 u100 100),Z3883,(R Z5348 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z5386 u117 117),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z1076,Z6512,Z1076,Z1076⟩,(R u126 Z2390 126),(R Z4047 u127 127)⟩,⟨⟨(R u7 Z304 7),Z5614,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1498 u94 94),Z6879,(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2826,Z4524⟩,⟨⟨Z547,(R Z5825 u114 114),Z547,Z547⟩,⟨Z1871,(R Z7457 u80 80),Z1871,Z1871⟩,(R (R Z3233 u61 61) u64 64),Z4776⟩,⟨⟨(R u71 Z746 71),Z6180,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z2159 u46 46) u58 58),Z3642,(R Z5196 u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5414 u117 117) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1137 7),Z6628,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2454,Z4263⟩,⟨⟨(R u7 Z341 7),Z5635,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1612 28),Z6986,(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R (R (R Z2876 u87 87) u103 103) u127 127),Z4594⟩,⟨⟨Z576,(R (R Z5865 u117 117) u127 127),Z576,Z576⟩,⟨(R (R Z1923 u103 103) u117 117),Z7657,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,Z3355,Z4830⟩,⟨⟨(R u1 Z817 1),Z6260,(R u1 Z817 1),(R u1 Z817 1)⟩,Z2212,Z3719,(R Z5246 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5528 u100 100) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1221 84),Z6740,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u35 Z2619 35),(R Z4418 u127 127)⟩,⟨⟨(R u65 Z421 65),(R (R Z5686 u100 100) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1723,(R Z7197 u80 80),Z1723,Z1723⟩,(R u57 Z2947 57),Z4640⟩,⟨⟨Z625,Z6024,Z625,Z625⟩,⟨(R u7 Z1992 7),Z7843,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3441,Z4868⟩,⟨⟨(R u27 Z935 27),(R Z6344 u80 80),(R u27 Z935 27),(R u27 Z935 27)⟩,Z2255,Z3833,(R Z5294 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5578,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z6789 u80 80),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,(R u54 Z2722 54),(R Z4466 u127 127)⟩,⟨⟨Z485,(R Z5768 u114 114),Z485,Z485⟩,⟨(R u35 (R Z1788 u3 3) 35),Z7271,(R u35 (R Z1788 u3 3) 35),(R u35 (R Z1788 u3 3) 35)⟩,(R u57 Z3032 57),(R Z4683 u114 114)⟩,⟨⟨Z687,Z6100,Z687,Z687⟩,(R (R Z2077 u100 100) u103 103),Z3521,(R Z4967 u100 100)⟩,⟨⟨(R (R u84 Z1021 84) u92 92),Z6432,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,(R (R Z2318 u46 46) u61 61),Z3976,(R Z5354 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5393 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1088,Z6528,Z1088,Z1088⟩,Z2401,(R Z4074 u100 100)⟩,⟨⟨(R u71 Z318 71),Z5620,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u27 Z1558 27),Z6905,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2830,(R Z4539 u117 117)⟩,⟨⟨(R u28 Z552 28),(R Z5831 u127 127),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1885,Z7557,Z1885,Z1885⟩,Z3318,Z4788⟩,⟨⟨(R Z754 u80 80),Z6200,(R Z754 u80 80),(R Z754 u80 80)⟩,Z2173,Z3651,Z5201⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5512,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1145 7),Z6668,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2485,Z4283⟩,⟨⟨(R u71 Z361 71),(R Z5643 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z7024,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,Z2885,Z4603⟩,⟨⟨(R (R Z597 u80 80) u92 92),Z5964,(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨Z1952,Z7704,Z1952,Z1952⟩,Z3373,(R Z4837 u127 127)⟩,⟨⟨(R u65 Z843 65),Z6284,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2238,Z3739,Z5265⟩⟩,⟨⟨⟨(R Z163 u3 3),Z5552,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u84 Z1227 84),Z6751,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R Z2660 u99 99),Z4427⟩,⟨⟨Z440,(R (R Z5698 u100 100) u117 117),Z440,Z440⟩,⟨Z1735,Z7207,Z1735,Z1735⟩,(R u121 Z2956 121),(R Z4650 u114 114)⟩,⟨⟨Z649,Z6040,Z649,Z649⟩,⟨(R u7 Z1997 7),Z7850,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3451,(R Z4877 u114 114)⟩,⟨⟨(R u84 Z999 84),Z6360,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u124 Z2271 124),Z3854,(R Z5307 u117 117)⟩⟩,⟨⟨⟨Z267,(R Z5585 u127 127),Z267,Z267⟩,⟨(R u28 (R u27 Z1349 27) 28),Z6815,(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,(R Z2745 u61 61),(R Z4474 u100 100)⟩,⟨⟨Z490,(R Z5790 u114 114),Z490,Z490⟩,⟨(R u35 Z1820 35),Z7290,(R u35 Z1820 35),(R u35 Z1820 35)⟩,(R u124 (R u121 Z3047 121) 124),Z4698⟩,⟨⟨(R Z703 u94 94),Z6116,(R Z703 u94 94),(R Z703 u94 94)⟩,Z2083,Z3547,(R Z4978 u127 127)⟩,⟨⟨Z1027,Z6448,Z1027,Z1027⟩,Z2325,Z3999,(R Z5369 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5399 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1108,Z6584,Z1108,Z1108⟩,Z2413,(R Z4119 u127 127)⟩,⟨⟨(R u71 Z327 71),Z5625,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u27 Z1572 27),Z6923,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2839,Z4562⟩,⟨⟨(R u28 Z558 28),(R (R Z5839 u114 114) u117 117),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1895,Z7604,Z1895,Z1895⟩,Z3322,(R Z4793 u114 114)⟩,⟨⟨Z774,Z6224,Z774,Z774⟩,(R Z2183 u122 122),Z3691,(R Z5223 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5516,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1182,Z6688,Z1182,Z1182⟩,(R (R Z2504 u80 80) u128 128),Z4371⟩,⟨⟨(R u71 Z367 71),(R (R Z5649 u117 117) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u35 (R u1 Z1663 1) 35),(R Z7073 u80 80),(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,Z2911,(R Z4619 u127 127)⟩,⟨⟨Z605,Z5980,Z605,Z605⟩,⟨Z1963,Z7772,Z1963,Z1963⟩,Z3384,(R Z4842 u100 100)⟩,⟨⟨(R u65 Z856 65),(R Z6300 u80 80),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2242,Z3758,Z5277⟩⟩,⟨⟨⟨(R u84 Z181 84),Z5561,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z6760,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,(R Z2664 u99 99),Z4439⟩,⟨⟨Z459,(R (R (R Z5704 u100 100) u117 117) u127 127),Z459,Z459⟩,⟨(R Z1760 u100 100),Z7225,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u121 Z2960 121),Z4662⟩,⟨⟨Z653,Z6056,Z653,Z653⟩,Z2044,Z3471,(R Z4889 u114 114)⟩,⟨⟨(R u84 Z1006 84),Z6392,(R u84 Z1006 84),(R u84 Z1006 84)⟩,(R u124 Z2280 124),Z3875,(R Z5340 u100 100)⟩⟩,⟨⟨⟨Z288,(R (R Z5597 u100 100) u127 127),Z288,Z288⟩,⟨(R u28 (R u27 Z1400 27) 28),Z6858,(R u28 (R u27 Z1400 27) 28),(R u28 (R u27 Z1400 27) 28)⟩,(R u62 (R u54 Z2781 54) 62),(R (R Z4490 u100 100) u114 114)⟩,⟨⟨(R u27 Z503 27),(R Z5802 u114 114),(R u27 Z503 27),(R u27 Z503 27)⟩,⟨(R u35 Z1824 35),Z7334,(R u35 Z1824 35),(R u35 Z1824 35)⟩,(R u124 (R (R Z3121 u92 92) u122 122) 124),(R (R Z4720 u117 117) u127 127)⟩,⟨⟨(R u7 Z710 7),Z6136,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u57 Z2095 57),Z3591,(R Z4994 u100 100)⟩,⟨⟨Z1044,Z6472,Z1044,Z1044⟩,Z2345,Z4014,(R Z5376 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22224 ok22224)
