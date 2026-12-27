import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s33711 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 94564040146951) (lf 111061680865316) (lf 155653)) (node (lf 10773132750418740527108) (lf 85769960767516) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13356277955) (lf 8053932104) (lf 13356277955) (lf 13356277955)) (node (lf 2023651) (lf 5682272789415183171592) (lf 2023651) (lf 2023651))) (node (node (lf 614411) (lf 9329000524) (lf 130854635290686) (lf 614411)) (node (lf 26941055131661) (lf 94566053789740) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436448837) (lf 131949851967578) (lf 5436448837) (lf 5436448837)) (node (lf 3293453) (lf 5682272791614206427148) (lf 3293453) (lf 3293453))) (node (node (lf 5570224147) (lf 98961147199512) (lf 5570224147) (lf 5570224147)) (node (lf 16174686381) (lf 98964503085108) (lf 16174686381) (lf 16174686381)) (node (lf 52232909840411) (lf 1130517865612050452) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375425) (lf 7674539170375017906196) (lf 3375425) (lf 3375425))) (node (node (lf 1946329101) (lf 774704903854850076) (lf 1946329101) (lf 1946329101)) (node (lf 4228276267) (lf 1080969471201968192) (lf 4228276267) (lf 4228276267)) (node (lf 1108016365720846534) (lf 1130534359494672422) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3449251) (lf 7674755344256643710998) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597575) (lf 98965375254580) (lf 7453340383171314171946) (lf 1597575)) (node (lf 125906229502117) (lf 6715425585324827770924) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369543813) (lf 8053801036) (lf 15369543813) (lf 15369543813)) (node (lf 8523800663) (lf 7010456377123196321800) (lf 8523800663) (lf 8523800663))) (node (node (lf 774698310208405636) (lf 9329000538) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130303739076749) (lf 819754093999734836) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448523) (lf 131949851967594) (lf 14027448523) (lf 14027448523)) (node (lf 3326231) (lf 7010483400919983849484) (lf 3326231) (lf 3326231))) (node (node (lf 83417800140907063963435012) (lf 105557948629016) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12148170899) (lf 1026920777310076982) (lf 12148170899) (lf 12148170899)) (node (lf 1827025) (lf 16845553686) (lf 1827025) (lf 1827025)) (node (lf 3457353) (lf 7010555462912068419604) (lf 3457353) (lf 3457353))) (node (node (lf 2214846491) (lf 7084369465202851627036) (lf 2214846491) (lf 2214846491)) (node (lf 4362592303) (lf 105561170034752) (lf 4362592303) (lf 4362592303)) (node (lf 62129856929895) (lf 1130525564072607792) (lf 62129856929895) (lf 62129856929895)) (node (lf 9060401163) (lf 6272640667264605274138) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 2483200005) (lf 1026920779927552054) (lf 104465416306736) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 8855256905078282829868) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035941177349128326) (lf 8456699980) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941693) (lf 8191120055436793167880) (lf 1941693) (lf 1941693))) (node (node (lf 1433735) (lf 9329115242) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 864790092957876276) (lf 7449468967) (lf 7449468967)) (node (lf 44535388905489) (lf 1130514566271811592) (lf 44535388905489) (lf 44535388905489)) (node (lf 3227943) (lf 936849886958714892) (lf 3227943) (lf 3227943))) (node (node (lf 47832447000599) (lf 125351037075480) (lf 47832447000599) (lf 47832447000599)) (node (lf 103915996881045) (lf 1035927976699150390) (lf 103915996881045) (lf 103915996881045)) (node (lf 15369789635) (lf 1130493677161185312) (lf 15369789635) (lf 15369789635)) (node (lf 3277151) (lf 122055723565076) (lf 3277151) (lf 3277151))) (node (node (lf 10625612834976808796176) (lf 8486367050803601473564) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 105565935550638) (lf 1080969471202246720) (lf 105565935550638) (lf 105565935550638)) (node (lf 110621361578709332567638062) (lf 1130534361105285182) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 131948911722507) (lf 855785095008075808) (lf 131948911722507) (lf 131948911722507)))) (node (node (node (lf 581639) (lf 1080969471201902603) (lf 13289062470) (lf 581639)) (node (lf 101166882259080) (lf 94563771973676) (lf 101166882259080) (lf 101166882259080)) (node (lf 58829979623499) (lf 8456585302) (lf 58829979623499) (lf 58829979623499)) (node (lf 3293443) (lf 8191246156226359771144) (lf 3293443) (lf 3293443))) (node (node (lf 10805715085) (lf 85769020735512) (lf 10805715085) (lf 10805715085)) (node (lf 35737416605713) (lf 1026919677798563892) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728661) (lf 1130514566540247052) (lf 1728661) (lf 1728661)) (node (lf 3375413) (lf 5903633724897170210836) (lf 3375413) (lf 3375413))) (node (node (lf 6107160603) (lf 125352379449368) (lf 6107160603) (lf 6107160603)) (node (lf 135802102669463) (lf 1035927976967716918) (lf 135802102669463) (lf 135802102669463)) (node (lf 129757741613220) (lf 1130507971080994852) (lf 129757741613220) (lf 129757741613220)) (node (lf 3244399) (lf 855785094336987158) (lf 3244399) (lf 3244399))) (node (node (lf 12013838499) (lf 1035913683047907356) (lf 12013838499) (lf 12013838499)) (node (lf 141300197695665) (lf 131948912230472) (lf 141300197695665) (lf 141300197695665)) (node (lf 141303419363505) (lf 16846274670) (lf 141303419363505) (lf 141303419363505)) (node (lf 85769020735495) (lf 8191264183819008819232) (lf 85769020735495) (lf 85769020735495))))) (node (node (node (node (lf 286731) (lf 94567328989228) (lf 909828290939273254) (lf 286731)) (node (lf 12148056227) (lf 8855464061865049227292) (lf 12148056227) (lf 12148056227)) (node (lf 13624729795) (lf 8456699976) (lf 13624729795) (lf 13624729795)) (node (lf 2056403) (lf 7010438362724686807048) (lf 2056403) (lf 2056403))) (node (node (lf 1663115) (lf 9060434006) (lf 122058944790596) (lf 1663115)) (node (lf 1351106279510458380) (lf 1026915281496997932) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 12248998395249496195084) (lf 1080989262411546724) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 3244303) (lf 7674521151578461880332) (lf 3244303) (lf 3244303))) (node (node (lf 14161191059) (lf 1035926877187244056) (lf 14161191059) (lf 14161191059)) (node (lf 16174817457) (lf 864791189114060854) (lf 16174817457) (lf 16174817457)) (node (lf 191321063653404) (lf 1130491477466808342) (lf 191321063653404) (lf 191321063653404)) (node (lf 3547567) (lf 828750302298767380) (lf 3547567) (lf 3547567))) (node (node (lf 86322065875085) (lf 774704905868115996) (lf 86322065875085) (lf 86322065875085)) (node (lf 172627486720026) (lf 105559156686912) (lf 172627486720026) (lf 172627486720026)) (node (lf 1108016365720617126) (lf 1130511270018580522) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3187075) (lf 114359276273686) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 1026919677798285323) (lf 7453376411968333201450) (lf 1335443)) (node (lf 30239724199971) (lf 810742496698466348) (lf 30239724199971) (lf 30239724199971)) (node (lf 56629748359235) (lf 1080989262411497548) (lf 56629748359235) (lf 56629748359235)) (node (lf 7986667575) (lf 8191047997842755108872) (lf 7986667575) (lf 7986667575))) (node (node (lf 385041) (lf 8456454151) (lf 385041) (lf 385041)) (node (lf 8707709976289488486540) (lf 8855256909476329340980) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893198023) (lf 1130484879457419272) (lf 13893198023) (lf 13893198023)) (node (lf 3277083) (lf 6494019602851450667020) (lf 3277083) (lf 3277083))) (node (node (lf 10537312403) (lf 1035933474257109016) (lf 10537312403) (lf 10537312403)) (node (lf 1482805) (lf 100063611781174) (lf 1482805) (lf 1482805)) (node (lf 1712289) (lf 1130494776270176282) (lf 1712289) (lf 1712289)) (node (lf 3244363) (lf 936849887495585812) (lf 3244363) (lf 3244363))) (node (node (lf 2080595991) (lf 819740900128636956) (lf 2080595991) (lf 2080595991)) (node (lf 35738356211743) (lf 105560230543424) (lf 35738356211743) (lf 35738356211743)) (node (lf 62129856897103) (lf 138001998348358) (lf 62129856897103) (lf 62129856897103)) (node (lf 94567328481304) (lf 7453250302382673575962) (lf 94567328481304) (lf 94567328481304)))) (node (node (node (lf 11074084997) (lf 100064887128118) (lf 891817192172601406) (lf 11074084997)) (node (lf 12416589991) (lf 864785692495446060) (lf 12416589991) (lf 12416589991)) (node (lf 44535120453701) (lf 8053801046) (lf 44535120453701) (lf 44535120453701)) (node (lf 1720444884563640382) (lf 909828288926007304) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1187857) (lf 131950724448368) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 1026919677798449204) (lf 12819243183) (lf 12819243183)) (node (lf 12396716465226540187664) (lf 1130534357481406472) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3195179) (lf 7453340366678639755276) (lf 3195179) (lf 3195179))) (node (node (lf 84023517546408279781031942) (lf 8053686296) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 846776247694688404) (lf 100064014549046) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1876069) (lf 138001058627616) (lf 1876069) (lf 1876069)) (node (lf 3391845) (lf 7453178242589612261398) (lf 3391845) (lf 3391845))) (node (node (lf 10805813393) (lf 85767007830044) (lf 10805813393) (lf 10805813393)) (node (lf 175926223028272) (lf 105561572966464) (lf 175926223028272) (lf 175926223028272)) (node (lf 131957436235982) (lf 1130525565549002822) (lf 131957436235982) (lf 131957436235982)) (node (lf 9329115160) (lf 936849888300892192) (lf 9329115160) (lf 9329115160)))) (node (node (node (lf 1630343) (lf 5771952135) (lf 14899675230) (lf 1630343)) (node (lf 58827026571307) (lf 94566053675052) (lf 58827026571307) (lf 58827026571307)) (node (lf 99740291233317385855918090) (lf 125351439925338) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 3482023) (lf 111059801817096) (lf 3482023) (lf 3482023))) (node (node (lf 11879456905) (lf 810742494416699416) (lf 11879456905) (lf 11879456905)) (node (lf 11215908654132681342992) (lf 98964502921268) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232641372183) (lf 1130534357749841932) (lf 52232641372183) (lf 52232641372183)) (node (lf 3522869) (lf 7305586274501646270484) (lf 3522869) (lf 3522869))) (node (node (lf 85772310036618) (lf 126451891093528) (lf 85772310036618) (lf 85772310036618)) (node (lf 135801968320663) (lf 1080963973644107830) (lf 135801968320663) (lf 135801968320663)) (node (lf 61029808136231) (lf 16845668388) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408241) (lf 936849887629803542) (lf 3408241) (lf 3408241))) (node (node (lf 15235080355) (lf 85770363306012) (lf 15235080355) (lf 15235080355)) (node (lf 9445602264933595545760) (lf 126450683035720) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1153054011731837136) (lf 7231754255613330292744) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 1080949679992307723) (lf 130852622024736) (lf 1080949679992307723) (lf 1080949679992307723))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94567329153068) (lf 7674737338654227218470) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 8855473069064303984668) (lf 125906229436579) (lf 125906229436579)) (node (lf 15235375299) (lf 7114244172) (lf 15235375299) (lf 15235375299)) (node (lf 1728691) (lf 7674521149379438624776) (lf 1728691) (lf 1728691))) (node (node (lf 80999653353768227677749252) (lf 131950455947350) (lf 122059079008326) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 1080958476085968940) (lf 97318390292621) (lf 97318390292621)) (node (lf 6376005711) (lf 125352782266468) (lf 6376005711) (lf 6376005711)) (node (lf 3178773) (lf 6125012663782550487052) (lf 3178773) (lf 3178773))) (node (node (lf 12013756563) (lf 100060390408216) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 8486367065097252634678) (lf 1466419) (lf 1466419)) (node (lf 69825364451359) (lf 1130500273559961622) (lf 69825364451359) (lf 69825364451359)) (node (lf 3227973) (lf 87970862596116) (lf 3227973) (lf 3227973))) (node (node (lf 103914654638229) (lf 810733699665920028) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953559213) (lf 1080969471202000960) (lf 12953559213) (lf 12953559213)) (node (lf 1630363545429098538) (lf 1130525563669954602) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3383707) (lf 6272613645666841002010) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 98965375615028) (lf 111062083518506) (lf 1089541)) (node (lf 10847144912193109417990) (lf 810742499382820908) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 56630687883331) (lf 1080990361923141708) (lf 56630687883331) (lf 56630687883331)) (node (lf 25233924214) (lf 8191075019440519381000) (lf 25233924214) (lf 25233924214))) (node (node (lf 647215) (lf 125352782102539) (lf 647215) (lf 647215)) (node (lf 3288719403) (lf 864790089602433076) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 1130493675550572552) (lf 16040714439) (lf 16040714439)) (node (lf 3244321) (lf 7453250294686092181516) (lf 3244321) (lf 3244321))) (node (node (lf 12147990677) (lf 105561572507672) (lf 12147990677) (lf 12147990677)) (node (lf 1387137825643986964) (lf 1026920777310109750) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1859683) (lf 1130507970409906202) (lf 1859683) (lf 1859683)) (node (lf 3342673) (lf 7453367392674450538516) (lf 3342673) (lf 3342673))) (node (node (lf 6375596055) (lf 8855256896282189807644) (lf 6375596055) (lf 6375596055)) (node (lf 8523341879) (lf 8486529200181396406336) (lf 8523341879) (lf 8523341879)) (node (lf 69826438324327) (lf 2056376) (lf 69826438324327) (lf 69826438324327)) (node (lf 100064886702104) (lf 909828290133966874) (lf 100064886702104) (lf 100064886702104)))) (node (node (node (lf 13221601413) (lf 105562176667712) (lf 1071961177267748926) (lf 13221601413)) (node (lf 11879620745) (lf 864785694508711980) (lf 11879620745) (lf 11879620745)) (node (lf 1477224663142154308) (lf 1080989262411497558) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 2105537) (lf 7231979435594699227144) (lf 2105537) (lf 2105537))) (node (node (lf 5435957261) (lf 810733698323546136) (lf 5435957261) (lf 5435957261)) (node (lf 16040452267) (lf 98961818484788) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 1130491476795719692) (lf 1728595) (lf 1728595)) (node (lf 3375405) (lf 8781532961585907662860) (lf 3375405) (lf 3375405))) (node (node (lf 18143619768341) (lf 8456421400) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638307581975) (lf 1080963973643976758) (lf 34638307581975) (lf 34638307581975)) (node (lf 1603336999258325028) (lf 1130517866417356832) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359079) (lf 7453205264187376533526) (lf 3359079) (lf 3359079))) (node (node (lf 1335331) (lf 1035913683047874588) (lf 1335331) (lf 1335331)) (node (lf 106115691389105) (lf 7114162248) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407076245678) (lf 1130525565817438282) (lf 131407076245678) (lf 131407076245678)) (node (lf 810733704162213916) (lf 7453340377673756033056) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 9740205138888510980100) (lf 9060679752) (lf 7674728344649111994430) (lf 9740205138888510980100)) (node (lf 90068884478223274941366282) (lf 94565114232876) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13624688778) (lf 126450951569498) (lf 13624688778) (lf 13624688778)) (node (lf 3178761) (lf 130851011411976) (lf 3178761) (lf 3178761))) (node (node (lf 14027202705) (lf 1035922479140667416) (lf 14027202705) (lf 14027202705)) (node (lf 11216124835161333661712) (lf 98964100300852) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 12618104419007622332438) (lf 1130493676355878932) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3506487) (lf 82473304375316) (lf 3506487) (lf 3506487))) (node (node (lf 18143888236557) (lf 8456585240) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076626847213796245654) (lf 1080963974583681078) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 13208400238163494748198) (lf 138001058676774) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3539313) (lf 7453340372176197894166) (lf 3539313) (lf 3539313))) (node (node (lf 1351717) (lf 85769021210652) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 8456454216) (lf 1597507) (lf 1597507)) (node (lf 1153054011731607728) (lf 5682263782215928414216) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 810742494416699399) (lf 909828290805055524) (lf 810742494416699399) (lf 810742494416699399))))) (node (node (node (node (lf 1335429) (lf 864790088797028363) (lf 891813892698193962) (lf 1335429)) (node (lf 12148056197) (lf 85770363551772) (lf 12148056197) (lf 12148056197)) (node (lf 55530505183301) (lf 125351037190220) (lf 55530505183301) (lf 55530505183301)) (node (lf 8121147495) (lf 5903651732698609958920) (lf 8121147495) (lf 8121147495))) (node (node (lf 95118293082253) (lf 125351037190155) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390243469) (lf 94566456688684) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 1080990362460094566) (lf 7449731147) (lf 7449731147)) (node (lf 3162391) (lf 7010456379322219577356) (lf 3162391) (lf 3162391))) (node (node (lf 29138736029715) (lf 100062672109592) (lf 29138736029715) (lf 29138736029715)) (node (lf 450611) (lf 864791192469504054) (lf 450611) (lf 450611)) (node (lf 12913288357382577569822) (lf 1130512368188047382) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3260743) (lf 6494019607249497178132) (lf 3260743) (lf 3260743))) (node (node (lf 846764701413228692) (lf 8412526031313100505116) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12684992669) (lf 1026926274868330560) (lf 12684992669) (lf 12684992669)) (node (lf 16175177901) (lf 1130507971886301232) (lf 16175177901) (lf 16175177901)) (node (lf 3506559) (lf 7453205266386399789082) (lf 3506559) (lf 3506559)))) (node (node (node (lf 4630585349) (lf 100064886882358) (lf 891813893100847152) (lf 4630585349)) (node (lf 12282355879) (lf 819749695953223724) (lf 12282355879) (lf 12282355879)) (node (lf 98531217821735768226848774) (lf 8053932108) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2056429) (lf 90169080578056) (lf 2056429) (lf 2056429))) (node (node (lf 1433745) (lf 126452897923174) (lf 1433745) (lf 1433745)) (node (lf 3154468903) (lf 8486367063997741006900) (lf 3154468903) (lf 3154468903)) (node (lf 44535523156041) (lf 138001058430984) (lf 44535523156041) (lf 44535523156041)) (node (lf 3195173) (lf 855785093665898508) (lf 3195173) (lf 3195173))) (node (node (lf 30238247673875) (lf 7114129432) (lf 30238247673875) (lf 30238247673875)) (node (lf 103915996995733) (lf 100063611813942) (lf 103915996995733) (lf 103915996995733)) (node (lf 7181492323) (lf 1130517866014703642) (lf 7181492323) (lf 7181492323)) (node (lf 3178845) (lf 8191264177221939052564) (lf 3178845) (lf 3178845))) (node (node (lf 35736342732825) (lf 864776895462899740) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691372719) (lf 1026926276613275712) (lf 106115691372719) (lf 106115691372719)) (node (lf 69826438324271) (lf 1130514569895690302) (lf 69826438324271) (lf 69826438324271)) (node (lf 9328869400) (lf 111061009776666) (lf 9328869400) (lf 9328869400)))) (node (node (node (lf 1105927) (lf 1035933474257109003) (lf 13154844740) (lf 1105927)) (node (lf 101166882275492) (lf 1035922479140896812) (lf 101166882275492) (lf 101166882275492)) (node (lf 1663051) (lf 126451891093590) (lf 1663051) (lf 1663051)) (node (lf 3219847) (lf 104462731952136) (lf 3219847) (lf 3219847))) (node (node (lf 3288604689) (lf 85767678558232) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715651750) (lf 98963160662068) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107586627) (lf 1130500272888872972) (lf 6107586627) (lf 6107586627)) (node (lf 3211569) (lf 8191264172823892541452) (lf 3211569) (lf 3211569))) (node (node (lf 1261025489527685140) (lf 8456454168) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 11437512780695877238806) (lf 1026920777712959542) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 129757741859012) (lf 1130494776941264932) (lf 129757741859012) (lf 129757741859012)) (node (lf 3391851) (lf 828755799991205910) (lf 3391851) (lf 3391851))) (node (node (lf 2886000675) (lf 85770363273244) (lf 2886000675) (lf 2886000675)) (node (lf 106115557171377) (lf 6040502344) (lf 106115557171377) (lf 106115557171377)) (node (lf 202317723713584) (lf 16846028880) (lf 202317723713584) (lf 202317723713584)) (node (lf 85771235803164) (lf 7674737335355692335136) (lf 85771235803164) (lf 85771235803164)))) (node (node (node (lf 1138699) (lf 125351037075467) (lf 7674755366246876266558) (lf 1138699)) (node (lf 94569476931722) (lf 1026915279752085548) (lf 94569476931722) (lf 94569476931722)) (node (lf 44535388921869) (lf 131948912394330) (lf 44535388921869) (lf 44535388921869)) (node (lf 3293449) (lf 828743704692031500) (lf 3293449) (lf 3293449))) (node (node (lf 1812111379) (lf 94566456066072) (lf 1812111379) (lf 1812111379)) (node (lf 16174686383) (lf 8855473082258443518004) (lf 16174686383) (lf 16174686383)) (node (lf 6376087579) (lf 138001058529300) (lf 6376087579) (lf 6376087579)) (node (lf 3440955) (lf 828747003763834900) (lf 3440955) (lf 3440955))) (node (node (lf 1946378253) (lf 6715389547731715719196) (lf 1946378253) (lf 1946378253)) (node (lf 12416639157) (lf 105559156654144) (lf 12416639157) (lf 12416639157)) (node (lf 135805726941383) (lf 1130514568285077542) (lf 135805726941383) (lf 135805726941383)) (node (lf 3252619) (lf 107762206408726) (lf 3252619) (lf 3252619))) (node (node (lf 29140078338053) (lf 1026906483659063324) (lf 29140078338053) (lf 29140078338053)) (node (lf 5033746499) (lf 126450951569480) (lf 5033746499) (lf 5033746499)) (node (lf 811059) (lf 7453151213295266594824) (lf 811059) (lf 811059)) (node (lf 819749699509993516) (lf 104464611000356) (lf 819749699509993516) (lf 819749699509993516)))))) (node (node (node (node (node (lf 286725) (lf 94567328858156) (lf 130852890460196) (lf 286725)) (node (lf 10773348923200854310916) (lf 85770363420700) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13624713411) (lf 8456585288) (lf 13624713411) (lf 13624713411)) (node (lf 2023635) (lf 6272568599774962565128) (lf 2023635) (lf 2023635))) (node (node (lf 1155211) (lf 8053686279) (lf 108864805060676) (lf 1155211)) (node (lf 24741897609229) (lf 1026915280154820652) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 8456699994) (lf 44535388872717) (lf 44535388872717)) (node (lf 3326221) (lf 828744804203675660) (lf 3326221) (lf 3326221))) (node (node (lf 10134659219) (lf 98961818288152) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607917) (lf 1080962874669400116) (lf 132504104607917) (lf 132504104607917)) (node (lf 745549) (lf 1130525562193559572) (lf 745549) (lf 745549)) (node (lf 3408193) (lf 8191048004439824875540) (lf 3408193) (lf 3408193))) (node (node (lf 88521223397525) (lf 8486276978811053899804) (lf 88521223397525) (lf 88521223397525)) (node (lf 4228210715) (lf 105561169920064) (lf 4228210715) (lf 4228210715)) (node (lf 1108016365720846502) (lf 1130500274902138922) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3473785) (lf 8191264178321450680342) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1204363) (lf 98961818288135) (lf 104465013653546) (lf 1204363)) (node (lf 125906229436549) (lf 7084360466799689891884) (lf 125906229436549) (lf 125906229436549)) (node (lf 125357547602052) (lf 8456454220) (lf 125357547602052) (lf 125357547602052)) (node (lf 8523800631) (lf 7305604282303086018568) (lf 8523800631) (lf 8523800631))) (node (node (lf 774704907479523466) (lf 131950724382810) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 6936768500368374268044) (lf 8412535051706494795828) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448519) (lf 8456700010) (lf 14027448519) (lf 14027448519)) (node (lf 3490073) (lf 7453205258689818394636) (lf 3490073) (lf 3490073))) (node (node (lf 10182728842672787832836) (lf 105558217064472) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12282388643) (lf 1035927976699035702) (lf 12282388643) (lf 12282388643)) (node (lf 1826977) (lf 1130534358420930582) (lf 1826977) (lf 1826977)) (node (lf 3490121) (lf 855785094202769428) (lf 3490121) (lf 3490121))) (node (node (lf 2214846487) (lf 819740898920677404) (lf 2214846487) (lf 2214846487)) (node (lf 4362592287) (lf 105561572687936) (lf 4362592287) (lf 4362592287)) (node (lf 69826572574827) (lf 16845766704) (lf 69826572574827) (lf 69826572574827)) (node (lf 9329115143) (lf 6494019610548032061466) (lf 9329115143) (lf 9329115143)))) (node (node (node (lf 4630814725) (lf 1035927976698888203) (lf 108863462883376) (lf 4630814725)) (node (lf 11879637157) (lf 819749698234925100) (lf 11879637157) (lf 11879637157)) (node (lf 126457193447558) (lf 125351037190230) (lf 126457193447558) (lf 126457193447558)) (node (lf 140754267504828) (lf 93467615510536) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 1695879) (lf 9060728938) (lf 1695879) (lf 1695879)) (node (lf 7449600047) (lf 98961147363380) (lf 7449600047) (lf 7449600047)) (node (lf 12396576851988690042896) (lf 1130517864806744072) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3260711) (lf 12349177868) (lf 3260711) (lf 3260711))) (node (node (lf 47832446984211) (lf 126450682920984) (lf 47832446984211) (lf 47832446984211)) (node (lf 846777897163571364) (lf 100062672371766) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 15369789603) (lf 1130494776672829472) (lf 15369789603) (lf 15369789603)) (node (lf 3318163) (lf 130851816718356) (lf 3318163) (lf 3318163))) (node (node (lf 10625612834976808763408) (lf 864776897476165660) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12819284142) (lf 105561170198592) (lf 12819284142) (lf 12819284142)) (node (lf 110621361574202983892762670) (lf 1130534361507938372) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 8053260295) (lf 882806692772347936) (lf 8053260295) (lf 8053260295)))) (node (node (node (lf 1122439) (lf 105561572507655) (lf 936859785516154954) (lf 1122439)) (node (lf 1400875) (lf 94564040409132) (lf 1400875) (lf 1400875)) (node (lf 58829979639883) (lf 131949449314390) (lf 58829979639883) (lf 58829979639883)) (node (lf 3318163) (lf 108860778528776) (lf 3318163) (lf 3318163))) (node (node (lf 11879456909) (lf 1080949679992307736) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446957) (lf 1035926877187522612) (lf 62126769446957) (lf 62126769446957)) (node (lf 1613973) (lf 1130517865075179532) (lf 1613973) (lf 1613973)) (node (lf 3391797) (lf 6272568606372032331796) (lf 3391797) (lf 3391797))) (node (node (lf 6107127827) (lf 125352782102552) (lf 6107127827) (lf 6107127827)) (node (lf 105015642841255) (lf 8855473083357955145782) (lf 105015642841255) (lf 105015642841255)) (node (lf 1892455) (lf 1130514568150859812) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 882806692101259286) (lf 3285391) (lf 3285391))) (node (node (lf 15235063971) (lf 85769021128732) (lf 15235063971) (lf 15235063971)) (node (lf 141300197630113) (lf 8053768264) (lf 141300197630113) (lf 141300197630113)) (node (lf 132507191877809) (lf 5460866824533992112136) (lf 132507191877809) (lf 132507191877809)) (node (lf 85769020735499) (lf 111061412429856) (lf 85769020735499) (lf 85769020735499))))) (node (node (node (node (lf 286739) (lf 94567329103916) (lf 936849888703545382) (lf 286739)) (node (lf 15369281699) (lf 1026906485001322524) (lf 15369281699) (lf 15369281699)) (node (lf 14161600707) (lf 6040502348) (lf 14161600707) (lf 14161600707)) (node (lf 2056371) (lf 7231799291609604079624) (lf 2056371) (lf 2056371))) (node (node (lf 1155085) (lf 125353386082390) (lf 7674755370644922777670) (lf 1155085)) (node (lf 1351104630041640972) (lf 1035922479409578028) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1695823) (lf 125352379498596) (lf 1695823) (lf 1695823)) (node (lf 3260687) (lf 82472767504396) (lf 3260687) (lf 3260687))) (node (node (lf 10403111059) (lf 1080962874132037656) (lf 10403111059) (lf 10403111059)) (node (lf 16174686353) (lf 864791189785149494) (lf 16174686353) (lf 16174686353)) (node (lf 1826911) (lf 1130493676490096662) (lf 1826911) (lf 1826911)) (node (lf 3391811) (lf 7010483405318030360596) (lf 3391811) (lf 3391811))) (node (node (lf 103914386186389) (lf 774704906270769180) (lf 103914386186389) (lf 103914386186389)) (node (lf 172627486654490) (lf 1026926274868248640) (lf 172627486654490) (lf 172627486654490)) (node (lf 9076870067985174806694) (lf 1130512369530224682) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3219847) (lf 122055857782806) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 1026919680415924276) (lf 108863060230186) (lf 1597587)) (node (lf 56628540137507) (lf 810742496966901804) (lf 56628540137507) (lf 56628540137507)) (node (lf 47834058006599) (lf 125352379449420) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781943) (lf 828750301493461000) (lf 16577781943) (lf 16577781943))) (node (node (lf 385035) (lf 9060728922) (lf 385035) (lf 385035)) (node (lf 8707709974640019669132) (lf 819754096281436212) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966972619) (lf 1130485978969063432) (lf 14966972619) (lf 14966972619)) (node (lf 3293467) (lf 828755799320117260) (lf 3293467) (lf 3293467))) (node (node (lf 12147925139) (lf 105560230330392) (lf 12147925139) (lf 12147925139)) (node (lf 29140480991253) (lf 100064014434358) (lf 29140480991253) (lf 29140480991253)) (node (lf 2105505) (lf 1130496975293464602) (lf 2105505) (lf 2105505)) (node (lf 3391821) (lf 12349243412) (lf 3391821) (lf 3391821))) (node (node (lf 4228112411) (lf 8412535038512355262492) (lf 4228112411) (lf 4228112411)) (node (lf 69823350956087) (lf 1080969471202115648) (lf 69823350956087) (lf 69823350956087)) (node (lf 62129856897071) (lf 138002266783818) (lf 62129856897071) (lf 62129856897071)) (node (lf 98959536357383) (lf 96767358402586) (lf 98959536357383) (lf 98959536357383)))) (node (node (node (lf 13221568645) (lf 100064887242806) (lf 909831590682116158) (lf 13221568645)) (node (lf 11879637129) (lf 8486367059599694495788) (lf 11879637129) (lf 11879637129)) (node (lf 40136939708425) (lf 8456454230) (lf 40136939708425) (lf 40136939708425)) (node (lf 1720444884563509310) (lf 999900281473581064) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1140957193) (lf 131949851967499) (lf 1140957193) (lf 1140957193)) (node (lf 16040468655) (lf 1035926877187407924) (lf 16040468655) (lf 16040468655)) (node (lf 16174948559) (lf 1130484879725854732) (lf 16174948559) (lf 16174948559)) (node (lf 3244331) (lf 104463000387596) (lf 3244331) (lf 3244331))) (node (node (lf 100065692762246) (lf 8456339480) (lf 100065692762246) (lf 100065692762246)) (node (lf 846777897163456660) (lf 1026920777310224438) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 55531981545509) (lf 1130507970812559392) (lf 55531981545509) (lf 55531981545509)) (node (lf 3424613) (lf 6272613643467817746454) (lf 3424613) (lf 3424613))) (node (node (lf 12953329821) (lf 85767678918684) (lf 12953329821) (lf 12953329821)) (node (lf 175926223028256) (lf 5771984968) (lf 175926223028256) (lf 175926223028256)) (node (lf 131957436235950) (lf 16845946950) (lf 131957436235950) (lf 131957436235950)) (node (lf 9060728856) (lf 999900283084193824) (lf 9060728856) (lf 9060728856)))) (node (node (node (lf 1122313) (lf 5771952139) (lf 15973417070) (lf 1122313)) (node (lf 7181017131) (lf 94566456328236) (lf 7181017131) (lf 7181017131)) (node (lf 99740291233317385788735498) (lf 1080989262411497562) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3514795) (lf 8781559980984648679432) (lf 3514795) (lf 3514795))) (node (node (lf 14026940553) (lf 819749693805658136) (lf 14026940553) (lf 14026940553)) (node (lf 11216124826914795126800) (lf 1026919677798596660) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 65426780905495) (lf 1130485979774369812) (lf 65426780905495) (lf 65426780905495)) (node (lf 3359031) (lf 7453160227091591118868) (lf 3359031) (lf 3359031))) (node (node (lf 10403070090) (lf 126452293746712) (lf 10403070090) (lf 10403070090)) (node (lf 7010591510958326464662) (lf 100063612059702) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65427854647335) (lf 1130534359360454692) (lf 65427854647335) (lf 65427854647335)) (node (lf 3441009) (lf 999900282413105174) (lf 3441009) (lf 3441009))) (node (node (lf 12013887651) (lf 85767947468828) (lf 12013887651) (lf 12013887651)) (node (lf 9445602264933595480224) (lf 7114276936) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1153054011731837104) (lf 7453115184498247565320) (lf 1153054011731837104) (lf 1153054011731837104)) (node (lf 85769960259591) (lf 7453250307880231714852) (lf 85769960259591) (lf 85769960259591))))) (node (node (node (node (lf 1106053) (lf 819754091852234759) (lf 108862791794726) (lf 1106053)) (node (lf 12148121765) (lf 1035913684256079900) (lf 12148121765) (lf 12148121765)) (node (lf 8338874188302428700867) (lf 131948912230476) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1126035161941164210) (lf 8191029983444245594120) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 81000833945388945089052676) (lf 131948912230411) (lf 130855172161606) (lf 81000833945388945089052676)) (node (lf 103915460059301) (lf 94566456573996) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449747535) (lf 1080990361923174502) (lf 7449747535) (lf 7449747535)) (node (lf 3195157) (lf 6272586616372495335436) (lf 3195157) (lf 3195157))) (node (node (lf 14161240211) (lf 100060658843672) (lf 14161240211) (lf 14161240211)) (node (lf 3691421747) (lf 864791191127326774) (lf 3691421747) (lf 3691421747)) (node (lf 69825364418639) (lf 138001058545686) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162439) (lf 6272631656766815633428) (lf 3162439) (lf 3162439))) (node (node (lf 103914654638221) (lf 810733699934355484) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953559197) (lf 105561169952832) (lf 12953559197) (lf 12953559197)) (node (lf 1630363545428901930) (lf 16845717546) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3408255) (lf 6493974574551758274586) (lf 3408255) (lf 3408255)))) (node (node (node (lf 872488965) (lf 98964502642695) (lf 8781559999676346351658) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 7084369473998944649260) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630687948871) (lf 126451891093580) (lf 56630687948871) (lf 56630687948871)) (node (lf 25233924214) (lf 87970057289736) (lf 25233924214) (lf 25233924214))) (node (node (lf 81605370723245044590002182) (lf 126450951569419) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 864790090273521716) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 1130494775062216712) (lf 16040845519) (lf 16040845519)) (node (lf 3277089) (lf 93467883945996) (lf 3277089) (lf 3277089))) (node (node (lf 12147925125) (lf 5771952152) (lf 12147925125) (lf 12147925125)) (node (lf 169328347742228) (lf 1035927976699068470) (lf 169328347742228) (lf 169328347742228)) (node (lf 6913040483) (lf 1130511268944838682) (lf 6913040483) (lf 6913040483)) (node (lf 3359063) (lf 7453376399873705295892) (lf 3359063) (lf 3359063))) (node (node (lf 6375858207) (lf 819740902141902876) (lf 6375858207) (lf 6375858207)) (node (lf 8523341871) (lf 1026926275271098432) (lf 8523341871) (lf 8523341871)) (node (lf 61030076833871) (lf 138004682702958) (lf 61030076833871) (lf 61030076833871)) (node (lf 9060286488) (lf 12349292570) (lf 9060286488) (lf 9060286488)))) (node (node (node (lf 11074183301) (lf 105559156588551) (lf 909834889216999492) (lf 11074183301)) (node (lf 12416491657) (lf 864785694911365164) (lf 12416491657) (lf 12416491657)) (node (lf 1477220814650114056) (lf 125352782102614) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 3162371) (lf 7305766411889671651336) (lf 3162371) (lf 3162371))) (node (node (lf 2214731785) (lf 819740897712504856) (lf 2214731785) (lf 2214731785)) (node (lf 12819226791) (lf 98962086920244) (lf 12819226791) (lf 12819226791)) (node (lf 6107619411) (lf 1130493675819008012) (lf 6107619411) (lf 6107619411)) (node (lf 3391789) (lf 7453376395475658784780) (lf 3391789) (lf 3391789))) (node (node (lf 13745439023113) (lf 7114276888) (lf 13745439023113) (lf 13745439023113)) (node (lf 65424633159703) (lf 100063611928630) (lf 65424633159703) (lf 65424633159703)) (node (lf 195719848296484) (lf 1130525562998865952) (lf 195719848296484) (lf 195719848296484)) (node (lf 3408231) (lf 87970996813846) (lf 3408231) (lf 3408231))) (node (node (lf 2617548835) (lf 85769021095964) (lf 2617548835) (lf 2617548835)) (node (lf 106115691389089) (lf 131948912148552) (lf 106115691389089) (lf 106115691389089)) (node (lf 1974385) (lf 16845979722) (lf 1974385) (lf 1974385)) (node (lf 819740903416971292) (lf 104464342564896) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 9740205143287027277830) (lf 9060728904) (lf 107764890763326) (lf 9740205143287027277830)) (node (lf 783720904639398026) (lf 1080958476085805100) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 113263322349706) (lf 1080990361923141722) (lf 113263322349706) (lf 113263322349706)) (node (lf 3211529) (lf 5534689831825006821388) (lf 3211529) (lf 3211529))) (node (node (lf 7674638256168252833928) (lf 94565113888792) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702701) (lf 98964502954036) (lf 11879702701) (lf 11879702701)) (node (lf 12618104422856248573974) (lf 1130494775867523092) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3522871) (lf 6051225691885624573972) (lf 3522871) (lf 3522871))) (node (node (lf 2214830107) (lf 131949449314328) (lf 2214830107) (lf 2214830107)) (node (lf 9076653869361651826838) (lf 100064014827574) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 131407143526599) (lf 1130507971215212582) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359091) (lf 104463671476246) (lf 3359091) (lf 3359091))) (node (node (lf 29140078338083) (lf 1080949679992782876) (lf 29140078338083) (lf 29140078338083)) (node (lf 4765294659) (lf 1080989262411497544) (lf 4765294659) (lf 4765294659)) (node (lf 1153054011597390000) (lf 5903624711100845686792) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 810742494416699403) (lf 12349374500) (lf 810742494416699403) (lf 810742494416699403))))) (node (node (node (node (lf 1597573) (lf 98960878764039) (lf 12349423658) (lf 1597573)) (node (lf 15369412773) (lf 1080949680529866780) (lf 15369412773) (lf 15369412773)) (node (lf 55530236715013) (lf 126450683035724) (lf 55530236715013) (lf 55530236715013)) (node (lf 8121147479) (lf 6125012661583527231496) (lf 8121147479) (lf 8121147479))) (node (node (lf 95118293049477) (lf 126452897726554) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915728511117) (lf 7084369478396991160372) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989319) (lf 1080990362862747750) (lf 6375989319) (lf 6375989319)) (node (lf 3227927) (lf 7453178237092054122508) (lf 3227927) (lf 3227927))) (node (node (lf 29139004465171) (lf 1080963973643681816) (lf 29139004465171) (lf 29139004465171)) (node (lf 417811) (lf 100060658991158) (lf 417811) (lf 417811)) (node (lf 12913288357382309134366) (lf 1130514567211335702) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3293511) (lf 7010528441314304147476) (lf 3293511) (lf 3293511))) (node (node (lf 846764701413228684) (lf 8486313007608072929308) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 864795044384964764) (lf 1035933474257289280) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15906676909) (lf 1130512369932877872) (lf 15906676909) (lf 15906676909)) (node (lf 3539327) (lf 6272631660065350516762) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1409392645) (lf 100061329932299) (lf 936849889374634032) (lf 1409392645)) (node (lf 15503581351) (lf 8412535047308448284716) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821735768159698950) (lf 8456585292) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2056381) (lf 91268592222216) (lf 2056381) (lf 2056381))) (node (node (lf 1695889) (lf 126452293746699) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 864790091615698996) (lf 4228243499) (lf 4228243499)) (node (lf 62127843434573) (lf 1130507969201946632) (lf 62127843434573) (lf 62127843434573)) (node (lf 3227941) (lf 882806691430170636) (lf 3227941) (lf 3227941))) (node (node (lf 47830433718291) (lf 8053653528) (lf 47830433718291) (lf 47830433718291)) (node (lf 103916265447589) (lf 100064014467126) (lf 103916265447589) (lf 103916265447589)) (node (lf 6913024067) (lf 1130525562596212762) (lf 6913024067) (lf 6913024067)) (node (lf 3195229) (lf 111060607123476) (lf 3195229) (lf 3195229))) (node (node (lf 35736342700049) (lf 864776896133988380) (lf 35736342700049) (lf 35736342700049)) (node (lf 105565935550638) (lf 1035933474525855808) (lf 105565935550638) (lf 105565935550638)) (node (lf 69826438291535) (lf 1130517868430622782) (lf 69826438291535) (lf 69826438291535)) (node (lf 126452897726488) (lf 7453223284083444187168) (lf 126452897726488) (lf 126452897726488)))) (node (node (node (lf 73735) (lf 105560230330375) (lf 1071964475802632260) (lf 73735)) (node (lf 96768164659336) (lf 94565114118188) (lf 96768164659336) (lf 96768164659336)) (node (lf 50033081294923) (lf 126452293746774) (lf 50033081294923) (lf 50033081294923)) (node (lf 3227907) (lf 7453367386077380771848) (lf 3227907) (lf 3227907))) (node (node (lf 5436088337) (lf 85767946993688) (lf 5436088337) (lf 5436088337)) (node (lf 1450033) (lf 1080962874132234292) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 138001058463756) (lf 1728707) (lf 1728707)) (node (lf 3244337) (lf 111060070252556) (lf 3244337) (lf 3244337))) (node (node (lf 1261025489527668744) (lf 1035953265466703896) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 105015777091751) (lf 8855464076158700388406) (lf 105015777091751) (lf 105015777091751)) (node (lf 129757741858980) (lf 1130496975964553252) (lf 129757741858980) (lf 129757741858980)) (node (lf 3441003) (lf 7453250300183650320406) (lf 3441003) (lf 3441003))) (node (node (lf 3422871587) (lf 85767678951452) (lf 3422871587) (lf 3422871587)) (node (lf 106115557171361) (lf 125351037157448) (lf 106115557171361) (lf 106115557171361)) (node (lf 202317723467824) (lf 1130534362313244752) (lf 202317723467824) (lf 202317723467824)) (node (lf 85771235835932) (lf 8191246169420499304480) (lf 85771235835932) (lf 85771235835932)))) (node (node (node (lf 106507) (lf 126450682920971) (lf 111063425695806) (lf 106507)) (node (lf 95668988559498) (lf 1035922479141044268) (lf 95668988559498) (lf 95668988559498)) (node (lf 5167996997) (lf 8053932122) (lf 5167996997) (lf 5167996997)) (node (lf 3178765) (lf 7010429357724455305228) (lf 3178765) (lf 3178765))) (node (node (lf 3422724115) (lf 819754091852234776) (lf 3422724115) (lf 3422724115)) (node (lf 132504104607919) (lf 1035926878798266420) (lf 132504104607919) (lf 132504104607919)) (node (lf 6107586587) (lf 1130507970007253012) (lf 6107586587) (lf 6107586587)) (node (lf 3473723) (lf 7010456383720266088468) (lf 3473723) (lf 3473723))) (node (node (lf 18143888187405) (lf 774704902646890524) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526455) (lf 1026926274868215872) (lf 12953526455) (lf 12953526455)) (node (lf 135805726941351) (lf 1130517866820010022) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375481) (lf 7674737329858134196246) (lf 3375481) (lf 3375481))) (node (node (lf 55528894341157) (lf 1035913683048022044) (lf 55528894341157) (lf 55528894341157)) (node (lf 5570617411) (lf 1080990361923141704) (lf 5570617411) (lf 5570617411)) (node (lf 679987) (lf 7674512142180183867400) (lf 679987) (lf 679987)) (node (lf 864785695783780396) (lf 7453376408669798318116) (lf 864785695783780396) (lf 864785695783780396)))))) (node (node (node (node (node (lf 548869) (lf 1026915279751708683) (lf 7453250308979743342630) (lf 548869)) (node (lf 10773348927598900822020) (lf 8486529180390187106332) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14161584323) (lf 131949449314376) (lf 14161584323) (lf 14161584323)) (node (lf 2023603) (lf 6493929528659879837704) (lf 2023603) (lf 2023603))) (node (node (lf 1269899) (lf 8053686283) (lf 111063828348996) (lf 1269899)) (node (lf 26941055082509) (lf 8855464070661142249516) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436448781) (lf 1035953265735155812) (lf 5436448781) (lf 5436448781)) (node (lf 3162383) (lf 7231799293808627335180) (lf 3162383) (lf 3162383))) (node (node (lf 10403094675) (lf 98962086723608) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833297) (lf 98964503199796) (lf 132503030833297) (lf 132503030833297)) (node (lf 745501) (lf 1130534358286712852) (lf 745501) (lf 745501)) (node (lf 3440961) (lf 84672327663636) (lf 3440961) (lf 3440961))) (node (node (lf 88521223397517) (lf 774704904928591900) (lf 88521223397517) (lf 88521223397517)) (node (lf 3422904347) (lf 105561572573248) (lf 3422904347) (lf 3422904347)) (node (lf 1071983720075411622) (lf 138001058709546) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3506553) (lf 111060741341206) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1335435) (lf 98965106901044) (lf 8781505956480817807402) (lf 1335435)) (node (lf 8412526040113556504708) (lf 810742495758942252) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 1035953265466703948) (lf 1630279) (lf 1630279)) (node (lf 7986798679) (lf 7453178234893030866952) (lf 7986798679) (lf 7986798679))) (node (node (lf 774704907278172292) (lf 8053800971) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8707709976289488486564) (lf 8486322028001467220020) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966989007) (lf 131949852033136) (lf 14966989007) (lf 14966989007)) (node (lf 3162395) (lf 7453223273088327909388) (lf 3162395) (lf 3162395))) (node (node (lf 10182836931262867980292) (lf 105559156588568) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12282388627) (lf 100062672257078) (lf 12282388627) (lf 12282388627)) (node (lf 14966988961) (lf 1130491477735243802) (lf 14966988961) (lf 14966988961)) (node (lf 3162443) (lf 891813891221798932) (lf 3162443) (lf 3162443))) (node (node (lf 4228128799) (lf 819740899189112860) (lf 4228128799) (lf 4228128799)) (node (lf 8523358271) (lf 1026926274868363328) (lf 8523358271) (lf 8523358271)) (node (lf 62129856929871) (lf 1130534360165761072) (lf 62129856929871) (lf 62129856929871)) (node (lf 85771235328024) (lf 828755800259641370) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 9463472261) (lf 100062672109575) (lf 111062486171696) (lf 9463472261)) (node (lf 12416508069) (lf 819749698637578284) (lf 12416508069) (lf 12416508069)) (node (lf 126457663250566) (lf 7114276950) (lf 126457663250566) (lf 126457663250566)) (node (lf 69826438225983) (lf 96766150443016) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1695919) (lf 8456585227) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 98961818452020) (lf 11879702699) (lf 11879702699)) (node (lf 101553901283135817486237712) (lf 1130525561388253192) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3309863) (lf 1071957875780075532) (lf 3309863) (lf 3309863))) (node (node (lf 84022336846697872777953286) (lf 7114162200) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 846777897163571348) (lf 1080963973643943990) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 15504007363) (lf 1130496975696117792) (lf 15504007363) (lf 15504007363)) (node (lf 3514795) (lf 6272586621870053474326) (lf 3514795) (lf 3514795))) (node (node (lf 10625612834976674545680) (lf 8855301932278463594524) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 1581121) (lf 105561572851776) (lf 1581121) (lf 1581121)) (node (lf 132507192058063) (lf 1130514570432561222) (lf 132507192058063) (lf 132507192058063)) (node (lf 9060679704) (lf 891813892027105312) (lf 9060679704) (lf 9060679704)))) (node (node (node (lf 1237127) (lf 105562445430848) (lf 13557497930) (lf 1237127)) (node (lf 25841543503907) (lf 1035922479140929580) (lf 25841543503907) (lf 25841543503907)) (node (lf 58829979607107) (lf 131949851967574) (lf 58829979607107) (lf 58829979607107)) (node (lf 3350935) (lf 7674755336560062316552) (lf 3350935) (lf 3350935))) (node (node (lf 14026940557) (lf 85769960259608) (lf 14026940557) (lf 14026940557)) (node (lf 62125695672337) (lf 1080962874132316212) (lf 62125695672337) (lf 62125695672337)) (node (lf 14094467220) (lf 1130525561656688652) (lf 14094467220) (lf 14094467220)) (node (lf 3424565) (lf 828744804740546580) (lf 3424565) (lf 3424565))) (node (node (lf 85232590831888008332066826) (lf 126450951569432) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015642742935) (lf 1035927977907241014) (lf 105015642742935) (lf 105015642742935)) (node (lf 56631493189671) (lf 1130517866685792292) (lf 56631493189671) (lf 56631493189671)) (node (lf 3309935) (lf 891813891356016662) (lf 3309935) (lf 3309935))) (node (node (lf 11476983971) (lf 1080949679992700956) (lf 11476983971) (lf 11476983971)) (node (lf 7121298999747529801888) (lf 8456421448) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 132507057660081) (lf 5682227753418909384712) (lf 132507057660081) (lf 132507057660081)) (node (lf 85771235967004) (lf 8781559994178788212768) (lf 85771235967004) (lf 85771235967004))))) (node (node (node (node (lf 548883) (lf 94566456066055) (lf 999900283486847014) (lf 548883)) (node (lf 99517413499043) (lf 1026906485403975708) (lf 99517413499043) (lf 99517413499043)) (node (lf 15235342531) (lf 125351037157452) (lf 15235342531) (lf 15235342531)) (node (lf 1859795) (lf 7305586267904576503816) (lf 1859795) (lf 1859795))) (node (node (lf 42333143965709) (lf 126450683002891) (lf 8191291226307494019142) (lf 42333143965709)) (node (lf 1351106279510409228) (lf 8855473077860397006892) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5436465227) (lf 125352782151780) (lf 5436465227) (lf 5436465227)) (node (lf 3293455) (lf 5903651734897633214476) (lf 3293455) (lf 3293455))) (node (node (lf 12013723795) (lf 98964099989528) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607889) (lf 864791190053584950) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232909938767) (lf 1130494776001740822) (lf 52232909938767) (lf 52232909938767)) (node (lf 3490115) (lf 7231844334202947633172) (lf 3490115) (lf 3490115))) (node (node (lf 103914386186381) (lf 6715425576528734748700) (lf 103914386186381) (lf 103914386186381)) (node (lf 172626681348122) (lf 1035933474257207360) (lf 172626681348122) (lf 172626681348122)) (node (lf 61030076604459) (lf 1130514568553513002) (lf 61030076604459) (lf 61030076604459)) (node (lf 3416479) (lf 130851950936086) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597603) (lf 1035926877187244043) (lf 7674755355251759988778) (lf 1597603)) (node (lf 10846928735012479320070) (lf 8486313016404165951532) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630151028807) (lf 125352782102604) (lf 56630151028807) (lf 56630151028807)) (node (lf 16577773750) (lf 7231844327605877866504) (lf 16577773750) (lf 16577773750))) (node (node (lf 253959) (lf 9329164378) (lf 253959) (lf 253959)) (node (lf 8707709976289488437388) (lf 819754096684089396) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714443) (lf 1130488177992351752) (lf 16040714443) (lf 16040714443)) (node (lf 3178785) (lf 7010528436916257636364) (lf 3178785) (lf 3178785))) (node (node (lf 99516339626117) (lf 1080969471201902616) (lf 99516339626117) (lf 99516339626117)) (node (lf 169328347856932) (lf 100061330112566) (lf 169328347856932) (lf 169328347856932)) (node (lf 17248690337) (lf 1130500273828397082) (lf 17248690337) (lf 17248690337)) (node (lf 3178833) (lf 7453340371076686266388) (lf 3178833) (lf 3178833))) (node (node (lf 6375596059) (lf 8486322014807327686684) (lf 6375596059) (lf 6375596059)) (node (lf 4228309039) (lf 105561170067520) (lf 4228309039) (lf 4228309039)) (node (lf 69826572574799) (lf 138002669437008) (lf 69826572574799) (lf 69826572574799)) (node (lf 98959536357387) (lf 855785094605422618) (lf 98959536357387) (lf 98959536357387)))) (node (node (node (lf 10000375941) (lf 105562176553024) (lf 936853188446388286) (lf 10000375941)) (node (lf 12416508041) (lf 864785693569187884) (lf 12416508041) (lf 12416508041)) (node (lf 44535120453641) (lf 1035953265466703958) (lf 44535120453641) (lf 44535120453641)) (node (lf 2105585) (lf 12349145096) (lf 2105585) (lf 2105585))) (node (node (lf 2214731789) (lf 9329164408) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 1080962874132201524) (lf 11745452199) (lf 11745452199)) (node (lf 16174948497) (lf 1130485979237498892) (lf 16174948497) (lf 16174948497)) (node (lf 3260715) (lf 7453367388276404027404) (lf 3260715) (lf 3260715))) (node (node (lf 10134634630) (lf 7114244120) (lf 10134634630) (lf 10134634630)) (node (lf 1499191) (lf 1035927976699183158) (lf 1499191) (lf 1499191)) (node (lf 195719848542276) (lf 1130512368859136032) (lf 195719848542276) (lf 195719848542276)) (node (lf 3457381) (lf 828750302432985110) (lf 3457381) (lf 3457381))) (node (node (lf 12953329809) (lf 85767947354140) (lf 12953329809) (lf 12953329809)) (node (lf 175926222913568) (lf 6040420424) (lf 175926222913568) (lf 175926222913568)) (node (lf 131957436039342) (lf 1130534361642156102) (lf 131957436039342) (lf 131957436039342)) (node (lf 774704900767711243) (lf 12349341728) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 9739988966106397196292) (lf 9060433992) (lf 7305793463174249873470) (lf 9739988966106397196292)) (node (lf 7181033515) (lf 1026915279752052780) (lf 7181033515) (lf 7181033515)) (node (lf 113263322349706) (lf 125352379449434) (lf 113263322349706) (lf 113263322349706)) (node (lf 3547567) (lf 114358336749576) (lf 3547567) (lf 3547567))) (node (node (lf 11879587985) (lf 94562832187416) (lf 11879587985) (lf 11879587985)) (node (lf 91882494649641645491191824) (lf 98963160776756) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12618104422856248672326) (lf 1130488178797658132) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3408183) (lf 7674521155976508391444) (lf 3408183) (lf 3408183))) (node (node (lf 1286173) (lf 131948912394264) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651925158) (lf 100064014712886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 13208400242012121219142) (lf 1130496976098770982) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3457393) (lf 12349259798) (lf 3457393) (lf 3457393))) (node (node (lf 15235113123) (lf 1026906483659030556) (lf 15235113123) (lf 15235113123)) (node (lf 9445602264933327044768) (lf 131948912263240) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1085498367919390896) (lf 76974940848136) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 85769960259595) (lf 93469494558756) (lf 85769960259595) (lf 85769960259595))))) (node (node (node (node (lf 1138821) (lf 819754091852234763) (lf 111061815083046) (lf 1138821)) (node (lf 11611185285) (lf 1080949679992946716) (lf 11611185285) (lf 11611185285)) (node (lf 1613893) (lf 8053768268) (lf 1613893) (lf 1613893)) (node (lf 2023543) (lf 82472499068936) (lf 2023543) (lf 2023543))) (node (node (lf 81000834017446539126980612) (lf 9060679766) (lf 130855440597066) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 1080958476622889004) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 126451891126374) (lf 5302214727) (lf 5302214727)) (node (lf 3227925) (lf 6493947545257412608012) (lf 3227925) (lf 3227925))) (node (node (lf 7748434236364146507923) (lf 1026920777309929496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 434227) (lf 8855301946572114755638) (lf 434227) (lf 434227)) (node (lf 69825364418591) (lf 1130507970141470742) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211591) (lf 7453223277486374420500) (lf 3211591) (lf 3211591))) (node (node (lf 103914386137229) (lf 810733700605444124) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058221) (lf 105561572606016) (lf 12685058221) (lf 12685058221)) (node (lf 1630361895557480490) (lf 1130534359763107882) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3441023) (lf 828750302701420570) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1409359877) (lf 864791193341919286) (lf 130853293113386) (lf 1409359877)) (node (lf 12282290339) (lf 819749695013699628) (lf 12282290339) (lf 12282290339)) (node (lf 98530627489893313900199942) (lf 126452293746764) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 3080313) (lf 7231862342004387381256) (lf 3080313) (lf 3080313))) (node (node (lf 1187979) (lf 1080990361923141643) (lf 1187979) (lf 1187979)) (node (lf 4228259887) (lf 864790090541957172) (lf 4228259887) (lf 4228259887)) (node (lf 8781650092566125297862) (lf 1130496974085505032) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3326241) (lf 828759097855049740) (lf 3326241) (lf 3326241))) (node (node (lf 810733704834072708) (lf 6040387608) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101716973740181) (lf 100062672289846) (lf 101716973740181) (lf 101716973740181)) (node (lf 7181475939) (lf 1130512368456482842) (lf 7181475939) (lf 7181475939)) (node (lf 3424599) (lf 108861583835156) (lf 3424599) (lf 3424599))) (node (node (lf 1318945) (lf 819740902544556060) (lf 1318945) (lf 1318945)) (node (lf 8523341855) (lf 8855464081656258527296) (lf 8523341855) (lf 8523341855)) (node (lf 61030076833839) (lf 1130511271360757822) (lf 61030076833839) (lf 61030076833839)) (node (lf 9060319256) (lf 7453340374375221149722) (lf 9060319256) (lf 9060319256)))) (node (node (node (lf 13221666949) (lf 105562445135936) (lf 936856486981271620) (lf 13221666949)) (node (lf 12416589961) (lf 94563771940908) (lf 12416589961) (lf 12416589961)) (node (lf 1477224663142154248) (lf 126450951569494) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 3187075) (lf 7453340364479616499720) (lf 3187075) (lf 3187075))) (node (node (lf 3288473609) (lf 85766739034136) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 1026919677798481972) (lf 16040452263) (lf 16040452263)) (node (lf 5839151171) (lf 1130494775330652172) (lf 5839151171) (lf 5839151171)) (node (lf 3522861) (lf 108861046964236) (lf 3522861) (lf 3522861))) (node (node (lf 18143619768329) (lf 131948912263192) (lf 18143619768329) (lf 18143619768329)) (node (lf 11437512784544503578662) (lf 100064014581814) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 125909316706469) (lf 16845635616) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457383) (lf 828752501456273430) (lf 3457383) (lf 3457383))) (node (node (lf 2885984291) (lf 1080949679992668188) (lf 2885984291) (lf 2885984291)) (node (lf 141300197744825) (lf 8053686344) (lf 141300197744825) (lf 141300197744825)) (node (lf 62129856716849) (lf 1130534361910591562) (lf 62129856716849) (lf 62129856716849)) (node (lf 864776899690758172) (lf 7453367399271520305184) (lf 864776899690758172) (lf 864776899690758172)))) (node (node (node (lf 9731907717) (lf 9060401228) (lf 7674737351848366751806) (lf 9731907717)) (node (lf 783720904639398026) (lf 94566053756972) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388921925) (lf 126451891093594) (lf 44535388921925) (lf 44535388921925)) (node (lf 3227913) (lf 5682263784414951669772) (lf 3227913) (lf 3227913))) (node (node (lf 1204243) (lf 1080958476085461016) (lf 1204243) (lf 1204243)) (node (lf 132503030849709) (lf 8486529193584326639668) (lf 132503030849709) (lf 132503030849709)) (node (lf 6376087635) (lf 1130496974890811412) (lf 6376087635) (lf 6376087635)) (node (lf 3359035) (lf 6272586620770541846548) (lf 3359035) (lf 3359035))) (node (node (lf 15944730714125) (lf 131949851967512) (lf 15944730714125) (lf 15944730714125)) (node (lf 9076653868811560468630) (lf 105558217130048) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 131407143526567) (lf 1130511269750145062) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391859) (lf 7453367393773962166294) (lf 3391859) (lf 3391859))) (node (node (lf 55528357404707) (lf 85769960734748) (lf 55528357404707) (lf 55528357404707)) (node (lf 5033730115) (lf 125352379449416) (lf 5033730115) (lf 5033730115)) (node (lf 974947) (lf 828743704423596040) (lf 974947) (lf 974947)) (node (lf 810742500255236140) (lf 7231979450987862016036) (lf 810742500255236140) (lf 810742500255236140))))) (node (node (node (node (lf 1204359) (lf 98965106786356) (lf 1071957877793341482) (lf 1204359)) (node (lf 15369281669) (lf 1080949680932519964) (lf 15369281669) (lf 15369281669)) (node (lf 11953832472922519257092) (lf 7114276940) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8121147447) (lf 6272586614173472079880) (lf 8121147447) (lf 8121147447))) (node (node (lf 6346382602072256233604) (lf 126453166162010) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577741) (lf 819754093060210740) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 126452293894246) (lf 7449731143) (lf 7449731143)) (node (lf 3277079) (lf 6272613637970259607564) (lf 3277079) (lf 3277079))) (node (node (lf 29139004497941) (lf 100063611633688) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282405043) (lf 100061330079798) (lf 12282405043) (lf 12282405043)) (node (lf 105785658223678075989245982) (lf 1130517865746268182) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3342663) (lf 7453250299084138692628) (lf 3342663) (lf 3342663))) (node (node (lf 846763051944411276) (lf 8855247889082935050268) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564735) (lf 105560230510656) (lf 1564735) (lf 1564735)) (node (lf 131957302001836) (lf 1130514568956166192) (lf 131957302001836) (lf 131957302001836)) (node (lf 9059893259) (lf 6493992588950267789338) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 2483134469) (lf 100064886997046) (lf 12349472816) (lf 2483134469)) (node (lf 15503646887) (lf 8486322023603420708908) (lf 15503646887) (lf 15503646887)) (node (lf 127007486173379) (lf 131949449314380) (lf 127007486173379) (lf 127007486173379)) (node (lf 2105581) (lf 7231889363602151653384) (lf 2105581) (lf 2105581))) (node (node (lf 1433739) (lf 131948912394247) (lf 1433739) (lf 1433739)) (node (lf 7449468971) (lf 8855301945472603127860) (lf 7449468971) (lf 7449468971)) (node (lf 62127843434569) (lf 1130511267736879112) (lf 62127843434569) (lf 62127843434569)) (node (lf 3162407) (lf 891813890684928012) (lf 3162407) (lf 3162407))) (node (node (lf 30238650343447) (lf 8456306712) (lf 30238650343447) (lf 30238650343447)) (node (lf 103916265447573) (lf 100061598629942) (lf 103916265447573) (lf 103916265447573)) (node (lf 7181459523) (lf 16845586458) (lf 7181459523) (lf 7181459523)) (node (lf 3162463) (lf 8781559987581718446100) (lf 3162463) (lf 3162463))) (node (node (lf 87045020344130017658339344) (lf 864776896402423836) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12886466742) (lf 8855473088855513284672) (lf 12886466742) (lf 12886466742)) (node (lf 69826438291503) (lf 1130525565012131902) (lf 69826438291503) (lf 69826438291503)) (node (lf 9329000472) (lf 7453250305681208459296) (lf 9329000472) (lf 9329000472)))) (node (node (node (lf 188423) (lf 105560230330379) (lf 936857586492899398) (lf 188423)) (node (lf 101166211170440) (lf 94566053642284) (lf 101166211170440) (lf 101166211170440)) (node (lf 58829174317131) (lf 131948912394326) (lf 58829174317131) (lf 58829174317131)) (node (lf 3252619) (lf 107761266884616) (lf 3252619) (lf 3252619))) (node (node (lf 5436219409) (lf 1026906483658555416) (lf 5436219409) (lf 5436219409)) (node (lf 35737416622125) (lf 98964100186164) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728659) (lf 1130507969470382092) (lf 1728659) (lf 1728659)) (node (lf 3260721) (lf 130851279847436) (lf 3260721) (lf 3260721))) (node (node (lf 1269787) (lf 125351439925272) (lf 1269787) (lf 1269787)) (node (lf 105015777091735) (lf 1026920778652483638) (lf 105015777091735) (lf 105015777091735)) (node (lf 125909249589412) (lf 1130500274499485732) (lf 125909249589412) (lf 125909249589412)) (node (lf 3457387) (lf 8191120063133374562326) (lf 3457387) (lf 3457387))) (node (node (lf 11208532131) (lf 85767947386908) (lf 11208532131) (lf 11208532131)) (node (lf 106115557105825) (lf 126450683002952) (lf 106115557105825) (lf 106115557105825)) (node (lf 132507192107217) (lf 16846143582) (lf 132507192107217) (lf 132507192107217)) (node (lf 1026906483658555403) (lf 108862389141536) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 221195) (lf 7114162183) (lf 114361960628286) (lf 221195)) (node (lf 1417261) (lf 94565114265644) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 8456585306) (lf 42336231399437) (lf 42336231399437)) (node (lf 3195149) (lf 7453151215494289850380) (lf 3195149) (lf 3195149))) (node (node (lf 1812127763) (lf 864790088797028376) (lf 1812127763) (lf 1812127763)) (node (lf 12953460909) (lf 1080962874132480052) (lf 12953460909) (lf 12953460909)) (node (lf 6107521051) (lf 1130512368053829652) (lf 6107521051) (lf 6107521051)) (node (lf 3522875) (lf 7305604288900155785236) (lf 3522875) (lf 3522875))) (node (node (lf 2214830101) (lf 774704902915325980) (lf 2214830101) (lf 2214830101)) (node (lf 12953526453) (lf 1035933474257174592) (lf 12953526453) (lf 12953526453)) (node (lf 131407143297191) (lf 1130525563401519142) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408249) (lf 8191246163922941165590) (lf 3408249) (lf 3408249))) (node (node (lf 55528357404677) (lf 85769021243420) (lf 55528357404677) (lf 55528357404677)) (node (lf 6644359235) (lf 126452293746760) (lf 6644359235) (lf 6644359235)) (node (lf 1666396739890462770) (lf 8191020976244990836744) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 94567060389932) (lf 108862657576996) (lf 94567060389932) (lf 94567060389932)))))) (node (node (node (node (node (lf 286727) (lf 1035922481624170540) (lf 891813892429758502) (lf 286727)) (node (lf 11611185315) (lf 1026906484061798428) (lf 11611185315) (lf 11611185315)) (node (lf 15235326147) (lf 131949851967560) (lf 15235326147) (lf 15235326147)) (node (lf 2056419) (lf 828744803935240200) (lf 2056419) (lf 2056419))) (node (node (lf 1400971) (lf 9329115212) (lf 114362363281476) (lf 1400971)) (node (lf 1351106279510458404) (lf 1026915281094344748) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5167947789) (lf 1035953266674679908) (lf 5167947789) (lf 5167947789)) (node (lf 3211535) (lf 7453160222693544607756) (lf 3211535) (lf 3211535))) (node (node (lf 12013707411) (lf 1026919677798285336) (lf 12013707411) (lf 12013707411)) (node (lf 12953460881) (lf 864791188845625398) (lf 12953460881) (lf 12953460881)) (node (lf 630813) (lf 1130488178931875862) (lf 630813) (lf 630813)) (node (lf 3522881) (lf 6272613642368306118676) (lf 3522881) (lf 3522881))) (node (node (lf 103914654638235) (lf 8855211860285916020764) (lf 103914654638235) (lf 103914654638235)) (node (lf 172627486720042) (lf 105558888251456) (lf 172627486720042) (lf 172627486720042)) (node (lf 1108012517094375590) (lf 1130507971483648042) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3539321) (lf 8781559988681230073878) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1597579) (lf 98965375369268) (lf 7453367404769078444074) (lf 1597579)) (node (lf 1368103) (lf 810742496027377708) (lf 1368103) (lf 1368103)) (node (lf 47833655337027) (lf 125351439925324) (lf 47833655337027) (lf 47833655337027)) (node (lf 7986798647) (lf 7674539163777948139528) (lf 7986798647) (lf 7986798647))) (node (node (lf 253969) (lf 9329115226) (lf 253969) (lf 253969)) (node (lf 8707655931444491223180) (lf 819754095341912116) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040730831) (lf 1130480481410842632) (lf 16040730831) (lf 16040730831)) (node (lf 3195163) (lf 90169349013516) (lf 3195163) (lf 3195163))) (node (node (lf 99516339626131) (lf 1026926274868150296) (lf 99516339626131) (lf 99516339626131)) (node (lf 819754100241744018) (lf 1080963973643829302) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 2105553) (lf 1130493676758532122) (lf 2105553) (lf 2105553)) (node (lf 3195211) (lf 909828289731313684) (lf 3195211) (lf 3195211))) (node (node (lf 6375612447) (lf 819740899860201500) (lf 6375612447) (lf 6375612447)) (node (lf 35738356211759) (lf 1035933474257322048) (lf 35738356211759) (lf 35738356211759)) (node (lf 69826572574823) (lf 138001461477438) (lf 69826572574823) (lf 69826572574823)) (node (lf 94567060045848) (lf 7010528444612839030810) (lf 94567060045848) (lf 94567060045848)))) (node (node (node (lf 10000343173) (lf 100062672109579) (lf 882809992917844030) (lf 10000343173)) (node (lf 11208532105) (lf 864785691555921964) (lf 11208532105) (lf 11208532105)) (node (lf 1035941177349128326) (lf 131948912263254) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1720444884563640414) (lf 855785093397463048) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 927837190414745734) (lf 9329164394) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 11879702695) (lf 98962086887476) (lf 11879702695) (lf 11879702695)) (node (lf 12396716465226540220432) (lf 16845438984) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3162411) (lf 7231979437793722482700) (lf 3162411) (lf 3162411))) (node (node (lf 84023517438318590189256710) (lf 131948912148504) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 828761849185206420) (lf 100063611895862) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 15504007331) (lf 1130500274231050272) (lf 15504007331) (lf 15504007331)) (node (lf 3375461) (lf 828747003898052630) (lf 3375461) (lf 3375461))) (node (node (lf 106113677893777) (lf 864776898818342940) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738356162593) (lf 1080969472141819968) (lf 35738356162593) (lf 35738356162593)) (node (lf 132507192058031) (lf 1130517868967493702) (lf 132507192058031) (lf 132507192058031)) (node (lf 8053260299) (lf 909828290536620064) (lf 8053260299) (lf 8053260299)))) (node (node (node (lf 1368199) (lf 9060319304) (lf 13960151120) (lf 1368199)) (node (lf 3154485291) (lf 94565114150956) (lf 3154485291) (lf 3154485291)) (node (lf 99739700883462732043010058) (lf 8456699990) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3449251) (lf 8191264170624869285896) (lf 3449251) (lf 3449251))) (node (node (lf 10805715081) (lf 85770362912792) (lf 10805715081) (lf 10805715081)) (node (lf 62126769446929) (lf 98964100268084) (lf 62126769446929) (lf 62126769446929)) (node (lf 52232641470487) (lf 16845471756) (lf 52232641470487) (lf 52232641470487)) (node (lf 3473717) (lf 7010438369321756573716) (lf 3473717) (lf 3473717))) (node (node (lf 10470252682) (lf 1080990361923141656) (lf 10470252682) (lf 10470252682)) (node (lf 135802505322663) (lf 1035927978309894198) (lf 135802505322663) (lf 135802505322663)) (node (lf 65428391780391) (lf 1130525563267301412) (lf 65428391780391) (lf 65428391780391)) (node (lf 3375473) (lf 909828289865531414) (lf 3375473) (lf 3375473))) (node (node (lf 12013854883) (lf 85769960652828) (lf 12013854883) (lf 12013854883)) (node (lf 9445602264933595545776) (lf 125351037190216) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 141303419117745) (lf 5903588682303826657288) (lf 141303419117745) (lf 141303419117745)) (node (lf 1080949679992307719) (lf 114359947362336) (lf 1080949679992307719) (lf 1080949679992307719))))) (node (node (node (node (lf 548899) (lf 94566456066059) (lf 12349390886) (lf 548899)) (node (lf 125905692565667) (lf 1035913683316555804) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161633475) (lf 126450683002956) (lf 14161633475) (lf 14161633475)) (node (lf 1859763) (lf 7453160220494521352200) (lf 1859763) (lf 1859763))) (node (node (lf 42334217805837) (lf 131948912230407) (lf 114362497499206) (lf 42334217805837)) (node (lf 97318390292645) (lf 1035922480751755308) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465223) (lf 1080989263351119972) (lf 5436465223) (lf 5436465223)) (node (lf 3326223) (lf 6051225687487578062860) (lf 3326223) (lf 3326223))) (node (node (lf 14161207443) (lf 98964502642712) (lf 14161207443) (lf 14161207443)) (node (lf 8855301943827497320592) (lf 8412580088802280210486) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 69825364451415) (lf 1130496975025029142) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178821) (lf 7453205263087864905748) (lf 3178821) (lf 3178821))) (node (node (lf 88521223348365) (lf 7084360458003596869660) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953559221) (lf 105560230428736) (lf 12953559221) (lf 12953559221)) (node (lf 1630363545429098570) (lf 1130517867088445482) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3359103) (lf 6051252716781923729434) (lf 3359103) (lf 3359103)))) (node (node (node (lf 7158066364012550996100) (lf 98965375500340) (lf 8191264189316566958122) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 810742498980167724) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687899719) (lf 126450951569484) (lf 56630687899719) (lf 56630687899719)) (node (lf 25233924214) (lf 7453205256490795139080) (lf 25233924214) (lf 25233924214))) (node (node (lf 385055) (lf 125351439925259) (lf 385055) (lf 385055)) (node (lf 1433647) (lf 864790089333997620) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 1130491476527284232) (lf 14966972615) (lf 14966972615)) (node (lf 3211553) (lf 7231889365801174908940) (lf 3211553) (lf 3211553))) (node (node (lf 10537312389) (lf 105561169854488) (lf 10537312389) (lf 10537312389)) (node (lf 169328347856916) (lf 100061598548022) (lf 169328347856916) (lf 169328347856916)) (node (lf 140752388227232) (lf 138001058578458) (lf 140752388227232) (lf 140752388227232)) (node (lf 3211601) (lf 104463537258516) (lf 3211601) (lf 3211601))) (node (node (lf 4228112407) (lf 819740901202378780) (lf 4228112407) (lf 4228112407)) (node (lf 4228309023) (lf 105561572720704) (lf 4228309023) (lf 4228309023)) (node (lf 69826572574767) (lf 138003608961118) (lf 69826572574767) (lf 69826572574767)) (node (lf 100064618266648) (lf 891813891624452122) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 11074117765) (lf 105562445021248) (lf 12752191550) (lf 11074117765)) (node (lf 12416589989) (lf 8855301941074556616748) (lf 12416589989) (lf 12416589989)) (node (lf 44535120437257) (lf 125351439925334) (lf 44535120437257) (lf 44535120437257)) (node (lf 17248952513) (lf 1071957875511640072) (lf 17248952513) (lf 17248952513))) (node (node (lf 3288473613) (lf 774704900767711256) (lf 3288473613) (lf 3288473613)) (node (lf 12819226795) (lf 98964502806580) (lf 12819226795) (lf 12819226795)) (node (lf 131955422773392) (lf 1130488178260787212) (lf 131955422773392) (lf 131955422773392)) (node (lf 3309867) (lf 107761535320076) (lf 3309867) (lf 3309867))) (node (node (lf 12215050374) (lf 8053768216) (lf 12215050374) (lf 12215050374)) (node (lf 30239992635415) (lf 100062672404534) (lf 30239992635415) (lf 30239992635415)) (node (lf 195719848542244) (lf 1130514567882424352) (lf 195719848542244) (lf 195719848542244)) (node (lf 3539301) (lf 7231844335302459260950) (lf 3539301) (lf 3539301))) (node (node (lf 105563922071696) (lf 1026906483658915868) (lf 105563922071696) (lf 105563922071696)) (node (lf 106115691421873) (lf 125351037075528) (lf 106115691421873) (lf 106115691421873)) (node (lf 1080995317645164718) (lf 1130517869235929162) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 774704907143184412) (lf 1071957877122252832) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 79791760533807327459983364) (lf 7114129419) (lf 7453367415764194721854) (lf 79791760533807327459983364)) (node (lf 7181000739) (lf 1035922479141011500) (lf 7181000739) (lf 7181000739)) (node (lf 13826089098) (lf 125352782102618) (lf 13826089098) (lf 13826089098)) (node (lf 3383707) (lf 122054918258696) (lf 3383707) (lf 3383707))) (node (node (lf 14027071633) (lf 1026915279751708696) (lf 14027071633) (lf 14027071633)) (node (lf 11216124835161333678096) (lf 1080962874132348980) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12618104422856248672278) (lf 1130491477332590612) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3424567) (lf 8191029990041315360788) (lf 3424567) (lf 3424567))) (node (node (lf 18143888236565) (lf 8053932056) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076653869361651925142) (lf 1080963974181027894) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 13208400242012121219110) (lf 1130500274633703462) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3482023) (lf 1071957876451164182) (lf 3482023) (lf 3482023))) (node (node (lf 8338730055520019054755) (lf 1035913683047989276) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9445602263833815416992) (lf 8053801032) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9445818464107209818288) (lf 5534689829625983565832) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 85771236081692) (lf 96768029491236) (lf 85771236081692) (lf 85771236081692))))) (node (node (node (node (lf 1204357) (lf 819754097556504628) (lf 96768432144426) (lf 1204357)) (node (lf 15369347237) (lf 85769960898588) (lf 15369347237) (lf 15369347237)) (node (lf 55530236715075) (lf 8456421452) (lf 55530236715075) (lf 55530236715075)) (node (lf 8523817079) (lf 8781325793804024987656) (lf 8523817079) (lf 8523817079))) (node (node (lf 81000834017453136398098442) (lf 9060728918) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130303739125925) (lf 1080958477025542188) (lf 130303739125925) (lf 130303739125925)) (node (lf 6375989323) (lf 126452293779558) (lf 6375989323) (lf 6375989323)) (node (lf 3277077) (lf 828747003226963980) (lf 3277077) (lf 3277077))) (node (node (lf 1220629) (lf 1035927976698888216) (lf 1220629) (lf 1220629)) (node (lf 3557187603) (lf 864791192066850870) (lf 3557187603) (lf 3557187603)) (node (lf 12913148743045081579550) (lf 1130511268676403222) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3227975) (lf 6272640663966070390804) (lf 3227975) (lf 3227975))) (node (node (lf 720662262378037388) (lf 810733700873879580) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12685058205) (lf 105559156768832) (lf 12685058205) (lf 12685058205)) (node (lf 16175177957) (lf 138001058758704) (lf 16175177957) (lf 16175177957)) (node (lf 3473791) (lf 7010483408616565243930) (lf 3473791) (lf 3473791)))) (node (node (node (lf 2483101701) (lf 100064618414134) (lf 855785096081817648) (lf 2483101701)) (node (lf 15503515811) (lf 819749695282135084) (lf 15503515811) (lf 15503515811)) (node (lf 98531217785703672605851654) (lf 131948912394316) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2105595) (lf 7453223270889304653832) (lf 2105595) (lf 2105595))) (node (node (lf 1187975) (lf 126451891093515) (lf 1187975) (lf 1187975)) (node (lf 7449485359) (lf 8412580087702768582708) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 1130500272620437512) (lf 1712209) (lf 1712209)) (node (lf 3178789) (lf 96766418878476) (lf 3178789) (lf 3178789))) (node (node (lf 1237015) (lf 125351037042712) (lf 1237015) (lf 1237015)) (node (lf 103915996995749) (lf 1080963973643862070) (lf 103915996995749) (lf 103915996995749)) (node (lf 6778806339) (lf 1130514567479771162) (lf 6778806339) (lf 6778806339)) (node (lf 3490135) (lf 7674755343157132083220) (lf 3490135) (lf 3490135))) (node (node (lf 35736342749209) (lf 864776895194464284) (lf 35736342749209) (lf 35736342749209)) (node (lf 69823216672815) (lf 1026926276210622528) (lf 69823216672815) (lf 69823216672815)) (node (lf 69826438324303) (lf 1130512370872401982) (lf 69826438324303) (lf 69826438324303)) (node (lf 9060401176) (lf 7674755346455666966554) (lf 9060401176) (lf 9060401176)))) (node (node (node (lf 13221798021) (lf 1026926274868150283) (lf 999906881764573252) (lf 13221798021)) (node (lf 828759099600830600) (lf 1026915279751938092) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1477224663142137864) (lf 1080990361923141718) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 3195139) (lf 7674701293364533772296) (lf 3195139) (lf 3195139))) (node (node (lf 5435957257) (lf 85767007469592) (lf 5435957257) (lf 5435957257)) (node (lf 16040583343) (lf 1035926877187440692) (lf 16040583343) (lf 16040583343)) (node (lf 5839151123) (lf 1130496974353940492) (lf 5839151123) (lf 5839151123)) (node (lf 3178801) (lf 7674755338759085572108) (lf 3178801) (lf 3178801))) (node (node (lf 18143619751945) (lf 8053800984) (lf 18143619751945) (lf 18143619751945)) (node (lf 11437512784544503578646) (lf 8486529194683838267446) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 130307497435301) (lf 1130534359092019232) (lf 130307497435301) (lf 130307497435301)) (node (lf 3539303) (lf 7453223278585886048278) (lf 3539303) (lf 3539303))) (node (node (lf 3422855203) (lf 85769960620060) (lf 3422855203) (lf 3422855203)) (node (lf 106115691323553) (lf 8456339528) (lf 106115691323553) (lf 106115691323553)) (node (lf 202317723713616) (lf 1130525566220091472) (lf 202317723713616) (lf 202317723713616)) (node (lf 85771235721244) (lf 107762877497376) (lf 85771235721244) (lf 85771235721244)))) (node (node (node (lf 79174032212100) (lf 9328869452) (lf 108864402407486) (lf 79174032212100)) (node (lf 95669055742090) (lf 94566456410156) (lf 95669055742090) (lf 95669055742090)) (node (lf 5436448843) (lf 126452293746778) (lf 5436448843) (lf 5436448843)) (node (lf 3260681) (lf 6272559594774731063308) (lf 3260681) (lf 3260681))) (node (node (lf 1543675923) (lf 94566053412888) (lf 1543675923) (lf 1543675923)) (node (lf 12953460911) (lf 1035926877456089140) (lf 12953460911) (lf 12953460911)) (node (lf 6376087627) (lf 1130500273425743892) (lf 6376087627) (lf 6376087627)) (node (lf 3391803) (lf 6493947549655459119124) (lf 3391803) (lf 3391803))) (node (node (lf 1946378261) (lf 8456699928) (lf 1946378261) (lf 1946378261)) (node (lf 106115288719541) (lf 105558888218688) (lf 106115288719541) (lf 106115288719541)) (node (lf 127008828350631) (lf 1130512369261789222) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539315) (lf 7674728322658879438870) (lf 3539315) (lf 3539315))) (node (node (lf 55528894275619) (lf 85770363387932) (lf 55528894275619) (lf 55528894275619)) (node (lf 5570601027) (lf 125352782102600) (lf 5570601027) (lf 5570601027)) (node (lf 811091) (lf 7305577260705321746440) (lf 811091) (lf 811091)) (node (lf 819749693805658123) (lf 7453340379872779288612) (lf 819749693805658123) (lf 819749693805658123))))) (node (node (node (node (lf 1335431) (lf 98961147199495) (lf 7231979454286396899370) (lf 1335431)) (node (lf 99517413499013) (lf 85770363666460) (lf 99517413499013) (lf 99517413499013)) (node (lf 15369543875) (lf 131948912263244) (lf 15369543875) (lf 15369543875)) (node (lf 8523800679) (lf 828747002958528520) (lf 8523800679) (lf 8523800679))) (node (node (lf 702640716170477700) (lf 7114276871) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 103915460010125) (lf 819754093328646196) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449862223) (lf 131949449314410) (lf 7449862223) (lf 7449862223)) (node (lf 3293463) (lf 828750301761896460) (lf 3293463) (lf 3293463))) (node (node (lf 29138736029701) (lf 100064014286872) (lf 29138736029701) (lf 29138736029701)) (node (lf 12148170915) (lf 100061598515254) (lf 12148170915) (lf 12148170915)) (node (lf 1827022) (lf 1130525562327777302) (lf 1827022) (lf 1827022)) (node (lf 3408201) (lf 7674611227969055965204) (lf 3408201) (lf 3408201))) (node (node (lf 846764701413179532) (lf 810733703289798684) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 4362592311) (lf 1080969471202082880) (lf 4362592311) (lf 4362592311)) (node (lf 1957999) (lf 1130517867491098672) (lf 1957999) (lf 1957999)) (node (lf 100064618266635) (lf 7453223280784909303834) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 4630618117) (lf 1026920777309929483) (lf 1071957878195994672) (lf 4630618117)) (node (lf 127005875364007) (lf 819749697295401004) (lf 127005875364007) (lf 127005875364007)) (node (lf 113263053914246) (lf 131949851967564) (lf 113263053914246) (lf 113263053914246)) (node (lf 2105533) (lf 7453250292487068925960) (lf 2105533) (lf 2105533))) (node (node (lf 1695883) (lf 131948912394251) (lf 1695883) (lf 1695883)) (node (lf 4228243495) (lf 864790092555223092) (lf 4228243495) (lf 4228243495)) (node (lf 62127843418185) (lf 1130512367248523272) (lf 62127843418185) (lf 62127843418185)) (node (lf 3211559) (lf 909828289194442764) (lf 3211559) (lf 3211559))) (node (node (lf 47830836387863) (lf 6040420376) (lf 47830836387863) (lf 47830836387863)) (node (lf 101716973625493) (lf 1026920777310191670) (lf 101716973625493) (lf 101716973625493)) (node (lf 15504023779) (lf 1130534358689366042) (lf 15504023779) (lf 15504023779)) (node (lf 3211615) (lf 114359142055956) (lf 3211615) (lf 3211615))) (node (node (lf 10625473221738958618640) (lf 8412580074508629049372) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12886466734) (lf 1035933475465379904) (lf 12886466734) (lf 12886466734)) (node (lf 110620845065368920025317422) (lf 16845881406) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 131950455947288) (lf 96767761055776) (lf 131950455947288) (lf 131950455947288)))) (node (node (node (lf 319495) (lf 105562445267008) (lf 999907981276201030) (lf 319495)) (node (lf 101166882275464) (lf 94566456295468) (lf 101166882275464) (lf 101166882275464)) (node (lf 58829040083011) (lf 8053932118) (lf 58829040083011) (lf 58829040083011)) (node (lf 3260675) (lf 7453376393276635529224) (lf 3260675) (lf 3260675))) (node (node (lf 9731940489) (lf 1035913683047514136) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446959) (lf 98964502839348) (lf 62126769446959) (lf 62126769446959)) (node (lf 1728709) (lf 1130512367516958732) (lf 1728709) (lf 1728709)) (node (lf 3309873) (lf 5682272796012252938260) (lf 3309873) (lf 3309873))) (node (node (lf 6107144219) (lf 1080989262411497496) (lf 6107144219) (lf 6107144219)) (node (lf 101717107859607) (lf 1026920779055136822) (lf 101717107859607) (lf 101717107859607)) (node (lf 1062975421309026468) (lf 138001058660388) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3539307) (lf 96767089967126) (lf 3539307) (lf 3539307))) (node (node (lf 11476967587) (lf 1026906483658948636) (lf 11476967587) (lf 11476967587)) (node (lf 106115288670369) (lf 7114244168) (lf 106115288670369) (lf 106115288670369)) (node (lf 132507192107185) (lf 1130534363252768862) (lf 132507192107185) (lf 132507192107185)) (node (lf 1035913683047514123) (lf 7674755349754201849888) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 352267) (lf 7114162187) (lf 122058542137406) (lf 352267)) (node (lf 26941055131685) (lf 1080958476085837868) (lf 26941055131685) (lf 26941055131685)) (node (lf 5167996941) (lf 131949449314394) (lf 5167996941) (lf 5167996941)) (node (lf 3244301) (lf 81373255860236) (lf 3244301) (lf 3244301))) (node (node (lf 3422740499) (lf 98960878764056) (lf 3422740499) (lf 3422740499)) (node (lf 11879686289) (lf 98964100431924) (lf 11879686289) (lf 11879686289)) (node (lf 52232909905947) (lf 1130514567077117972) (lf 52232909905947) (lf 52232909905947)) (node (lf 3350935) (lf 7453178241490100633620) (lf 3350935) (lf 3350935))) (node (node (lf 2214830093) (lf 774704903586414620) (lf 2214830093) (lf 2214830093)) (node (lf 105565532897460) (lf 105560230395968) (lf 105565532897460) (lf 105565532897460)) (node (lf 135805189808295) (lf 16845684774) (lf 135805189808295) (lf 135805189808295)) (node (lf 3424633) (lf 108861718052886) (lf 3424633) (lf 3424633))) (node (node (lf 55528894275589) (lf 1080949679992815644) (lf 55528894275589) (lf 55528894275589)) (node (lf 97322144410151951708749891) (lf 131948912394312) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 2056439) (lf 81372987424776) (lf 2056439) (lf 2056439)) (node (lf 94567328825388) (lf 7674755351953225105444) (lf 94567328825388) (lf 94567328825388)))))))
set_option maxRecDepth 524288 in
private def p33711 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36128f1d12d077e0f0c1e2834d05de1b5c32a86850d7a02cc11891e2a3db0a5413b51e98d8a1d0c38d51e180fe47942ff86070b160adc31c86370bde47848f491d90d7a1b0432a865d0dae1a248f585d51b8e34e46eb849d035a02ca8f5cc9304d60baa8f4c07f056e35ec6948d7d092617540d68c9323cf02cc135868d0dbe0baa8f2c05f00c235da8f0c07f056e478424985d5192631cc13582eb0dae195434286bd016647648f1c1611a5147866bd8dc723b2127436286630e3610dc1fc8dcf23bf12ac28f51dd845e476e0e8827aa3b3076411751d784fa02828eac08308dd474e31d86370c1617fc1b883ef07794746014827aa39f017c116912f03a2360c167827aa39b45cc6a351c9893212748c4cd9d0952366a896c085225920466f082d3231245ac8e48811077e0f0c1bd8365047a365c31b863b07de0f1405382bd00fe019c66d8281100e0ba436b86d90caa1964363867d239a149407791b1018e455c0c184a102da0244001803b04e2163467f51cd8c7218dc2f79117238f17546ec5117951a471c54848119bc247248c4916b226a0b4c033911722a20efc1e18365047a365c66d83c50502001c2458807039a031a403c811101216c440351c78b622a5a88bc2d30c7618dc88b82d3238d001e03f8281019e001a8e5c4a91b9147268c4916b226a0b4c6c291c786b60f0a8e2c0f501fa445469551c39a6a12a469b51c181fa46ca8dfc06d00020512176c2ed016546ae8d58493198546f62c68daaa3371e2c36c5189a33609148c451b3a36602ca8ddc7790d352ef65e38bc10b622ef28dcc6390c6e17aa8dbc69b236b1de434451b38d16467e8698144a3130b4c8c4919b0106461c0338de10c7618dc1df83c3018e0f141f7836522e6468c13e919ea3570adc8d28cc301661754176c68d05da1b7e33186dea33f18e431b91ab233a467c8d88525095617bc69e81a91a3a346c2ea858d02c231e28d8d1af1a7606c468351af835206b468f51aba356365a8d6c005086d46ae8d3848b000e03541238cc6800f0adc174912b0dae001c02e80610caa343c68c86c7095209c48d4c58d1a35469e03e807f1a55469606e80d51985468e02791a1810602828cdc2d30106461c0338de10c7618e431b82a5077e0f0c1e2835b06ca46241f780c722e6466c6c28d131b2e34bc15e81a900fa122c041805d225603548a08cb8a33f34b40d48d10a33b34ac0d48d0ea337365c8ccd1991abd447e041818f223d466613f8d84a32f1e2434c519580ba453a8c9c05d006e034c0aa919180da463e0599125a24a19c28c6c4e90291462e3b186a8a31318ec31b80e1222d461e0f2827aa30b0f441ad83bca3070d341e29170a3034364174517f85fa0efa8bec2b300be02cc8958689078a19741de86c1069a08b28bdd12f078a45e61a683bca2ef020c04f5175835205128b9c18522ad45c617490d9045945be3c486bca2db1e2c353516b8c7618e415482ad010e0b3c8b35169855a459e0ef827aa2cb1e2438951638f161a1a8b0c2c907ae0efa8afc26b0fc945761df80c7078a122c8adc1bd22b302cc89286aca2af02140b3515587860b241f751198c1617fc032806706e244628a9c6550ce201b28a8c3d3077d453e05986850caa1ab40df514d845a452e34e87630d8545260a2806d228f1a643c48670a28b1abc8a1c78b0d25433e02290cea26b021c89a5141808a028289fc69f03b208b489ec6630d8944ee0e5852ea2731e4c3acc78d0eb144de36280b30cc61a3289ac2cf04ed44ce1ae913187a60ef2056c0af015a44be0ec822ca25b042c0b5512b85d244a605991278dae44963c48684a247037417486d70caa1a14059848d091e446a890c4030ab1447e026809ca23b126c24b911b9b9a12a46ea511981820f0a3b6c0b9078519a6334876ca22f0fbc1df5115810a05aa853c617214d444e16b83bea1df18e431b83b9061217ac2f986f3894e1742336c66d0de507a687786f483cf079c0f48612a2231094298858aa21f43e4886c66f0f1d442e30c862ea213185c32550eba1d61bd2883c633065e44163be86e38f1a1b8a333c77f0cce1c141e447338e6619be337877b0c65440e312842f09d9440618e8344a1ff045c19750fd8c2e18ca0f1c1e3005d43ee3378700a1f3188c32550f78cde1c041e550f587960d5c38086eb8f221baa879c5fb06ad43c63c790ef8f221b82876c313065d1a8e0a083568cd719ac35150eb8f221dea874c64107d51b963c88732861b1e0437242fb861a0bec06350e7828213ba139c2cf04e5439617381bb0799438e1668274a1c3191c2eb878f0f221d9a86fc1df052609ca254c0890952102423950dd86fa436e1c78342a1b31af486bc7890dad43561c88642a1a71d8c34e50d1817e030c01741e383c2078c30950cf80c603bc03b50cd81ce073a865c5e90be60b2c864c4b3018d431e24684c6a18b039c861c06300ed430629290ba8e7b1e2439e50bf81da0c3a85ec52d0c8542ee6608501198942e610d856088db0224201846ca16f128c85ac06908021102859c06301d601da236c4a108d942c61cc8642a15f0e4c32150ad85a209da855c6310a9e42a63be87498f1a1d22853c6310c921dec852c7910f1d428e30d8632a1431874319509f89b61374017509d85c6176a84dc319073e0e1a84cc1e5059a090284bc42f08a1) (ReplayFast.packedGroup 6 0x489601a806ca447072c8ab4a118c1617fc8a88371078509be4088a1104dd48866bc85691b8909be137921ca43f1e2c33e5129a2520baa90ec8111afd14468ea85ee84df09bc288921d0952374a90ecde1243715a46e5521780be31e490b81610caa02cc36b868905de19741e286c1077a48661a6912e930734a469b8569095234d2288d12d0a2234f245ec083130514466f085110b1a09bc27e88bca42f1a140b080b2917b18e431b88bca42b42943a352019b8e201c6eb48bd98fa169c2f58c788a2344b48d3826f1bc2368c15b88111ada34ac02f85691b1612a440388bd1b1a364424c81ad0a0202cc34286870d12195432c865d0dae1a9c39386c10a224804116834d077a0f1417792098b4e168463e520184fa15a46c584a91b1a126431c86370016003c0e9816508d6119c6ad816d0b4216c40478c81115a335c2f780e5236b013c04e451180be126415b80b30d0e196439386850caa1b5c8be82eb001e1684235426fa25a37846d182b7102209bc25488070a2228446b68d911a56363424f8081117a017c4038d91035a46d4059912b0d120f1432e83bd0d820d3411848bd80ca032406a80cf196a22f466b51b5900e364428081ad0102017c896827d236a02cc06480d5019e32d466b9209241546d613e808100be1a1c34486590cba1a9c39386c1046208bc1a6800b001e1db41e1816508ce02f40b6808f0146335a508c087059e09dc13d83c3040e0d7412c451184de201c8968de11b460adc4088511142216348fc8d29236a35f28fcc07f00be07648ec827123ef1afc8f1c78b0d9146d66f088111b4609bc2888a110b1a181c2ff85010b0631c2508c07f100e12a489680651a6e35e46e881ad03b2127c8be80c901aa033c6608ce1117b011403b451180fe201c254912d056e09f413f8281117a175417182e50a2234dc6bc8dd1035a017c8ec849f226d227e8da86c08a2316348f1851100be284444f4511893216348f1807f23f2144432e86c123b235fa8f5c1cb07dd144604186890ec202cc2e181ad034e14446938d391a4a2ea402780e5039602728f1cce51ace375c860c083009e260e07280a0917b201c89682b7130612642c685bf0ec2197436088bd1afa362602f91d8917b18e431b85eb117a31e48ec8a118a0234a24c1c80709520adc6bc8dd100be476424f86c10cba1d8413585be900f12bc28f426fa25a37846d182b7102218e431b86070bfe162c6c48807010609bc13e827f1422260c2f780e523aa43042c68a7b1ac5430690191e518e216fc3b0865d0d82476469484fd1af1284613f827d00fe479415b85d505ca09ac64b8c71142216b407290c10166058469e50c181064794344865d0d8247646ac8a7b809e0282508c07f23ca35ec6e38d3923b2127490086c0930709ac649426f900e362403f881123ca17fc303858b225a37846d182b70c7218dc1378d2903b2476435e86bf0caa196436b86c904e2163469b91d50bde34e406e85d523d509be31c8d8904de201c03f881123ca17fc303858b1bc2368c31b8a7b0bde260c86091c7142147862d18c769423020c89682b71422324c6398c9b013248242db91a508de03148f150c180fe373c9018d7901ba17540ec917d02c231ca53dcd89100e20442ff86070b1637848ea8dd31307163427e8c7084df201c6c4807f102217fc303858b225a368c6f086390c6e29ec5458a8f23fe09bc2c685b70bde03948ea8d791a6e05840af917d1306036406a92092182353a403cd8900fe20448f285ff0c0e162c8968de11b460adc31d916b23c2066c90992150502033c8fb80c5100d485603f8cd5199e33448ec80d9034244da403c80714f62a2c4c1858d02be11bc69b52138916480c906c08908dd47866d191e101ba033c2948ce2a3c3478405c81cd077d47868b58d89102217fc303858b225a368c6f086390c6e14a42f791e123fe0a0466f8ccf19c617542268a112412329a8ffca8b151e168c88b51f980fe33546678ce523fe47628fbc2b714f62a2c54785a323c5362640891e50bfe181c2c5912d1bc2368c15b920d23ee35b46c58cb5093a03548fc8cd70066481c226844b1b1e36242368d8d0a52335c69591a70c76066c6a281712426283c23089faa42706840b880b30126483e34287890cf547e6907920d102247dc65a8d8b010647e4226844b1b1e3624072921180a20282907d20d102247dc65a8d8b225a18ec31c916b054a020c8fc804f089a112c6c78d8901ca027c2718529033147de04382cf04ee47dc8b5520d80ca364c04382cf04ee09ec8b5801901be01da905c083008a0272508cc7302be2842904c06500ee18ec02280470339481e01991ad00e208bc338800f0caa1c4c21b52058112128423751d589424752901c499093a3712900c65d02c247ea332c71d0166199434751ad8d7a1b1432a86630ce21c6c8d651f9902247dc04191e50bfe181c2c5912d1bc2368c15b8d6d1b1632d424e80d523f2039490080c523aa36341fc84370e261c6c32a86630ce21b140388003045d48068968d2b234e01941e180c7069a12941188d9123ff1b040d691fd8cba47ee34480b2a3f318e431b85ef23e947de04182cf04ee0f0c14a835d04ad47d68d282b7234e34ac6c58d8f196a12742ea8c7302c247ce05986850d12195432e86710e2e46b68d68070a3e31de438b51ef859e)) (q (ReplayFast.packedGroup 6 0x156c5dd861724a22eca929c60b0c0e17fc31c8b6d06de0dd41bc8245047a328c580855b192e1864646925183f614cc855520b8c76182c1c4838b06360c6418a8267030a2db45808379068a48946988afd24a11a6692383ee830b494c0c28af7195a34bc12a82531a5a09fc693418584fa34c465d912d1a2a496466e80df241606240c28cfb1a9605448968d1501be482c0c28d4b0346062467d805d028a1a6434e87890ec61a443619257225e01046b982471ac1496614182811ac209446cc5253a4a634c4042912d1a2a496c6a5816b22e6041466e8cfb0196054c92c525ba25a3454069815524b3495402d806d0ce219cc3c4878b0d7a1a4c8978d7324ae337414182811ac2090c6cc5257810a062467d812102da059a0c4c085031149560428033006a337467d8189820a06240b4525395fa2bdc928c3bf1a5e493e1bd837d154d2bde57e91c515ee0efa57ec2d70592001a57bd12d244a18ec30585ff1b460c2417b83d107860d141b8823d15fa172c57b924d8b4e3782925c65907dd4716896860b0bfe0b6c00382d70cb20f0c1df91c506e1492618c83b10711491e070911e999705540a98cef22e6332a3c7c7910f1e4422922c6930f1619ca337c315071219bc37a52439a56163469b5241a17632b253aca810a1e29d291bc5f30b99487690e923705b6001c16b91190c7618dc1df83ef04be0964073804900ed48fe30385ff247b161c2e8523b894e031a91cc2b1056635b291bc2db000e0b5c88983c3238b08f4877d0ef0b95463602e8d911b1647140d8918ca46b126c8945233a41a3712172c49b092e0b92918c35d078548ae06f920aa44b041488a4cf199e2054468551ff80ca47fa911c5cb0ba2174c24582eca43b485c16b8658a42f0b6c00352139a9e068c68d51ff86ba052a8fec3d3219935a618a8d68a3df488c68381a11a11467e6a281a1034634ac8968d0e8b77467c02f868b0d8602cc2dd8232a3a709c405991630d91345e3c486c699a7345c6698cd6a38f36342548d8aa2fb021c167827704f609f40e8917ca34b017c89782310ad2362a8cec89f225d45ee3bc86c0a2d7343c67a8cb52283054c0a2511781aa033c6534d17850a0a046ad4c9b8d622ef63bc8674916b33042548cbe9167017c91246638b1a35e232ec499093a0b966bc84a91aed09be02e80b3236e05220b0c4e90a3e35f2003d21d04de37846d182b71022182c2ff805f02c244641b891d3077a1db450880bd018a0b3c17284a908e6006c01583f1080644540038d191a2e343c24e856923b21b14331871b086e112c03b8caa800f469c25483c500be0adc6c28da91a5e076424e8569035208bc00386c119b619748ea86891b5a159e06e80b285cb05841728daa82c3159c1728de11b46204431c86370c0e17fc5de85eb0b06374c12981f100be0adc1ce84a90b7e486c45991ff22d6084c8ea91c7193622d46398af90b6e44a418a81611ad30cb40f4838899271e4437a48b3916609ac6c94bbd8ace0b946d188111bc218e431b86070bfe17ac2c18d690c72096c31d8dd311660a945de85a11b2609fc8ff4bbd8112445c13f828519ae037c8a048b3859e196686783be8b7f035406791a523aa329a2b3c26f1a4220446bf88110bfe181c6f08da305ca159c1de834d04de16fc02e8dd30952162c03f82b703b244bc35f86590d9209c431c86370bd62ef41718dcb0ad2324a2dfd1ef0b7e45ec6c645bf80ba0ef41a68de1056e181c2ff80890952162c1df80c5059e11cc6b68d8b005612742b49115177622cc118919d0d821974344876101660b9c2df51ef9a1e45ee16783be8acf09bc408856723de45ec68751ef8ace0b941378da31022378430385ff242612a42c591ef22f635b28f7c60b0bfe47f41b891ef078547f6254808900ba0adc1bd83d30786031416784731b16351401583f1093a15a406c81a3222a2d844b2814108761c5c8d391fca42736348bdc2cf1422474c867c37b0785159e17285671b562044137856723a62844673c0c52419159e03f82e504de368c4088de107a635fc6908d550346374c06c85670952484a32ac0d901aa32ba172cda3219e195406c82e507a63552172c655243a48ac0ec8de10b1a017c0408da3056e18e431b83bd069a44bc35f86590d9209c417082e50bd62f0232acde12456163490b90cf243a12640408da3056e159c0d181a90caa0a046aa8ce722e634f25decbbb177a169c5e2465583b2017c13886c70d92195432c86d70d7e45ec174456783b2017c15b917d016609fc34286890caa197436b86c123b244bc2b3834d069e0ef41e2837d05de169c5808ca3245f0cb4916d1050c6148ae91591351b2548ae6c9916b010609f490b921d1bc21264040826f1b462044167827b142200a40e89115244645f406c8d54a447068c0d48d24a42f09bc690519b8d92466c17550cf84de344c408826f23a617fc3058371077a433c0d492231a5d433e408826f23a6284416780bd0bfe182c1b883bd078a1db490e8de1093202046d182b71b0a001c66d91731a5e03f490b85251b5e140491580d5219e32e2915c1d900be45f4059827d04fe1a1c6af8659009e1a9c04e816d02c9485e6f0881104de474c50882cf1b0a163490e84990102368c15b86390c6e17bc6d680dd0baa485a669c27f19a548a602390c4a44f2db45b485a716c1) (ReplayFast.packedGroup 6 0x44da8e1c4970936470a893d12705dd4b0624b849b1b7212a46db52bf860209da95ed2bd05820b0c6b952bd9b020afc6e051cba396374295dc3c7175d4ae62c18444a56f15a48ec5137a26e08ba94ac499093a4a5295ac58d1b0d4ace09884e48eeb1e343ba85fca52f0e7c94b52b1961a0ec45d74d759aea138c67952ab80b64aaa957cbbd0db54ab602d8072a55700dc03652a982aa034c1599148a54f158c2e852a59b2a0a3c6b552a38c6e01fc03d808119ae36348ea852ea543016c8c8529f85760ac46cc515380b6454a94ec57d0ba14a6e019803519aa06246795299858636528dfc3c705dd452602d869f0e861b14116800b0006452234fc05b0cf21a7c8df511d893e447244fc89f04614a5e1d28b54a52b353c2548d4ca2a7454c34252939b320d44688529185920f0a8b1c0110166458c32b528f8e861b3a946cd5d1b06459e0439166a5170d7487b528982064a12943d2831a7d0a3e0ef828ea50b01940a6528387063652388c7790e214a061628d6ca4ff040c8ff527d8dfe1c72148c083052209da93dd20f016549e634380b2a4ef0b2c2f452759b0649ce1c18d98a4e3021c166526fa49e0f32147c087051e09e264dcc9b03792bde30385ff15ed49ae02d80cb24d549b60a98cf8a4d702440378bbd0cfd49a607e8144a4cf0b241df5265874a0f22931c2c504f549863c986f78f1a1bda92fc05b01a6068c0de814523761ac292dc7630d99059e31d808502ce4454082819f011644b46658ceb02ae342292bc6ff0d05494e36787430d0146d604180e3053246d2928d1611a59493e3bf8704859b0794166827aa49b1d0c3305125816644940375159a2b2070290ec7630d15461e2f185cca1ef0f441de46f5a1ee1bd23bfc7810efd43ee34680b2a1df34c48968d14a1af344c580d12d1a5d202639b87450f3119660a8832e851b0c541974185830a19641468d3d1b7e44b4404863b0c6e2c04877925107d52c06404863b0c1617fc31c837506de08e48c3824506f60a9458046c78d8e435c1744b0195260e9452648098c7618e4043808305522022146c659051a48746964659830a182c2ff8b0115fa43ec69e912d118619641df837105fa0c2411e8a910b964934545520b87a234ba8bfcafd077d43ee5808afd22fe2a4a580cd3d0c1617fc8968b0104920dd46df90ef05fa2a4c1d88a3ea1df43bc1cf83b1178943be5b683a5162532161e490fb0de92c06896860b0bfe0dbc58082fd1526321451f4b018c1617fc1b78b0116262f14642c3b11b4d2c0630585ff06de369c1d2839f16d92bde2c1858709621732463d10506591b462e985ca851b2bf48e286591b2d061631d860b0bfe482c37a87910da21b840c28afd118e493c89688c3244a0dc41a283bf047a0a348778006851b02140b388c3047a2bf41df91c5244a18ec303863922c2090c184819f0ab6172c0458de1051a2bdc55381fb190a169c644428d960232340fd828ca49f231c6975245a226001a463c18507032bf432c4185918e0e0490586f50f221c040c28d99248a093c6b083c924c149161c08da6830b231c1c08d31225a345413e8d5b1b0e099c929920b0dea1e44370827f050233740c48cfb01ee0614553c3150659231e1c0920b0dea1e44370827d069a0c6446388c31ab6361c1338aa71ae6369c12282491ac209fc6cc4aa7869a230c13e8d5b1b0e01fc6d38aa704fe0a0c6cc8cdd04aa32ec071912d1a2a02140b59173003a00ac6a581a32326122c0638473059636e424c8dc09ab702149274aa79b4e021413e8d61065a094c1278cbb1b322a9c66e82811b0e077c13c4aa781aa49548968d15031233ec07b81531166491492b48c7869a0e0469888c395fa0f0a1c0c27d07022a9c1a6831907620e7c46388c3178a356c69582790052079469483510296341a6adc8c7073a09f4305925b21ba2c046ad924f84f248be01491149ab7181c31c922f1ab52a9e1c0839d24161bd43c886e104fa18ec30585ff0c6e2a9c92f83a5249e498c042912d06de2c4c1f382f704ee361292fc381073a494c8969262a4b3074413c524f8c0e18e4927837b06f22aec19681f10ab6497a927c6070c722c4c927832d03e24962553c381073a182c2ff8aa6a417182c2ff920b073a0e041c68319154f0c54931912d24a60e949328aa7048a493c1ba8b12954f44b4042863b0c1617fc1b78aa7068a04140b552658c1617fc932924f21ba0dbc55352658c76182c55d8b1306f20d0a931c27d1a56021c13c82770032077c05c82c51a4e34b414280a1199d0e061c08d3ca4c3181c31c855b24be2c4c5ac81fb249d497e1bd8379157607ec5d9522f83f6156c646438187020e7491783b1073e2f1492d925f12e2182c86e8b01225a0214303863902d60414930855b191a07ec6788d40a4c3098c1ef917319a633641418d5ca4bf18ec31b83e922e6336c1418d5ea4b7021431d863724b607c41be8ca316020cb492ec6e90e121e1c850522fa25a0e041ce860b0bfe494c1d2922f03e2497412283751626493c5b5832d245b185c916525da25a021431d860b0bfe18dc92e522fa25a021431d860b0bfe18dc917925d86de2c4c92dc3e924a3072c0b3522f8c1648bc1bc90dd162548be89692530c0e18e49288aa716d6185c917925983f6156c5ac52518c16181c2ff863906ea0dec11e8abb1786))) (q (q (ReplayFast.packedGroup 6 0x4e3495e80b30d0e1a2c3c587630e4e1d0495f84a9262e4e4c1c19395a71e37446c88467052211e467253938a3a016c99a938d091601f40d592bd01664afc34587630e824e4c34487790d82030c1f8800f0886158c11753938356122c9c8cd7d1b024e3e3228518a57f031405f93350c0e17fc6e48dcd0b16191463e8c77070616846c592bf19014e360d5848b018a02fc03e84ad096237146bb82bf01661a1434387890f1619ec393938908ce00141c1938b9b160a4413b8cdf04fa02529c4c47919be0a4438ec3831b15147699a807d00b6181c2ff8425091e113438e923d257a162c28e8dbd1ae637840d68569016631dc63886850b461e249c2c72d09911476212871d247a4af4226848f266a01f40ae805b035602cc344868b0ef21d8c38b874108724e040769385011211cc010802b018e0b140a6851ca70b1a243bc87170d0e1e2c39385ff084a181c2c5848f266a01f49c2931d1bc248842b48467270f4b6c23c8cd59ada0a4466a538587f210c46e88dd50c8a31da98bc383268910e6212843508720fc41fc936d2442375238ec71d1b7d4bf666e82911b0d1c76226848f084a12dc03e805b03561c7495e84b501664bf498b80c3017e0534994c02b08e14c5e03e81ab00b602cc34587630e82031405f933502ba147497c931704f613a40e893491a194bf634487790e2e02fc226848f00b64ca238ec1ab018a030c05f848f00fa016c38e92fd01660aec15f8d7d1ada13a413d8d0d0052053297ec4ad018a113424786850d121e243bc872d0e2e4df498e92578ac6172c2e984c88e3b12b40d580c5017e1134247807d00b64e0c05982bb057e4bf46b683f9052209dc21a8cd504fa1c7423c925726494e0e02d86890ef21c5c9be8434a70312dc9bfc6370a5d34866ee84e91a414b9e061814d0356031405f807d005203d4081827b02ca0e0c973537d835601f41fc838325f9492e6f082d7077e18ec31b852524954dee05991b7028d4de631b8639246f0b5c91b537788de36e291fc425247d4dd66dd85251a954dce0ae81a123de352c9b8c36507854cc61649330a6df14948b08dbaa6db0224239536ba232031a6bad36700fa016c6ba8d9d26d317548945367856e0b046b751f580b601ac6c18d6d0ad247d2397c03308f2024c33e878b0e5e4d429b2c4a5095e371a9b1c067058e031a668cce30a4a35141488cd099c7338c1488d8ea6af36541488ce8a47b181c2ff923ca66b4cd48ef9356a6c30b5491b529d85aa4a729afc6070bfe0b2c2e888070b0d372e163929d1b954d7602d9300a607016c981535b895e12cc6e65359889a14846e7535789fa374a9aac05b000a01c2961d221258548f6165923ca6a712942598ddaa6a31134261534f895611ba9a5c8071aed35d603e805b01660fe49a58d75269b031428f4d75810e1a1c3c586570d0a1e24338807d00b609ec0e881df1ab200dc008807101f2112c6ba534b810e016c2b4851f018a09ec0e89136a693016c9955347858601f40d5805b01661a243bc87171b1a35b49a388071b154d1e2b4931b1b1e129428f51eda3da11342908ddaa3db021c02d8071006600dc28f8ce91ad603148f653458d121de43608d95010e0b346c0839d257a016c95282c503a609ec116801f00520d341a8814b1a454d0e9388d92a68312cc28f533f86a2452299ed33b1b8a362c24692ff1b8d4cee2128495091e363497f8dcea6730ad415f8d6ea66f18dc31c82d10b9a4c1c2f951dd80b635dc6c5808705a2477297ec4251b1a4bfc97e533589f2377296acddf25aa0af424e807d00b60764995c569226d0a461628290a5ab35f496a88108b834cac2ea85c12667113499385a109914c9e044932726394cc699691611aa14cbe1a683c2a65b022425080f126134c24239532b80b61134044850f265310d4993c3f108e14c960198094a3e715a48f9530f81a603549878d4ea647016c8975321977a1b2a98fc4ad2419436617790d9225d4c6e246805b07f24c6a98ec05b2637113421b5319a25e1af48d6930b8f12158c36b930b0b95484613e9210a62f016c166827b1afa077c15f92e91acd4c5606a80cb19b14c4e39684c4a6230bec1e89118a61f45846ce5307810e09ec00f863b0c72021c13b827b018e077c983530d8922035c22684c8a617174c17753098042031a983c0e505594c1604382d104f600b42568472a6071744980c563226d4bf602d8d8d1b9e021c16682d101ae4bf297fc4a70c0e17fc04382cd05a248f297ec27b089a35e40ef82bf1ac64ba6059803725d14bee2e6929d1b36178c6e352f99bbe13a469152f7a4e23612347c68f01654bd668f85011a354bce6ef85012235370697982bb057a36dc94e8dc0a5e749c46c38d8b253a4a62978c7790cb54bb694c92eca5df471c2808d90a5db361c15e8dc0a5af11cc96b84031b69147694383831a1e364432284e90a394bae05992e98d0a1e243388070a5cf35140b78cf4a5cb11340a9806ea5c7054c0a352e180b605540a352df89d2346a96ec185248634fa96dc58d08d54b661cf81bca5330aec94c52d78d0a1e24338805b0072112c03852d5a30a36ba8f9c05b23e54b4e2548dd0a5a313a413752cf8b4a16b45e252cd82aa497a965c15524d1480e9018dcd092a3752964c68501654b1e94f82b51b0d449e89380b2a58b469c69592c383b2) (ReplayFast.packedGroup 6 0x363a35bc00f058e1adc40181ab26e645846d6c51f2231200e6d692f7001e0b1c1e18365069a0efc8c291610d6e49c499a93651bc217349888303114209ac4014dad8d6e003c6d68dc125ae36f44038db6915722ac6dc52d7a4e2372e28f92b89b8301f402d86b7001e0b1c6d68dc101661a1c3c5872724e24cd46e592572605372e35b8dcb001d36b635b8dad001e49c428f8dbd25730e0c6c84dad8d6e003c938933500fa016c6d692ed01661a1c3c5872724ae361c6f093451b72022496b4dad8d6e003c1638067266a4ae46d68d4b01da031c041808919ba36e498bc47910ed36b62858daca573003c16386b70ba2158c033933500fa016c98b80ed018e02244568469076602ca35bc00f058e49c435b839d22c20f0c8c29373069a0d9495c935526ca37826a6cd19259635329b2c07d00b6361415e80b30d121de434d8d1324d205546a45355896236a295cc6b7001e0b1c1e18365077e0f141ce916126e649c499a807d00b64ae46f0931725aa12ac97b82bd01661a1434387890f161ab439393451a9e346c0aa81c2a68b0fe496d531d886a00341fc81491a354bde007918525ed4b5696a8d90a62f142c9c052b98d6e12cc95c53039b0e36dc6f084a9273236e2980c00f25a70e0c9a1525787061a2c3b18741266a4e3c9a252018e3a36da88cc1ab035a36f26d6c4b70c6e06d429746b78d6e003c9388d850706369a35bc249001d11a634487790e2e4c6c98e937d1b71003e234800f091622746d6923d100e1ada6d6c2c91bc2447424e849924024cb490188071ba12276245848f0a3e4e32007c46905920efc1e89119266a003c92b889d1af603c4996851d018e35e46f08087114216346b6489d88d24cd4007925725a6378416483bf07a2446444e8da91b5a12a40788dab018e021c450858d1b094b4e16483bf07a24a0628e8dac913b495c007846905920efc1e89119266a181c2ff8425247a37842c585691b5a227407880c6a4af003c23491610c6e12dc28f852e801f11a48b09281001e068492b84a51aa1003e940846905920efc1e8800f1b52128c6d65281a50211a416483bf07a24ae44038da8a57312dc8b0937ea56b0b241df83d122c23522940c46905920efc1e89161001e06846a4400f801e11a46f082c9077e0f446b8846905920f0c1a6807d00b60b042b4889e801f11a416483bf07a2129c0078dac913f227c059400f88d24584259925709620b241df83d1001e36a292bc1ad0342354a007c46905920efc1e8800f1ae1359615c912e801f11a425680bf05920efc1e8807d001e0ae492b8dab07f2359498d52578ac6172c18182771b25359616483bf07a24cd403e87150f161c9c23384791b0a0a4466d400f889a0b241e1834d00b602cc34286890f121de439687170d82359498e800f0465359616492569157021c95a88a08a3b0b2c8c344699b7e11a499a851d0916147c4554ba78916483490148ab89161adc88e8ddf093a126496993a08d6f122c91e82cb0b9a12a42f18dd7092e373a28ec51d08d2147c99a86070bfe02fc06284a5095e12cc255935326ca35ec6e7858b0ad231c463b858d074a168c9a38ba718e60c0c13b451d835611a499a807d0a3a1adc6b28d7d1af6360432280f1115622b40638383250135960d5807d00b611a428e86b7257a02cc95c8d64a3e7375c6c880f123e54ae6034807d03561adc8edc6070bfe4ae26b2d3350c0e17fc2c593a1262e15a444d8c7118ee0e0c32285a31b224e7c63946b7a47a0b2c2e680690bc60c146bd8d8f057e0764981451d835611a403e805b017e031428e92bd01661a143c4867b0ce21adc8ed92bf09460e0c6c78ce3051e09ec13b80331aca006401481d104fa4aac1008091065204740b681351a01476e30385ff084a162c6bf81ab00fa016c05986890ef21b0406280bf266a4c042b48c7707060ec43228d9123b608ca980c1ab00fa016c98b80b28a3b11a42538dd888d3147498084691ae6147428f933500fa12bc25984ab1b6e37846dc856907f24c6c9c9871526a31e2c39344698a3a11a4980c48b091e124c246935f223511a628e84690a3d47ce04382c5018d10e602d844d087111a60d5851d266a01f402d84af096612ac95e80b30d0a1a1c3c4878b0e5a1c9c2348d771af236041fc938726a111a603e81ab00b602cc343878b0e4e1a143c4867b095612bc06280bf266a47cc226935b1b8a4e2423484670b1a00149c551f380fa06ac02d80b30d0e1e2c39386850f1219c425984af09564cd48f98dc527124d5423351f3870601f40d5805b016647cc9a2451d8a3a4e349808dbea71b124424691caa60306ac9c6851d266a01f402d939d257a02cc34587630e824e849c884a900fa06ac02d80b326020e0c9ca530180d201f40d5805b07e2003c9808440a72b1a2c3b187410d0e1e2c39381ab266a01f49ca9344a743181c2ff8dc91b9a162c3228c7718fa22ac2d083831902362c9cfc2c506094e7691e82cb0b9a01a4182939b8706364a9cbc05b01661a143c4867100e2000c89b4305810e09dc18280c6a71b147499a807d00b602fc062848b271a36f46db81ad095212c46dc92bd1bc202cc34286870f121e2c33d8727272600149cb8d872733163423b8468a72f0a4413b8cdd04fa11e404a5393a5b6119c6c38479052233729c6c48b0a3a4cd403e805b0356)) (q (ReplayFast.packedGroup 6 0x13246f08d870baa4d14451937689930014262927125da01f402d80b30d0a1e24396800f24ea11341c184c91b29131625b800f0c6e18e400285ef05e2109499a807d00b6181c2ff92bd0b16131405981ab1bc235646cc44c5884a17fc303858b257a12dc31b86390bde113434286890f121de433887170d8210e428f84c51ab24be403286a09ab3175488f46a180b6360497c8071000608b41a6814e898b10942ff86070b1636646b78da51b4211a6322856918ed001617884b7001e18dc31c9237001e12dc17880731b5a0012039c6370c724d82002c2f1089a003c03e805b08d24a7c05986850d121e243bc86710e2e1b041c18d73272e44bc03880730ac60d3400285d1086a03040a0814f1a2911a600784c508d24ce41598d7288d31314178844d00fa016c05986a1260a0b4495384688d4301f402d80b30d121de436086850f121b5c3388d6d1b0e4e5c03885630006172411685d3073e0bba262c00f1b32360c98282d122350bc625b800f266a18dc31c82f124e2131440885ef24ea1a840d591191bc2361c25585d50da336e42c68c788d43003c1789271098a204493a92ed089a01f402d80b30d0a1e243968de10993175426444c585e2031425984c522324dc48d744c5895a12cc1789271018a1134007933500b613141df83c3078a0d341ad83650d421b441588d4d04da3112368c44d001e01f402d80b30d121de438b869b263a35346d786d125bd35366d084e91a211a862128d911b1a343c1fc918d09d21a8493e8434898b12b406284b7001e01f402d86370c72131494f8d4c8d6f05b404f44c5895a0bc493880c5096e003c03e805b0c6e18e46c38d83056a3532178c44d084a12dc00793350c0e17fc31b863905e217bc2c586b7098a06ac6f0911f0baa35646cc511f990231e42d88c729ab3016c6b7911f0ad246b2262c00f05e2001c00782f10d6e13142268d591aeb0e0c6b94d5980fa4e5c2b48de08d6f4d9c6f044c5801e031405f815d096e113417884c504ee09ec13e802d084a01f402d80b30d0a1e243388471096a35d48f644c5884a17fc303858b0c6e18e42f791f51b290bc6062844d001e016c25982f1015e06b488c8d7d1b420efc1e183c5069a131498c8d90898b031405f827b04ee074413e917085e312cc062800f00fa016c26283c3069a0bc46be8da1056602cc8ce91ce85e3003c17882630d6e1c4e91c82b91add1ade17880c5098a0f0c1a683bf078a12b4226800f00fa016c05986890ef21c5c36086b70da24c8c6bc46d180fa016c05986890ef21c5c343878b0e4e4cd41fc931b08d6158c13592228d6f031402d8d9d07f210d46cb84e924623442178c0c5098a0efc1e284ad017e1134007807d00b61adc13d82770052077c13e91cf24220acc6bc8d59006e01c433886750f121de438986db26360bc42b186d0a4230314061800f00b6367494683f9006e01c433887890e2610d4274814d1a21473e06280bf089a0efc1e286b704ee09f402d80b30d121de4360912b223f03141e1834d017e473c6b746b780b6360c6b682b301664e5c9858684898b12cc6ee84ad018a02fc226800f00fa016c26286b704f6077c88d8d731b32358415992e8a23712dc007807d00b618dc31c93391a9b02cc2348563115717cc2e544c5895a02ec06280bf089a003c03e805b253e02cc34284690f12158c39685cb0ba613141c18db91b3211e423a912919ba48446da46b7895a02ec062800f266a01f402d8d831b0e35b415a80b3272e1a1434393830ac61e243c584e90b9619c436b86a71a1e174c03882eb25ce00cc01a827d19ae447c67a400fa66a0b6c0078067058e1adc24588031a9a4bec6f08499115603c406388ad0b6e22826a6c80309160b1c212849511564cb428e9202915748346e748038916123c249848d22364a7491946b7801e0b1c35b880303564dcc8b0936f2231200e35b800f058e49c403382db266a01f40ae805b0c76200c4559161077e0f0c1e2834d06ca353497d8de124be0af405986890ef21a6c96580f1265a031c04188a1033616343ed8d4f02e2338292fcd8f1a8a343c078815501fa031c92f808302e2335a6a6c07d00b6495c94082bd01661a243bc869b2596128c6a652cb80b635449658d1c9157200c35b800f058e49c403382db266a4bdc97d88ab25ae0e0c98048ab9b763784078932d1156031a980cd951b0e363c32280f1115a031a97bd25707064b566dd84a31b6d4a068c28ddb0946373292bcd8f0946362a8c2c4a70962371a401c6b7001e0b1c938933510060f0c8c2834d24ae4a046f0930325ee147c96a52579006003c16383c306ca0d3435b9271266a01f402d92571bc24c0c97b92d5094a12ac6c78dcf057a4c02981c803001e0b1c1e183650d6e49c499a807d00b63474687932d057a346c980c0b3268a4d4434352f780fa03f42748c45189616e4137525780fa129c6e08d8f1a3a03f42748c4504da09ba401c6b7001e0b1c938933500fa016c40192f725da02cc343878b0e4e4c0492b52f78a3a3762401c6b7001e49c403e805b1006370497680b30d0e1e2c39386b7001e4cd403e93431bba12942559353268a373a6e0c4b3094e375a401c6b7001e0b1c938933500fa016c40192ed01661a1c3c587271b82495e6c38dbb1bc24cb49a28db89b8301f402d92570165200e2538dbb0706) (q (ReplayFast.packedGroup 6 0x1b4488e8727113a127424c91cb100e2e9a451c3c7256122762908dde8e4f0b640028ddb09322e9c2548dce8e3b47246d246d185b2003c26286d1238e125c9a08d908da3126c99d91df1b211316245933685e3367c6c182d1260d0b6600782d905e2001a166cd8f059e0b32178c2d905e2001400782d70786131415886d10e3a129c2e8823d05b20b5c007800507860bc426282b10da21c7425385cd0ba60efc1e2859f00fa016c9258d7d035a449a38ec34d00fa35ec1b280731a3a46146e080fd03524b42368c2f1098a0ac416c82d707860d341df83c5000a01f402d912f0d8a1af43a187890d1a1b5c05982ef035a174c6e085cc898b0b6416b82f1000a003c16684a70da2364a166c3c3069a0efc1e2805b1b1e021c166913504f635ec13e81d1056645c216cc2d91ab24d0a16cc0051aea4cd403e805b113a4af405986870d121e2c3bc87270d82131416c83831b7636dc6b98de1095236e48ec92db0ac60fd485b8db48cc7198c6c042d9898a001444e82d91b6e4b5403491da8d4f181c2ff858285b3131444e800f266a18dc31c82d91b024d2c3538d7c85b313140028d7500fa016c44e92bd01661a143c486d705e2003c99a86370c7236bc16c871d1b5a030406285631b86228c63e85a10bd63202451c5a71145370e2228dcc85b3131444e82f1000a003c99a863b0c6e0b646ca91c71b164bdc22c8069268e4ae432288ad018e03bc1f592bb1a8936be31b86391b1e17bc6ed8dad0ac6482488f4dad810e02cc34287890dae227c89b834d03a24a5c13c827d05d11c76043871d05e113160028d7500fa016c44e92bd01661a243bc86c1098a0e0c6b992b71bc113162ff889d0c0e10942c592bd000a35d4178933500fa016c2628d731b0e3784043856918e244dc63b81d10b46358613c827d225113166bf9335000a22742ff8607084a162c6ba807d00b64af405986890ef21b0434287890dae0bc46b08087098a174c89482ef04fa4a5c13c834d03a208b2262c5ff0c0e10942c593351bc215a4262911e9ac310946ca91a50ad20ec463b471d84f61c7413b489d913a35661c18dbe913b00146ba8d61230a003c44e93371b0d227644e80051aea35848c282f1001e01f402d82b501661a143c486d7266e35642e991bf0a5235126acc005230a35626bac1ab03424dd488c4d619ac236b4007929f05e24cd403e805b016635d434487790d821a143c486d7094e016c89791d9069a158c2e485d305de4a5c6df4dad800a37626b0c425113a4bfc6c94d598b9a02e4267489d85e200146bd8d8f1b760afc04382d104f609dc0d5871d83a209f46d746d1859e4c1a353c6450bd631f430385ff0d4332042d0858318ed0bc60078da2800b227400782f1000e12dc00786370c720bc42f78005266a1a8438e86a724e21b446ac8a7b1b95356617886a724e24cd400284b7001e18dc31c85ef0d424a0c36846a78e3a36b417892bd0d4212dc00786370c7217bc002933500fa016c3538de11ae61b442ea8d59010e158c894913704fa4962353c2f1257a01f402d80b30d0a1e2436b86a1096e003c31b86390bde4cd435385d51902228e1d282ee8d4f358404382f1257a01f402d80b30d0a1e243389335000a12dc00786370c7217bc35088a300d21c746c086a700e2113c6e18401087d1a9e03e805b01661a1c3c586a7266a00c40008003006605946d78ce902da09f40524d618d421c7428f8d608e3b1a8425b800f0c6e18e417885ef000a4cd488d927125da1b440d5871c8da337846db8d870baa12a4368471d80fa016c059868b0ec61d0493882f1000a4cd40ae871d095e4ae49c79286a2371a8425b800f0c6e18e417885ef000a4cd445184af22324cd400282f1096e003c31b86390bde1a8445184a9257a031405f807d00b6446c6f08db90baa31e4894858d04fa09dc6c3511ba66a001417884b7001e18dc31c85ef114612bc06280bf1ac209ec13b81d104fa36bc6c08a7b1af936be03e805b01661a243bc86c1266a44ac116834d252d358625b800f0c6e18e417885ef266a057495c928714f717543228c809147181c2ff8dcd0b163562350c4b7001e18dc31c82f10bde00146cc8d9b1b4a49d4350851f1b4206ac03e805b058602cc34587630e824cd49c746a1801e021c1668d6f058606ac99a807d00b60314257827b1b420744322913718fa168464042f1800a12dc00782f105ae0f0c350807306b64d52350c00f09924de416b83c3069a01f402d84b3096235dc6e482b3035a45f4059919d1b1513266cd84b126f10bc600284b7001e0bc4938807309624802178c4b7000a0bc42648dad000a12dc17884c9001e01f402d86a11ae64cdc1598d8703b24d742e885c9017a02e42e9912904fa0a0413f8cdd14f63582350c4b7001e18dc31c85f30706001425b82f1099217341688d9289934cd403e805b017e031425984b1223235dc6db82bf01661a1434487890ef21b5c36084c90ac6172c2e9912905de09f494b8277069a44bc6c544c99aee016c8ec91dc85e3003c03e86370c7236646cd81ab09624cdc94e8d831ade4ce40ec935d0be61722002c4b7001e4cd430385ff0c6e18e421280050bde0bc44088de10b16356488f8d6f0ad213168f08c7085e30bc46d68005098a49c49769335001e12dc31b86390bde49d4178807d00b602cc343878b0e4e) (ReplayFast.packedGroup 6 0x343c0408351016646dc8b54d2781ae122c06280bf000a061402d8d351a7e12a49218d37051e0a4413b80811a4e333c13e80b3006e11e490780948e33113406b848b018a02fc02d80b10ee2346c67f807f006a054c89245bb8bfe028438c912d096a030c05f816b0052181c21280c50b020b6225ac0c5017e05ac014827b020a03d48968005030a182c2ff8375096a12ac2dd8dcb835e348c68d86638b1a343a2ddd29901ae122c002818500b616ec6d6807f01661a243bc869b0cc6016c2b48d231a0a370e1a891408b7710942ff86070b16035c24580c5017e016c0588dd51af21dc468d8cff03b201fc2dd44b5884a02fc0b5802b096e11c425a4ce99aae45cc6744dc1800a199421285ff0c0e162c94c805b1bbe36446be8d1f1a0601fc2b481d90b770d440a985bb16cd36b66ca85691ad933466ca8d6d1a1e200e322835116cd1c6606b848b000a061402d8d3f05861c6493891a7248612ac33280b30d0a1a243c487790e5a1c5c9994719800a34fc161844d01ae122c0c28d290ad21c6492184ab0d411c66002805b0522481c66746a1800a34fc6948569084a17fc303858b0586035c25b848b00b6199425a8d3b0c8a22ec05986890ef21c5c99340a1800a18ec165851d001e02846988dbb010a455c0b5801d020a200c00290ef1a6202140b5810519f6054c92a805b091612b425984b11b7236f46db83f919a1028628e82cb000a18ec0508dad01421a84002889b1b821c6491e8dc3100e4e3238cc2cb0e3217326e1c2cb014217342e885630d421474007800500b6182c2ff923d00d2201c18282fb0cca1c9c1ba912d1a520afc9624dc18596173421287192479226e04280830112333c98b8d368e330c2c9b140a18d4214740078005017e122c25684b30cca226c0508d391b82373c896816b0102347407a84e918960ecc38c489b800a12cc33284b1091602fc28e800f0596016c456807f057602cc34287890ce2370a050c00509661994256848b017e1a8428e800f059602843b88d371ba201fc15d912d02d6346c07a84e918961c661d8826e8143226c93880050966199424580c3017e147400782cb00b60284896816b005203d408282d90ac64c6c058871905761d8c6c88d0f19ea1a74690c4e925c50b6630585ff048209241b740a1913649c400284b30cca122c05d80bf0a3a003c1658d2b05760b64058847508f2158c6998ccf0b96014418080a0913700142598665095a122c05f851d001e0b2c6908d790ee234dc6e882bf00fe226a690c0050966199424580bf0596338c896816b005209ec69082bb1aeb0afc6b64d2187f20204226851d001e016c05986890ef21c5c690843499c7001469e46a18a3a003c16580050c761a846988dbb010a455c0b5801d020a200c00290ef1a6202140b5810519f6054c92a818500b6122c25684b3096236e46de8d751b6d1a8628e800f0596001431d8ce30d4236b669c8d01810a455c0b5801d020a200e6d680c68d4314740078ce3000a18ec3508803253a34d4042915702d64d8c0828dac900714740078ce3247a12a435082cb0b9a200c15d807f000a016c9af8665271a02cc34287890e5a374c2e9851d001e00140c28461218d1a86165851d001e338c2e685d310060aec03f800500b6123c28f866501661a8434287890e5a4c3469d8dd108df02142374ce3800a12cc33284b1095a122c05f8803057601fc28e82cb00b602cc34286890f121de4338869b1b86338c69c8dc1225a05ac68e80f5020a13a49718d009b87001402d8d35225a05ac68c810519fa36d601a8da382a601b2671c00500b61a8469b8dd1225a05ac68d80f5020a13a49718cfe913744b40b58d1b01ea0d4496848038a3a0b2c002863b19c6226c9388d8f1a56200c042915702d604146d193631b5b038c076819e9b470014695912d1a1e02140b5810519ea054c01a818500b612b425984b10ee236444568d7588ca334622684e900de10d48b286708a3b129c28e46d1800a34c46c380850da1226e165889b247a173403483051b25226e67182cb000a02fc25684b30962226c45687710cca0afc6684ce38196035c6714cd189160b2c3508dd8915b001469a86d11b15226e0028d290da235b23b8c0051a6e3634368d1d102d51a86002818508c20b62332c1af0366347c8968d3a85b30204226805b016202cc2b186850b961e242e993128163016c04086652635001600280c901a6035406b80b105b24c546a38d9f0106001c178c2d7094e45449b542d98162001406992b4816336fc1c180b0859b1dc43848707079902c600280d51b46001406592fd268600140658cd501a6035c66880b126ae4cd406486070bfe0b3416c93a100d247cc3228c7d115a031c17c86a085b3181c2ff84250ad2162c44d8c770c8a47ca166d335000a035406580d701620b3430385ff0946162c95f856918ee19146ee42cd9b3e36ec1c18ce28163001406b80d50162129c28e927305e102c6002800f81ae3762002c00f0da2001c36882d909160014007859f05ae0efc1e185d10b9a0f141a685d3059a35d498f823d0162492c6d68daf05ca35f26d7c05b21b136b66ce84971b4135d600782d90da2122c9bc42cd8b3e122c17884c5059a4c7c6c6849724963642368c2d909161b449608d598a3e36f2368c3830da12e9e0b681ce8e4f4a5c95846d185b2))))) (q (q (q (ReplayFast.packedGroup 6 0x363468d8cff1ba201fc0a984e926f508ce6ce8d830b1a36920b0cce3225a1a7405080b1257a338c042816b020a03d4014912d08720b9428f80b1257a02846718085225a10e40b5802901ea041417284252406016c44680b30d121de434d81610162028495e8ce3225a2234042816b01ea182c2ff83750872109490182330882356c13e869e911b17fc21286070b1602046ea8d1b1ba24884274888c8d3f016c6e0912b0ad20e7c44f44419b3a4a4c6888d4d010209ba119cce3010a44b421c816b005203d408282e5084a480c02d823319a2340403f92c285cb031413d90b68163028400280b119d60b94033807305aa4a7469a808522ae05ac06381051a890b9605880a11b1e44b434e80b10a3e02840588d8f010a44b48ab843902d600740828cfd05a24ce402d84411ada4a6c6868cf31afa01fc0a982e52321110605080b119d6363c042912d22ae10e40b5801d020a33f4168802b2672376438c84411156076403f805b0ac64d748ec84970d8a347c681874306a2054c34f4cfd8c6e18e42e680c71a8a17ca38ccd190e3233f26a2c63b1a89376667a87191a1d363e99c80051a6e34a428f8005266e34ac0ec8185010234b406a805b0cca34ec8e1935d0b92174c8f34ceb8162028431d8ce3010a455c0b5801d020a33ac03982d5018e351607780e5033d33ae0588ce3225a1a740508439010a05ac0829339247e0b4411988b99af222ae68d8cff0e330d440a991488d3b00140d781a50cca148c684443981a603548e6931484670fe424a8081267202140b5810501ea44b402d80b30d0a1a1c34487890f161de433886570d361b04119843902c33434679816125c510e6042816b020a03d4896805b03b2004401a8ceb06a244ba119c08502d604148968cf51a1e08cc6b640b18142001402d80bf018a122c25384b30962003c33280b1225a05ac014810504f61b4421c8dc51a3233f4040803502a6464221cc0a1018a02fc058816b005209ec3688105225a00142598665094e10e42b1869c8da34a7c9638d828d3b1c646ec44398c6e18e445542d9801e016c67a8d0f1b1e00d4972423382a622ca058c00509661994253800f0962122c062805b1a5a34dc69c8d35056a0204058844d0166158c34285cb0f12174c9c240a1800a061402d80a1046634c48778de1010a05ac92a802b020a33ec0a982d900fe0af42c68db9095211cc6db848b094212ac0078dbb1b7a11340d8912485b308cc36882c51b0d08ce05082d9046649c416388ad241a16ea119c2d9000a10e41198089095211cc69a802b02d508ce21c80a1257a0b6430585ff117244b445683750a3e08ca17ac05b1a4636546c081af06a244fc8634233858a02140b5810501ea44b4002818500b619946808d27238e472c6bc8d1b19fe0764322835102a60514135869d148a1d8c17a86c316e216841194d27810a05ac08280f5225a00140c2805b010212642c68d6d19ea343c0a98351028a1a743b1868b0166034c0658d4522e6335a680c0050cca02140b5810501ea44b402d8d951bbe431c03f911d0d3a1d8c3458d01016522e60028d350b7601a404382c504ee0bfc063443985b2147c2ff80a10c0e10942c592bd05b2001402d866508721164044847300560fc420191151a6634fc69d898308961274322843711761c5c3bc86890166032c00791d5199d10e62ff80a10c0e10942c592bd05b200140c2860b240610e445c912d115a0dd41628cd100fe37042c692211ba2346c3228d269b8302140b580f5225a00143328d2325f236041a8826f1a03034c0658ce8917317fc30384250b16001469c8d3f1a5234ec2dd80f10c8a15a404382c51172031a21cc0a1084a480c0028665257a0b640c2805b0c1617fc06b8d01010a44b40b588ad06ea03d408282c519a2370403f80b30d121de438b869b0872431c27491a89a03035c2129203000a34fc6948d370ad202c2456c63b1a0116ee00292dc85b300140c280c50b7622b493882d92502495c2c691271b8a128c6e742d9818a030c050927121b244b405f816b00520b6430385ff084a160288dcd0f259a351286cc005030a34e469f932d248522b600285bb1b26199406280bf0142061495e88ad25024364896816b005203d4082827b24ae163488d912789524cb46e3511ba16e003c2518dc4a1b334e42518d349b27031405f8005030a12949a984ab1a72373c0b5858d005209ec6c748ad8bfe028430384250b1616ec0628005115a4cb46ed8d391af6375c2b4912d0c8a3474693c4e918b522b6002866501424af406280bf030a182c2ff88ad225a05ac1ba802901ea041413d90b701a6032c6688ce90b1a353c8b98ce099a317fc30384250b1636446d68cd0915b122c06280bf000a061469f8d291a6e490c040829104f6333c0e880cb269116ee06280c3017e028400286070bfe16ec456866521b249c494c8d27225a05ac01482d91b2612a42c04d93a4e200140c28d931bc216346e950d9800a16ec456866501424af486c48ad818a02fc002818526b6201c25588ad0b1a371286cc0d70916031405f805b1a4e44b40b5802901ea041413d90b708b212a48e38d771a3233f403f835102a646ca85bc48b000a061402d90b700fe02cc34487790d36431c2c68d791a36370c67f50c780b6348c6828dc31b0142de24580c5017e016c03587711ada) (ReplayFast.packedGroup 6 0x1bc002805b1a5234b40568087226a0b3c13d827d077e0f0c0e89182815b001469b800f014e02bc03785bb1a560b5c1df83c3078a0d346d780ad0ba61b142e685cb0e86129c25885630e3634e498d8d34829b12cc91e400f80de003c0a68161263e20420b0c06f001e05840a682d307860d941a683bf078a49c404491610462455c0b58167115a05b407a84ad22360af46f0423180de08c40a6416180de034c06b8161266210e20a6c00f01630284055c06f0162001a007c06f000a06140a6927105a60efc1e183c5069a0d94055800f261e0584042915702d610e40b680f522c2147488d858d1bc102ae037814d05a60f0c1b2835b077e49c431d863704660b640429157244a05b4172881107de45cc0e382f105ea4714055806f000a061467b8d8319b213246cf803502a609a4226926a85eb34441588d0e85cb0b64042816b01ea455c0b6806f07860d341df83c5000a06148b0826d22350b66002818504da34aa119c06f029a0b4c1e1835b077e019c02d863b0c6e08cc042915702d6489407a816707de071c063848b05b202cc03f80810ee10b6603782d307860d6c1a6805b0d121de434d82d924da051216cc06f05a60f0c1ad800521ad059e042816b01ea455c0b6806f244a0b4c1e18365069a0efc1e2927100ce016c8b088ad02ce446c05d848b00fe45740598cef006a454a119c06f029a08c616983c306b60014697414d80de182c2ff814d02c244b421c926725220f441b8416181aa034c037800524a234920a6c06f0c1617fc0a682af077e0f0c1e2834d02c20214896915702d628441b8816d005203d41e8827b0e26446a0b0c06f055e0efc0028d290566482c696414d814201bc003816109160534042816b003a455c037922501420b5c0638d4526f10586037814d15fa02140b580f50052455c0b6912d00de016c1df83c3142209ec1e2834d02ce446c03f80b30d0a1a243c487790d5a1a6c0de81451a110536050806f000a34b469b8d29029a125c24c848d1a76492c69c414d800a34dc040806f00b602cc8be86890b7634ac3bc82d70d8248641e140a180de001430585ff05920efc1e183d116020dc2037c00500de34c4042816b005602842388db88143001403790ef1a6202140b5810519f6054c050843924aa0614040814d1ae649c46c386d10b1a37840b092a10362068c6de8d4b00e712cc292807282c3122c24a929d1b6d0536040800500de43bc698808502d6041467d815322ae05b4050843924aa22cc339878b0cfa05340d881a31b7a352c9ba917319ba11e4049414d814201bc6cc800521de34c4042816b020a33ec0a98439116619c43c486850566020402d80b30916125c6ac406f81420014037808902c2019c93886d1263e05349a78664829b12a40448005029a08cc69a414d811205341188233a65205aa118c00500b634b468391a71a7e035424e80b30d0a1a2434687890ef21d0c39687170eca08c49b683f1080634cc225843509d2147c69d414d800a016c8968d2d234e34fc06a849d01661a14344868d0f121de43a1872d0e2e1d94118936d00560532118c0051a7e127469680d50c6e18e425084ab1a7217bc69d85c114f50586037800502c2477c332416181424ce403784a9011211640028161231234d46bb80d5225a05ac082871882c3028403780b10112182c2ff8161225a05ac1ba802b08e612d425084ab1a3a35ec6ed8dd706a219142748b4882c34ce40588459000a016c69f8d2d1a52260c24e80d502c24db42018d3308964e5c8d68009045d058600284a109561a8469c40b1800a12b49b6802b222a34f2037c005030a02c403792710b7644b46e580b100de49c42dd808502d604140508439225a4a6402d81611a3633fc6c6803502a601fc8a980b30916447428f8dd082c302c403792710b7602140b58105014210e4896929900b602040b082d901650586002818524e2110402d86850f1219c40b0858d1b6a33d20b0c6850f1219c402d8db51a0901be03780b10142001495e8161225a08c40d78665100e3462118c0a1016201bc95e8161010a05ac0828439225a22e405892bd014201bc0b0912d0c1617fc1ba823304620b6624b8499091a22746ed42319ab60204042816b020a03d421c912d00b602cc34286890f121de4338869b218e0b64118929b1a1a368c67942318102016c05986890ef21b0434287890dae19ec13e8005030a0bac89585a1252e44dc11884610006074c1a880951a160a5466642d980b6344467b8dc31add08ce042816b020a03d48968d2705e905860028d3f0b7634b469b8d351a52020424c8161100e19920b0c0d5010e00140c2805b01661a1434487890ef219c436b86c102c2341c1a8889f045a16840e88d6082c30354043800502c200a4081827919da09f445982eb02ae175469285291a710586034814c80df02c40508005030a058493885bb225a10e41198dcb0b7602140b58105225a4a64212920300b60b9416c8d8d1a3633fc03f803502a602cc34287890ce24d6403742d98a3e4a6402d808101661a143c486ad0ce200140c2912d088202140b5810522ae05b42528d9305b21cbc2c68ccb19d20f1c0de42e58b7602140b5810501ea44b42129203000a061402d82e5010202cc34487790d361104331858d25f24b8c682466380b633d46908d908883198c69142e580b6)) (q (ReplayFast.packedGroup 6 0x33840cd8171138e270c2db9158829b01bc1489339035601f49cd8305029a0bd41728d431aae147c02f9295010e031425282771aa209f406e936885cb021c99c81ab00fa00141e380d905ca3604659865d06b61acc3b1868b0166201c8f242e581b20f1c04381ab00fa017c172849901661a143c486ad06b606ac03e805f078e147c0438005018a129413b827d23550b961e381ab00fa0b9428f435b81be011435b81c085cb017c04380c526a609dc13e9122829b18dc31d806f07d60a441ad8d55078e05346c0865d1afa140442982e4829b18dc31d83eb078e053427e8ba9175e168c8dc8baa829b036402f9339035601f46ef911d0a0202cc0a688a30d120d343bc86c104a608b40e98d6a86b700146648caf248233141e38645175d0c1631b863b07d64ce40d5807d1ade351c38e8da500be0b946d083050a3d08be02f822e860b017c6a38087018a1294257827b1b3e366c0e880db26550bd69a680870c7618e48b4827685cb4ce40d5807d0a0219145d7895903761464059921d0e810a46037863b0c724e6c04382d104ee09ec00f81df055a0a4407080c7015f12c425386070bfe18dc31c85f3015d0a46037939b0c7218ec04382d104ee09ec0ef82ad003e09f499c81ab00fa001426282910966031c06f82f5196d0a4631b9339035601f4172829105eb00146598caf0caa017c1e3912a85cb001431b8cb70523037c06384a70a5d09a61c18d8c84631a2c0594167891a159a0a6c63b0c1617fc31b836d07ce1c9a050c04501be4682037c0a1000a01ba050cdbf00fa05340508087058a09ec00f827704fa0a4414782630c1617fc0d58167084a201c16c823104d20dd43538dd30c6e18e42f482f505ca0bc41a88d7e85e30c1491385b10b422dc2172cd8106a2376c9ab92f308f22cba118c0050462330216cc0f10946031a134c0a1010e0b14172827a8463001466484991966017c1344167835601f40a680a1010e0b1413d801f0c16181c2ff858b05b20dd40b38439046235e468d8dd524420d445a68503166508c61488087051e0b1413b827d04f6007c03e81ab046217fc303858b23ca074413182f106b611a412a8d7088d30d4468e8ccd1a3211e42b483b118690d6e1488263060a11a466a835b1af50c161828b4c88d315a46e38cdf06b711e459a85b116750c165b0846116650bc603e8d231bb64d5c9528dcd01fa0d6a0b3c60b0bfe01f40d582d906ea0534303858b02ce35e468d8dd52442200c6e841678142021c1628277029a01f40d585ff05b2182c1ba82f102ce11ca178c5ff0c0e162c6bf84fd169a2cf490d92f91b9908c690191e5000a3304134843904610b662ff814d240647940508087058a09ec014801f04ee09f4148828f0c160c1421c82d905e110e607884a5018d0c160a680a1010e0b1413d82e5046317fc303858b000a32cc6648cbf248211a4662414d8142021c162827b0522001430585ff0a3a08c425984b1029a34ec69a8d311a6e32b46948d39199e0b9423c83751a0e0d442748b2c829b028411884b10966147404382c504f6098c002814d197636e46dd92fd1b7a36dc17284790a0234542748c0a8463021c162827b003e0c142e6414d80fa08c428e80a1010e0b1413b827d04f60a44147826323ca053499e82f105ca10e46bc8d1b1b8a373c6708dd1057e0d4407e849589d203441374439829a17fc305837523ca01f4148851d010e0b1413d81d104ee09f414782f501fa10e4280847385fa1c9a21ccdd71b92359c672835b87f200f423c80d1012a0044978867e85eb4bd468e8ccd08f2308c1d88b2e85e300141348cc085cb00a400f860b0bfe0b6612a836d029509a60028cb3198632c465382bf007a11e40688233a4f60252118c2331a6208c43324233a23208c6403814c82cf140497a83511af9028600280a1014f09a465d40a1814e059c05392dd0c1617fc05083751b0e36346b68d0f1b2a0d441188425100e3644977864516a908c630385ff1b16162c6d684fd1699029e30585ff01420dd400282cb0a3a029c0c28d311a6e32b46948d071a72018c0748351046212c40638233113508c66948d0706a2053469a8d3b09d213dc59e40a7814208c4053838304d309546d342318596182c2ff8375000a32d46c38d8d1ada343c03180e906a208c425880c7109220f4119c461107108c6687814d1b16364427485011679059e1c192dc81630bdc06340ad85f2031a050c005014202b465640a1814202b405340af8b0e172a056c0650c1617fc0a7825506d902ae02290c4814f00141c18cba8143001465a82551b0901ce03982bb057235ca039cd751b0d01be65682551a5d003e57b85ca800b01bc00780a105a60efc1e183c5069a0d94002807322c247bc05684ab115901ce055800580de01cc8e280a100de00144088073010a0b4c0339157077e18dc31d83c306b60fbc0e380c709660d940078d1103623682002c07300de028416983c306ca0d341df83c524e245844568005015a12cc6f0407380de028416983c306ca49c400791ef236216ec8b08072814302c405380a100de02bc00341618ec61a5a002c00f000a06148cf858d242502be037912d0142167c16b83bf078628441e2834d015a12cc9259378815b02140b580f522ae05b4896800f015a4b340d88d52815b34240d38d1e814f028400780a7015e) (q (ReplayFast.packedGroup 6 0x1cd60d192a88e6301ec992472f857247e2395c00524811c9600290ba80e3016c038406d80b601b2116c05f0459025603d809484e301fc138416580fa059221bc061086d024603d8090886b018421a443b80c210ea0a4c05d0291051e02e8146828b01740a244678102119a049c07b0125025e03d809688d7020423547238f021cd2377c7810ddd1c863c0874a87ff1e341ff471d8f1a1caa369c78d0da5196e3bc865a8d771de435d46958ef21a5238dc7892591194e3c486528e131e2439247078e121c1a37ec7090df91ba638486e88dab1c2436a46618e8a198238cc7450e6d1c5e3a287228e271dbc3ae470d8ede1d52385c76f0e411bfe3b7874c8d9f1e4436746dd8f221d4236bc6ff0e611b463b187408d671d8c35946c98f161b2232bc78b0cad1ae63c586b88bfb1ddc2fe46cf8ee617f2284c7390a111b2639d850887ff1c2c1ff46618e1a0ffa008c6610021197e32f80108cb7196c00846578cae0042329c6530021159e069805b0acd1b1e02d81a101aa055c01a816f0acd1b1602f8d648d8303f402e91748d7b021c8714273810e09ca35bc08721bd029604180a488e30224238424180ce090213dc08704f509d6043827484ef021c13b4279810e09e20a7c065029d0276041809c8147020c0514169810a05a2221c069088511160348444887f01a421f466583561992354c00511691a9e02590c48d4b019c84c46a1800a332234fc00519891a760028cc28d3700146604697800a32fa349c00519791a360028cb68d1700146574689800a32aa343c005194d1a160028cac8cfb001465d4675831e027a232c46520f5198e36382708cbb036407c815702de00d445985c18ce61e2c34981228acf326c036451d8206052e032814a8993035445944c587220a92232c465206112d625a817102de39f225acea302ea3c3a252c2531d49125613886c90d9e1e2c3a186d90d020ba404883c5174d11a6140827f1d4911961c18fb888c706ac02f835124d1111e02280df22ed027e04180e1013d0fb60d480d507cb19d43bc86b1037d0bc604191d6852301a42234183a4b61aa20b5c3ed0c7e0f920b3d00906a23d9a053c5a718e101de3c486a4801f01dc0078daa80df44bc1359180801f003c03b8da6801f05ac0379157030645cc040815d0c1617fc896807706de061431b800f0c760f9c0b3872708c6118405392710da2344c02e81af0522091c6698d5f19f2336c02080cf04650a4600780771b2d05ae03b8da700de003c03b85bb0102057430585ff225a0dbc0c286370c760f9c3938463014e49c412386d102d61b446cb8d49035e017406c83c7233244aa0b5c081225a342468882f1078e0a42053c06f02ba182c2ff912d00ee0dbc0c28637001e18ec1f384c480ef003c037912d000a01dc6608db91b3a346c1268253267201746bc8d6306a2074c11686c50e861a04053917322ae33840b680b380f6033c142803d0121029e037800f00ee0014660824d1af2094c6b181d31b724ce48968d1b00ba0d4411686bd0f121b5c6ce815d030a353c06c83c705d209ac13e8d5b1b1901de04280a700c6093412980b301ce05ac00b8076816736fc31b863b07d644b430585ff06ea02040ae81850e4e118c232912d09324ce4178808502d603d408280b31a863504677835103a6010411684418022493436240b3810a05ac082915702da06bc99c912d0932110406c83c7016644ac342827d0f12356c35681bd02a233c413f8cf4888312646b78cf71aba4a4c0e9914d00e50bc68968d091a22342c0d280d9078e44ac13e827f1ab6343a053c005197632dc0b382b5014d059e0409157030605b48b9912d000a32dc6559117194e32a415a805d035e00ec17880910cfa1e2c34381670166330c24b852519890bc6002827d0502356c65a4291a4e2018442d8d1908d21102053d12d000a32dc32a8cab195e06bc1e3922519520544002912d19560174040915702da06f435987630d1602cc24584970a3e3312039c0f702a20512007c005001e09241258cb8801f01bc8968085000a182c2ff8375099205ac014926300e6029c042816b0052498c076917302ba061489684b5094a003c24a8290801f44b40ae8185096a129417b8309001e2bdc6d582f11b6512d61ef82550acd1256042816b01ea00740ae8185225a0b2c28e80c7091612cc2588665096a363468d8dcf19c237446e2807f092912d625a8726894b129468945bb800a32e22b3c727000a32cc6608cab06a212d2264c0050992029a262c4c50e4d0a466d587270882118414883511ada16346c044c988e6095431d863707d201bc896860b0bfe0dd46d58727225a05740c284c588c2344c2528290896b118414844a586a235c2148c2911611126602e805f1a1901be002806f093232b41268d2e893312640378005197609346d34499a5a601ba239c005198d11a6258929c8873021c856406f80de34f21adc04b216501be0378dbe829b0b442e8406f829a148c0374291874a2cea134c4af0b1501be6e9806f0522378430385ff0c6e18e42f5858304d23772182c069029d0bd614282e5819e44aa134c5010c8a447c63e85a118ed053631b863b00de0fac1489339035601f4002814d198235e46ce8dd51a9e017c1e380d904d2021c172835b0d661d8c34586dd01664b3c8df42e59b3a353c06c807d0c76) (ReplayFast.packedGroup 6 0x2aa2e0c2b100fe09c445686cb23c62ef493c84bd25590f5615885a924fe3e140aa873513060d3480085c1032a0f522d4c65d1e750e1680a820108ca0e740018e251f320f4c0e7837302da3bfc45c80351e92054c07b8983099219cc8a18d6902410806822820120610c162458493018e0b5c81942019f7201ac055c003202a119405580b90176037c0728e6501b206840ec805f056201fc10090fb227a4cbc11642018922147c73340ab88ca405400180ab070a013406c81a103b2017c158807f04021a6c02682b10b5238dc2e0819505e21a6c0ec82b104e21b2c8bd822d069a0c122e0c04d03b202743ab827d069a1d122d4c48b03b209fc39788ad0ac6174c2d48e6b05ae173a26cc4d904010f561ea875289b3122c24784931cbe39ac0348810870b01348614201a1f64a3c2e0414983421b343598148815702ac06f8df9070a05441008e0e870b02e41e181bd869a0d7441e8e0e815706d40ec82b1015606f4138827d04fe228c6fc8e3702a2013c707809d06ba06641c983bc837b076415886cb22f608b41a681bd1bf205440a78e0e837b0e74129900105621b2c8bd8d8903b208b431386cd23161aec06c81a100be01fc13f877903723cec07c8151008205941c282030cb60d5c29984d90bf902ae0ec82b1015609c413e827f114622720a4c1bd078a0ef2055c0d903421b343598f3b02de06fa001d01503b20ac405580d5000605247518281006609c494786810d85052600180ab202a11940a480b901de03540ec82b122a2418c75f8281006609c445686cb251e2ef43408071097e1cc2361c7310a0e024233cc06d00663afa331c1d922de0ffe116834d0775052600180ab202a11940a480d503b20ac404f8ebf03b2017c03f83d324fe3a1c0d485290a463b5c76c849121f644f41ff450da2f220f224ac56305223b4a0a4c465000602ac80a81d9013e39f40a4834d0d8a44f433c84c91d7e054c1ae8e86829340540ec80ab08ca027c00191311d7d027e06a82b100fe0a040198494800702ac06a901500be0ac403f8465013e000c36d8f0f1f8e49fc0a48f51017202ec07281a91fbe0f0c1a686c5227a43ec24887728293027c23290150156000c36d8f0f24fe3d4407e81a9009a03540ec805f056201fc331834d0d8a1afc361913d22da478c86990fb04e20524245827d013a05b42864663a4fe3d44026808301aa0bc40d481d900be0ac403f872f04e2198c45691e3078a49e445580c107751b6e0a98f511f8e08061ae814e8007027c055901508ca08047e3805f24fe3d4441e834d24fe3d4407e81a913063eec06a8005056201fc3b880b90176000c0b686db0ce2465c03b871b028e14360b2850d0ee7147c7f046db80da00e42718fd480070354401827d0db6000a3b8c04f0eae0654182d1a105420c123abc80308530a8414f830587aa190a100c09f0156260c7dd804f202a076415884651e1e03e426480350ce219cc8b78d17228608b4138834d04fa048c0b6876d0139027e05580d5202a076403f846501c2027c18288b301c20354002839d1e4e03e41008ff1009e227c214430581c20f4c0e78193060a0384002852b0ea71dcc321453b977a01c2214c52b0ee2190a182c3d303b20ac4182867122de0ffe8bc822c860b03841e981cf031e14a406a839d142203e401a815300e229ec22783ff089a09fc7ab8ffb06ba0c121ffc1d900be0ac403f872f04e222b4365917b0cb608b429d84290c4e17542b687530eae0ffc33690f294f708047ff4a1181aa076478a8f3704fe00dc39788ad00e2158c2ea844f089a3cf47988f33096242d23a8c16d024517061788270813f1d44508804f06e6027c793816d0b8128463a88ff113070354158827f0f191d4607083d3039e05b40c7875101c21dcc0e78193000a22d629586428ea31d4413f8f150b8303e426480350b811d4606a81d905621e341388f150d962ef426440ab8562119405588b51d4638bc14080cf0ea122d645a80cf1db522d6734906504a622d48fe40ab9fc602ac73448b986ba0ef2100c1d900be0ac403f827f0ef2010439782710d961aec8bd865b04060804116853b0626189c1e587030e921dd41fbc3f70a99228e02290c28ea31d4445148b582da0a9e23482b120021e2476d42a3854e190415148b3a48e063c13e8663078a073a456c2b1233609c2455c48b0b52031c16b8fe491473eec1298fc68e5b1cb4261489f809e038414f8193013922768d18e36913703848d0488d805204341a28224907b1b148a586c090230b5c06346db878a0eea001c2b100fe0ba433186db0006201e5de806c8bfb19b42fe43ed82aa0fb2401c04d01491e461f2806c87ab0f541de478d83aa00dc138932100d91e2e01a85c100d91e2601e81d50f03024492982708ef301fc13f81d50cc51dde8a3806c8ea300f40ea8271251e1a043a844078e0e0f2a202c407080a184a3b9c04f0ee30a848d0476f80da451c360476585ae0f023b1c6eb0dc11d7635d86ca8eab463c264475182f202423a6c50301251d2e28181648e8b09c4365917b0d8919d62e084c886e7013433a436b86d618141b94437a3d210da037c05f00dd1d0e0d691948cc70ac433142f580f60bd2119c07b04651d0602f91368cdf1874337473b8346464a39cc50b254501ce0d18072815f031405742d980d20b6239bc1a325c1)))) (q (q (ReplayFast.packedGroup 6 0x1b2c8dd917b0d8a0d3428e90bd08c5059e0b3904a88c741e42318f80886b04841c29015000211a40698fe301ae02a406484a51e4e418c16480a907ae198c01a80f90d221d44064852d01460a7414d8434894b0f5c16486630d2244cc2528ba7006a03e409144a5894a3baa1f1c3e307ba190a2d4c4a3052110d66d5864288530a748d04385800210a47344121824240c20dec31d0685048680a800102420e140de8fb107a2093c7cf82c90572170495541bd837a068416484350b523a8c019806d0ce245bc99786c48b53179c21ac435037a16a40d082c905724aac338866307ae3f1a21ac2c905720f443318671086906f60de865d0bc919d633884910e3517962f286790cee1acc75f8fc702e206fa32ec1bd0bcf179416482b907ae198c33886788bcb0b241e8824f05721704955806d00663a920dec5e70572179433881d91a2e09c413e865d1f8e19d40de8f268ceb038c2fe465d8bca19c48b786c5069a43da2fec04d2341179e16482b907ae17042f2d2ab086a16a61788ff0886b4aac1279000870b048480a800108d23ed42d48435070a17943384385870a3a6a21ac12108d2000480a85a91d360ae40ec843504e20a0c7cf824f1f6116a67da85a9034a3e642f28671255601b47cf8035236a063c77f45e5a2de0ebc36245a99f6a16a47cc8fb10bca179c338867722de1acc96c86c48bcf4aac1278f9e8bcb038c15c816d236a3e7c3c6827d01450f661ec86428b533ec41ef80e31f6a16a40c78eff006a01b4338916f0d8a0e7c1d889308b530f7c0e74469870641ea21ac2b900fe017c36591e3177a45ec93c806d255a36242458039006610b42b18ecd216a3b4a0dec03502de1e42090d015000210d4234812101d20b241df83d11c91048609081bc8a4b383c9458e48837b06f4724449582e2000c1278e36837b0f4416481bd077510c600991768243048424a82b904aa10c40b88fc6892b0ae41eb8255219a05b4218c00304a23fc2090d16102424584218849503423f8a24ac0630592020c063848b0572076403f805f092a47ec1ff917b079e1b141a6851d03310486218812104aa020c25a806305923f1c15c807f00be031c24583ff078a456a25ac1a103523d421ffc2b903b201fc02f91fb22f60ffa252c3d705920eec1a6883c892b018c03f80832456031c13e848b23a510d6000843508d3389412a8fb088cb10a4000443587e2000412a84338706412a218c2551d7d10a612a906487e30e0c72a43ed870641e21eac5e70bca190a1c2c03300d90bc6071804f05324682153c1d504e21d74101412182da0114074917681570fcc21a409785ae4322000d06500024112001c2830f1100060558465202a000c7dc8001012e3ac4090815702aa3c7493f8f5a824300cc0b881a101b21e4204fc315070d025e15981d9012e00cc04f40978cba39f493f82b301b201f40d08e8701fa025c01c8ecd0cba138c73e409782aa076402f806d0ce2465c8b7871b0ca61cdc6c4848b07e210cc24a4001a062068406c82b303b204841788001054e025c1ea42a785e205441538deb1bf200fc2718e5a854f00040ec81a101b20acc04bc2a7050205c413886cd251e462c34081650a06025a178c1d90566027c6f582b303b2027c153c4a501b207c43bc81b9054d048606c81b502420bc41ea838524fe3a1c0b88253054d0f566f58e0f007649fc6fc412183b20acc1ea8120870b0acc25a8385094a00ec1298f14824303646f5828102e2048413843d581b20acc12984691db605c43c49000870b09fc3c480411cf90bc60ec82b31db6027e06c817105021e02001d015056602ac23280031f523a6c7cc81d90502033c13886cb251e2ef434082f11c4a00cc0388731115a12fc04f80ef1f6d0bc612991fd1f3e05b43c44003800640c2100c175024502ae05590448293128c21f40ab84021a6c23280ab200a3ea471f805f056601f406a82f11e3a49fc7ad81a901fa0dcc7de8735069a052481683851fd6013421488bc870b055402f81d3255600dc39d86710ce6195c245919722de0fc40a3822f0862158c1489028829349fc7ad8fa9035201f404183850eda05221c2c1550e3619c4036803909c6409a178cfa901f200d41788fbd02de055c33a42f185e240b401a8fa901aa01f4159805f07a644cc7ad81a902a61dbc264834d0ce21c6c3b29033093e149481742f181aa3ea403e82b300be020c1788fbd0342055c36384c9078a19c438d8149060b02e41df42f181aa3ea403e82b300be020c070814922663d6c0d481530ea90526182848f00d240a2090c6cb029246ec1a686c081570f540729015040211941ce8385015638940908eff009a49fc7a481a305e102ae1ea80e5070a405405585a9009a068407282f185e2036407281d900be0ac403f8271115a478c2e992790916133a1eacfb907aa03842fe901508ca0fb405545c18cc619c21f6c5a924fe0fb40aa8f8487db16a493f80c90b821b0c0b68f8507da01b401c84e321091b0e13e88028d7700b421145fd80063e622e0c1a101b2076402f82b100fe09c439785c10d96478c2b18bbd24f24ab4245842d088a422a1eac3d51f7104860ec82b102ae00d426489830ce219cc7cf916f1a2e450c027822d1b1209c4313827d1ad20c6404e838902da1be409086ef01ee0d5a1eac385202a080434d846507aa) (ReplayFast.packedGroup 6 0x14043ed47bd86fa023450887bd0fa6457c3f24ca9a4ba2a9a3f2c7d10fca212e92e828c8fcb1e9405a8015010e1f947a581410fb11f960a881572186380a3dec023002a0df409a8a1101060214425826b0fca32a46558e811d1a05443de47e586fa008c00a8135109609ac3f24cab85020a0c0bd8f93049e3e3a654c083010a39d414082831dee093c7794ca78762429a64dcecb05063fe25d3ce811d220d4474c4af78106021c75481751e3129ee3be88bb8dc62a9a450c083010a0a0c13f8e949097021c53d884b02e205d4783484b94f6020c0438e7702de3a723f2c8a10fc920c613585908f931f2441883d31dcd20c676f8e7302e23b823e4cee307063b7a22ec6290d45023604683ad0fde057c45343af84d611848108f5b06a240121d6c393039622ea046c083010a02343f7839308ba0ebc40583ad0106021c04287a3118209ac74982851f451e8e0418087010a3a3c7cd82811f3911761be8831109607c457b8d68875f0e4c0418087010a0a8c1d6c3df0335023604683ad02da020c0118015010e02141be87c9026a20c408e8e751de60a0c77a43ad82da020c0118015010e0214127837d0f9204d4418811d1cea3bdc1408ef4811b212c18c880b19360eb41d7880b0106021c5d387c9101605b43d183c50112020c03c8023002a02141278213026a20c408e88c1110e39d477f8ef7011a11748954c9b8106021c1c486f9061a0bf415181f1154e0df44184ba785fa0a8a5a6c6690bad2cf62cc82a8960309ac1c6859115fb1c4c37d4af78762233253dc083010e02147498f9102f63bd2450c15f114122e629a854e83db07b445c4a118046052a4c1c61d130507b60f68f0b02ea3a8245cc8b91f2d19b6336835693070d5c319866d8cda1e1a3b1c61d06320cbc3b183569177020c042819a8eab0e443aa48b99df605ec74c41ed82de05c473d41eb83d607b430948b7917a0e648bb48b38102125c38d48ad857e06cc8fd48ab8c3e1922451c4b108890b267e2903920920b241eb83ba913f0124861478f8f1e1dea44ec535215521ee2a98859a15218c2421c5350aa120f62ec882d8cd21e0a3efc4d921411e36299853916b119fe403867e8f13015c01747818a8a18ac30941d58562075413f82708ef3042c0a54773895e11123b8c31d072e0d123b7c29d01c646823b2c26b0b4640923aec3b1221d1d5e299854e8eab0bf41f7475384260d0a3a8c10502d11d162d186488cbb197445b473b8b2e17ca398c6e906591c56307855e8cbb197443d46c3874a0e2a32ec6c30efa1bdc283865d0fbd1b6e32783090bd51b361c7821b06951b2e32686428d8f0c4c1d583568d8743f445d46c1871e190a340c31d068d19e61c783448cc71be4186828c8b27168c2c9465d917601f403f838d24920e2c18a8843073a0e94416885906ee0e5c32885e783960fa22f2c6410c7e17a22e0c64f06120fba2b9c77d0c6514b62a18541005d1496040807f0b25143625a852e89b3493c1e544b58392031a252c1310691125636a828a88d30c541c64465810201fc21444358efe1d6a219c2fd07cd10a629a8594881b100421f43ff81ca0fc6028917687db487c38a438580760174066838500e6465c33d438582f602420c7c0bb01721732064c11102d102a6068803f09060252018c27f03aa22b2000c0012061000e02891a0800302a4000800301920e1406980d7019600c47ef8ea31f8e063c0268429000a45dc0ca829b8a4e190a0c7cf99031e0e0c9458fd0806314a476b9063000a00c47c081531e6e491c14e829b116900c67db913307d9000e054800300620fc47cc815702aa3bfc9448f4887e300c40019015015200041f8840d0866148494484b5059203c47f181551ece3e0c1e883ff091610d2219c0010152000c0188432886b127c7c385e3099d103621983f108ca4a2416484b5086a05547b3840d08d110d61648435092911961f8928908660b2425a8465094a05542348f66894b0b2424acfc708d30f441ff44658916147a219c43307e1118e2b985790c2510ce94483831fa205547b843f18866063c945838307e110d67ef84911fc110ce79381571f8d0fc679681571fa1063e0c78f5102ae3baa0c7c15302aa3c3a018cfb9000202a480a80030062458421a843301da0ae40e7816d031e0e0c1f8443587be10ca018c52922c210cc1ef8031059244cc7c281a902a63cdc29183ff09223ce2018c2b900620e0c7968ec902ea0fc6127843480630fc400b803100a20e0c83c8f2d20de054c2278f7100e2052c338834d22de1b121f8c3df07e110367c084911f050fc60768005039e064c29584290c85000e80a80a9000210342328e251c5e0fc47248e25000606841c18e5505920f441ff848b08c639ac24f85211ccd118e16491868007392473283831caa0ae400180e308d1000e15c80030342118c234c4951bd5118e15c81d900be01fc04184d8800701340298deb000638da1f8ce2f1bf2054429283f0800705c4001440d8a52000480a9065081a0954712440d87be103412a83f105924a2c70781a90a46399c24883fe886b3b240018ff6881b399412a9062824310342058612815340c47dc8121070a032c76d8121070a034c80a8001086a02a41b98fc707a249fc2868f50815310d4090838501ae034c0029015015200047f181d9248e09f414e829b04e2)) (q (ReplayFast.packedGroup 6 0x6d431e852f001618f406180b70e2e133a005c03900c6002c6f6400d86a603fc1f08039032a190c293820509d20032102c06500c6382c2248e10801b0f8401c835301fe08140ca86430c9a194444b889510a2185c31987830cd222443d083530936069c02c8875097e1edc2eb81bb001903fe28580c300ca018c010801d0d124db488a84e90e56222201fc82d0bad002e1f0803900c63974066807b06a60f8401c8205034e334c274849b00c601641f9803f053e093c72282b30d1e03fc93e800a853f11240ca80c3016e019c0318e6d08e60f5412d419580ca018c70a84e90182018c00f83fd032a37fc6f6824f19ee391413a87fd0502390a0cac063053e06546ff43fd89d219040318dff1c72158419e8cf70ffa20940fd888a840b00e403380631c7500e603480670876404c6828039087600141a9806900ca08141fe85290a4e33bc06981a71a163c947b286431a1234341ca8ba7032a0a5c7d781711d79343600e80130269342603280691eca034c6844d0b81a6149c002806900ca00740098f351efe190c19e81351a1305b414b4cef80d23f721fecd05089e10ec1fe473586a21cd214bc1550f21081621d8d0919de08140ec81d3018201a400f902b1ffa0a5c13a4d0987c201a467847af8ce201b2102cd050072113c21d835300d2019402c801d00263dfc84781b10a523f7406981550f3a01b433986770d721acc0df816d026a0ca419f83790f6e3ff43d78143040a105c32b4095850a0252683c597107134161f0843b00d2420a681c7830c6910ee226844b06a60f8403290871ef213a42948fd702aa1eda1f0c35300ca340c27183e1089a3bc479f84e90a521edc0aa8f1087c3018c2718dfe801710ec005822b04dd0f661f083d89a07138c6774d0183a608b267fc26b213533f62d3856c869f05541a74101820211421a7c0d3069d33ee06180c100424db48a8800e87ab0f542674cf7803a004c1ca8399026933560ec8740999b030c05b8ce9099d1e3e3c790fc8e2f02dc00988b7117a19fe2cc8642832b02dc009819486a7018c33f83530a4239ba1a9c3530cfe1c5c666844900c6138c72e4ccd8cfe1ca60318e6c8e2f0fec33fc06900ce019433f844f08961c5c84690111ef6148c7ec80d302aa068c3e287b70c3618bc3bd90a50f9633dc325471780d21484848467f86a619fc29084e3210e01a422690828cff138c84443e587ca4aaa1fec069211d0fee03480631cc50d4e6778cd5089a3cfc2908f40869f05c433f400d8ad20b048fd91f1087600341fe83fb04de0d4c1a7856b8c5e1b3c3bd45658a7e156a080c7170f0903fe159805924f243ec3948657227a15ac2b280ff020208b43678ccd0ef618bc3e24cf988ce4d4435f4cf7857e4cfa2c4c6e3066516162c486010b0933d6019919099e73d8c0aa8fc299e341642259060832b065404e467f806619fc0494431816e10c2677c0691e6933b6508863499d7185c3234ce98042004c2cb842299cb0e948844ce3803a445266fc0c300424db266ec6e306590c36186863499b7336c6f98de302e237c266dccdb1bce05d470c4cdb82f605bc6f24cd980c6393266ac0631bfd334e03280631c2933460318e32999f0e4418183ee998301940318cc0999b04f409c9162999711347374cc98b36190a663c39d06e9331630f85a721c1330665f8cc11bea01940318cc382a2381a660c065197e018c7154cbf997e05540ab8ee4997f3c240a98f4c997b054c7b44cbb82aa3f2a65cc3ab21f20f2465bc7070f3532d6371832e8f7705540ab8eec8de31c6437847b38f761ecc21787b68e2b166c1108715068532ce0348067196314fc2c3472985661d020d5c1a9035643d2388c1d301bf0b041174045808a037c861448d891a11d4233841d0e221ca2148c4b1052132be1699370995b02ec05c85d09957100c9b645f18822184a2f6c5ed0c7a17c226cc4d90c692e9e0c5875095ef01949428023018d28463be87490a99228632890d490ef14d42a64841883215322fec641033617f40cc48398a7e1562417c32102560d22415c5a10a72163a3fac3ab07951dae02880a48e431c843b547e58a6a153c398c7310e9d1f6e04180870b36088415547d984260a8a3ebc21306951f4e80d8ec3050240f23e8c4bf0bad1f3e3e78e8908ea3a123e7c47908fa3dda3dec3ad0f7a1f6c28187d68f93429432447a38b2e190a373cf091df205c473c430d8efa1b8c146408d811a0c3437387f9075a0df43fa87a906321e8c3e746e785fa1b9a3dec5070a0a21da373c3910106021c15482a30b3607c41be86e70c661df43a486e3154e20bc45c882a8dcf17d430e881710822a9c2a786ff0dcd1ee61c88083010e0c0c59e47b18626047419747a5810602140ce47a3823a4974197430d875a0df45088083010a1ef41ef83d3061a1e9413587b10f7222843d18245174e023c44047b98046005409a808302be0e0c3dc8e7b05023c823d8c26b10911e961e983df0046005409a8083010e1e9440b87b1023a39dc04788388f4b008c00a81350106021c04287a502be2bdc3dc8e77050a1f223dcc7b9023a209a3e4c7c91e363c4c1a882451e2d1e967498f451f463e9c1a882851f4209147cd430d8106021c04287d30fa20c643d2915f071a3a4c7d186f9050a0c3455347a58f4a1f640a0915f0112021c7ad85231eba) (q (ReplayFast.packedGroup 6 0x199e333863099b3165c66c485990b221da66fcba72272334a66cc41108e1334e2d8861f0c8d15ae189856a99a3038404e4ccd885e33343194ccf8dba1dea666c7830e1a15b2665c5330c3242aa313c3130c4e1b3a660c30b0be532f629c85b10f3d32ce18483e697ff49dc2f940ad861602b2456c8ad15812fee02780a497f30c4c19645f1881e17c25d3c5390b62163a508c4ad018d273e0279176918f127c89448b785b60a9245ac301112922b62d88ab8912f186c5d144a1894212b42f74407880e1e6a44ac21705491e5e1c887969123057c4e745898b1218ca446d1050c69222e31790fd0c3618745a448898372209243ac37b06d521ce1cf87de90e300144394851800a21c2426c005109920961d587de903b00a4015827b018a4db2403c2db07991ff693786328fbb0c0415647db8c460eac32447cd8a7218642b541e983d2027a3dac3a521fa43ac04f4795a45a0a32208c41122410f6630c83d910551d7e3da875f0f291f2e87886488f8b231c31a47bf8c2e0f623bfc77f0c691ede3b485d68f6b187c2d386468f67168c2d88bfa8b1316243be47af8a1e1e3a3d3c64d0a5d1e8623481e9154d1e7e217856c8f3b168c02c479785fa0ab20c9c19317fd0306060802e8f23168c853478b8b26168c3bbc7130f2e19223afc77f21f91d762d388aa8e6f0e946b44733800a2072395c2170ac11ca630b90aa8e2f10d42c947158b46329a366d2610c911af630b861d15591ace311875c8d2f040c446468f8c3e33f2246c3f50919079602f88ac832b12dc0f2409581f2065201ec03d0129080601d82008cff193c6674675875643e2339c37d0d99132603e80811a6e12a469a807f1a5649c469493051a7e181c2ff84c88b970b3c35b45c9872a1f6a1fdc07b00fe1f8c3e683fb0fb9162e02782248a4f01f403f846889d702e405d8275005a4db2264c5690b16197224ac4af081910ee16d83ea8863045c19943fb88ca07ec24a875e87b310d431943d58c1e161a1a8c5db105a18d2164c0e501450a5e312861b0c423272114c7570a9e14d461741e5889a10ea0dfc19317fa168460141938b4e168c5fc4113822644520c6c1d3057e08b20a3c547005d016630b8058828b10040a4410b8c9e17ba07fc1e50d79037e08591fe816f0e5438a407387320196326867e80c70774120401f8b9203142e540138d721afa006c6190a662844318400b8ad2037a002c005003e002c00680730896004c293806500c61a243218ccd1ef1004e290852900ca004c05b81a71f1502de0328f52802714a40328f5301fe02dc0328013116e3a2a07fc15701a600d40bd879080e7019403180051c2900862808e0e801b0014669801f000a01942268f88800b007c006844b089a00848438529001600340a9801f089600d401080f70a423f5c069800500e50036005801f004205140a8800c804300840058147028a054c03180ff1cd9051e0058151028b007c03480670f6e1ecc3e284e909d616142cf87cb00b34434323402180b2007c00580630042004c25b814502a2108c3da87b3097e14fc3df8ce90c9a17cc2398cb30ab60f64321862b06760dfa0a2c147003e051402c801f089a018c0108013084637b467d80b7002610c48d081cb0b36064a0a3c01f089a337c6688523089a018c7348ccb08f213a443a4145889a3342061d13d045d01ce0d180f7018646ec35881bf02f63b3a002c0d3000a01cc3bb80c3852e422202cc00b022e01646608063003e01940618e07089a14a465e40c380b2002c0a98cd880b3016466c4073999a030c05b8013099e22dc3654059803e113402c80d320ce14a47e64059801600d4036801f089a01a467890670a52063400580650f3a19c48cb8673003e113401a806700b23f247b4900b00e6068c07b8147084e10ac0a28656831b333433b86b300c616ec00580650a4e148432182291e9a3dac0d381bf02f605bc741818d1e8d08a6005879d0ce2465c00f80f704523f2c14bc1b109d2051a114c00b01ee19c48cb8673006a007c03380590e6e01cc0d1842709d210ac32b900d028b08a438d401f8016019403483d51eca0fec0a98297006a14a482e80d70f5e0f541fd800b00ca01a47b2815301ee0a5c294905d01ae148c82f81b109220d441ce81b5232e05141a682c900d2019c803806300b2007c16d82b30e3601fc03d90191d7a095c14a827286a301940348f6500ce401c02c836b20920afc1a8879f23650fce27c816487ab002c1fd82970a520f541f981530f3a148c0a9806900ce0164809908f2086424415980d7099206c433a43fd85c60f321eac3d507be01a429483fd0877420c227908e87fb030405b8021002633a4187859b08450f561ea83df00d2018c34b80c1016e007c0e7852b0c860e6413a824f00d201947bf8ffd20563b540a982830f4d064e05b81cf0a56064c32143d5816e004c8bb876f23420e6403480630d2e22d214bc0691fba0fec1ea800b01a600d414b83f380d201947bf43e181ee055c069878a87ab002c0b6817b00d210c476a429783460a5a1a9c61b0e6613b214fc1a301a60a5a0c6c01d031a05a2102c8070d6108060bd80cd0125065601d820080731834272400b80720f8403480630016398c006c0631cba018c00680ff8a5238ca006c4490e51002e01c80631c9a00e403480631cc60d4c07f800d0a16) (ReplayFast.packedGroup 6 0x11864048c09193a31046518c8318ce372c230842f2051202614b87fd175e140c5ca4137826e1c0669783cd0e0242941d28c58826f180429890fd0efa1dec3c387590e0e0f3471c8831026d1f6e86885d10bca1cce2949115032d0d3e2cb86cb19b236da0c8c5610ab2090c1278db883170b1417c830b06120b6c2cb8e5503e2087410582510486093c8d085bb0d961f6c2ac860d0a82139408b81290322062c0a590d1082217442f28521069e214401783af910e140c453434f877a34e445d83af0b120d3c6d183a520a10ebe1d7802f0e6621340028d59106d0ebe1d78cb90ff221240f48816875f38e4427885f106a0ebc42a47db9caa1554128824f0b76165c365830b043a090c0f882f906120b6c27191a10b760ef43d0862d036a053c26f85290c261794188859f1aba382c72d8809065a1b8485287db1a5d396e87e80590efa1e1c3718707065a0f346d14e0b9c16059a72ac2f906160c242cb85610ab610842a1824106fe430c12e4e0b9a7222ea3d0c1970ef21e821a7ce0b0c8a3d847e08eb91c8e412c7d6847d069d36be6e58dae9be715ec3094d718726072c0cf47a1832e32fc0ae8d711be625c447c87a1121d37ce87e877d0f0e37cc38392649c8b18ac2c34dbd884236f2107c543041e156a721d2711c56160a6dcc60f0c0236e2715c5c704f5375e6eb8bc89b4348340074297852e36823c0c31d0f011f2e1d287cb154d37d613586c2850f09ac1434cc39fe63b0c141901a997f32fc7158cc31be922ee319877d117635fa6bccd7914d133a62308ce89c7745140914e39949629243df8a4c9c6f12840074e2f883e136c2724e1984fe027a705d04720ae191482d4e07995a17b2701c3a5071137ce37b86e324922a9c54d4ded84d61652162c2c504ed37ae29c85b11601379e0ef82789ae325bc48688f70f4309ac3d04471989235c462f440388e21504201855e9bcb0b5c1e14de386060ab2167c2cf04f5377e9b6800e83bb1394301861109ba427c0ee8ddda50a0dc26edcaf1150207a463d44ff8dee1dd427f838898b31924455829718b1376616b85d09b97372c54c46c78c461b1a6ebc39f16e537561d283ca89431284906466d8c2e19b487e41e984d607a26e9c62b1b8e184a6ddc3a51b75059e5b98ca31882320c23081669ba310046e44dcf86e23736087861295ff09ac57f4dcb84d6328a093c55b0c1e15042a18349024e00ba6e4c31f064200ba6dec397083e36f26e3c323064a00ba6e2c5d10bd9370e70a84e91cc5370632686cb0bd6444c0074dbf954e2b726dec131157536ee1d88b169b730efc1b64db7a4ce003a55dc82f06920c7c01748ad915a2aea6dac131069536ce269850f220536be3d08b049b5b18441b6438b874a1b341c547db8fb636b430f8b649b5b0e943244dab897e425a084c3a5070d041e08381090c252d1e30b8b469b4f0c941b641e9954e0e940f44da594f643f26d1cab50a1e2aca6d0c61918b5367e1d290a69b3b168c6cdc3ab214d36663c9874910ed365e5bb8b07028224826cacb13125605045ce4beb97a2140c5f54d938a6a21026c7cc3f1b17140c6404d898c2e186c6324d878c2e18745b84d838a1e33aa6c0caef0a062b6a576c50315d935fe579850315bd35f6072800292af255c281894890132afc5738aab121a2bc4582850f09a620221e0c0b9078135ee63d8503187135e62818a809aef10042214d758a6a163a6aec4ad1ab935ce12f889f04b104de5ce8ba9178a188409b4d7188c230526b3c50f1acd35be1be85c09adb19442ce86c088771e44690839d087535ae0fd87c58f8a17e46814d6987560f226b3c4d321cd1e7e2d0879e8f6f1d243db4b478c42188c5a34d65996e1922203c3ab080e1f6a6b1c0bb0a3d331e30684db1a3d051e2a28146826f1b9485284d30a1e13bc3258137198d202631081410cea20242774d039a06153a659c64f19651cc639888429ac3082410c802e9abf140c6154d038dfe340a3e4c7c90c6915ae30e856a8f9342a445c46d18f921d9a118c2310da2145a6aec0892611356e0ae81989ab319d48788bf88eef1ddc6abc5350b211f960fd87e4859b0b342ed4d3d8c3634f26aac21b0ab934862d1883c8f7f34843df412d825a088c1a44d53913601440ce4d518c3e2f726a7c2e30bb1353636e87669a2f057468b4d4b83e2352629f855c9a8f165c2b24d458b2e158244dc199113606726a1c5a30bad3506025825a9a7f08742b04d3d8a7216846664d3b887e161269cc6170c3a18645b34d378a86082c2af4cab895632aa69ac5390b421642699c5870b0208ec2e64d318c3a186c5854d2f975a140c5c94d2d85c60f22675c5a319d51046208936c9a5701748e04d29838e0faa693c62b047a14fc2c14d1989a217ec68c4b4d8f0612fc5a64d258a1e33aa41ec83d21f9348e2d385d69a4343f43bd90a509ee334a68fc5870b063476258843e807f00fc87e4d1b8a1e191a68cd0ff09c9345e0da81989a2b30ec2838a189a2710bc3474cdd83f6185c66e4d11880611c2446c88d0665337687e90ab0efa17e466e4d0f947e1ec44794d0d96b21ec44ae4d0b8b3e17aa684c2f904ad3416578850315b933f6125858499f70134071809c99ef105427247bf8f7e2e9a678c5430416156a677c11709c9266656a8507133110462cb841099d316c45d391391155)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x867098ce308da0082048c651036a14bc0a284df08fe03346b7817f00760f14102807b08da03d40d081c10d5e1ab48b6921f19c6024c04881d104ca018438d81c51c92140472542659cc2140472f41d188b6399c24d8e5e838b09f439282af04ce071472085011c7d071613a802903d60d840a540f5819a35bc896847f012a081401d808b1ae205fc03d83c51c52388c70f8e25034e01841fc81c10d621abc356921f11660244157827d01ea196c0e8826504ea387207ad12d01ea04640a591ff06ee38841d9899e812b03346b7817f011635c423f803b078a03dc10281c50d621a54091809501ea4a140b48e00840b0f14066847f007605fc0ab8205038911fe0da80cd1ade05fc32883c508fe14bc24a851b0a7600cc3a581c10d5e487c0498651036a14bc24a80330e9603341e281c10d5e487c04885670f76053c35a84b906f63ca23a5c1a1034639d48968e771dd91ad613e803300b619440da852f092a033403d83c503821ab438d82af0ace1eec942802904ea099c6558e648acf0f142b3453b9ade37fa28dc651036a14bc285808b1ae20f1446a89cb13ae146c6fd853b1bde39a40a0837b134514ee24a8df7091e03348968df10342070435a86d7098611e46558df88a370334019853b034a1e3c4ec447f8a4211fc0d081a71d0244b4781447f819a35bc0bf808b1ae211fc28d8033078a14ee0e0853b0d61146e2908dfd028a272c6fb84e91bde44b46f8846d1d12273223fc4b7019a35bc0458d7102fe0f1420a847f225a14843a58e81038223643568def1bfa1cf424d84e90a3627d430b86330f061c2c22b48d9a25a39f446c8e8582aa3bc273ed12d028a39f4778474ba25a05146fb8ee900660a7a23fc145019a35bc0bf83c51e0a06840e086af243e1d2c6fb8033012611b423f8f328e970f14066817f1ade3c140d081c10d5e4d443a585211bfa11b424d8df907f2140423f84668e970f14066817f1e0a06840e086af243e45b401980930a4211b43a58e8d1d0a4a1407a81649d1b11fc775474b834203f43a54e898a0237e2742cf410a023cea740c1a703463bba73ecf4109d23cd2174c28105620ba20e1c205038539ee8ab86849cf303c426747bb82aa1eec73bc44d1dd1396e00b8e5a9ceb3bf4780844d1be139ce18c83889cd70c441c44e69836a32fa71dc07f00fa3a4a07bc0f71c75399678f84791e39396e01584229c77068c0a8817b007638ec0e14d6f9ade03ac32881b51cab358c2974e399352140c4d24e338b2e1b6a705c05d00be0d62702c2a31bb7011412b44c58b3213126e0c2d500c536fe1a186410ab51cfe09887708c8f18642d886468a2f145c0b2916d0e7d1c8625f84190bae1c842a64db9a14e1e8441e4db784d6355a6d7c5a310b235d423a85d68f430e743d04101820218ba69fc38f1a7d368e11e82588ac30c243278d470be617ac2b084a70ba232b416a825b1adf012c8614d5d85ae03ba3aec75d242a1d5a6acc377220134fe1bb81bc90630374248912a8dff14d437f87131062153a2b4c56920c134be02d92ea99c703e40d0816487430e841e44cbb82ba22f265cc39f117931667b58cbb1c952ebe1d2878e95ff0c4c1d748bd862a0e2245dc44b210d21c61c98168905b1764416863090cb054c0a88e3290a3183c3008370909b0c5436748378dc60c5468c86ce906b0c641cf83549063355c0f882630549205e2cc864f060617aa404d17705591f6e30984e106911e8616d83e68073166c01c855e8ea707ac13d444183a611040c64743871e35ba096c397025909b6328913a807b033c01e420f8b36083a0d5c1a1035501be136806e886f01f43a143e581a60f92005c569086e002a39bc11d05191cce02390c28e030e543a94543872a190a077c0ef247511862cb855a88230c541d7c11d220d0e2e4d7834f8a0e2cd200ec597003a0e5c10d855b0c1e12920cbc63f0be500762cb801d0732085c0c8c55b0c0e1b2a0b3c53f022b18ac11e8d1e8223150420f855881830e4c0e585c0803b165c00e81370182341c32685eb0be617142e384cd117a138c2948197010a338c06340c1826e00742cb8cf10c9a17ac2f984cb02221564306854109ca174409480bd0181044600e85970c9a17cc08a81670c76133409b88bd2186132c2f5859f09be138c294819702ba174416a873304b604440f885550c2618540c88d2f1b5e35e41c5873715fd0646319877d0dc606445538d7e8323016485383a50e01062e0ab81511c09059e2cb864d0be6132c2088dc0826f165c2108d3e822b0e4c32786db0be6072c2658dd907d5007609b8597003a1594127824304a2082c0f8830b1a0e000c210841f0a7e0be418482db09be138c68f86050c2a18ac1de87a1036a061c294814f022a1794868859f1aba062c0b387fd10e2219425a418b836a062c42883af0969062e3fe80591cb60c546d141378b2e00742b28251049e16ec365401d858a062c00e8543041608d419181ee803b165c18482f903160644271859706120be40c581910616000c210841f08860d3c3ed8023003a0c940638cd90c9a0c2c2cb830905f2064400182c505b6132c86585e50f4e167c0da813703e211844048d2f079a376c38186e30a0636fa404c05921fa1e1c38383cd0e0336946d14137858a0b6c2ad8461026e092438090fd0f0e1c1c1e68cc31c71) (ReplayFast.packedGroup 6 0x8561038215005d3a0674089c707622682373c6190dcd286e50d89729d130e7c7394e81874a0e7c4da4e7d9e2221947a94e77a09a40dc2ea90508c3f187c2d883169ceb492493090f89cd3396c272485582de3752427c84f10a9399e1d288bc8ea7181430586110ea5399630786050c1618440f59271038a160a276c4d30a1e13b2198c53506612d2630e861716912d1e5a3862916e50c9e30f832685d3033c1744d29872634a23fdc6190ff50fce0d683f28157123c05542cb81e20b2a262c3030989074601981d09bc716646f14e3b80f638ea6e7c5ff0c0e007c2c384b10952024c0074127872e049a192c3251b9d397e30d8ccc9acf18846b34697802e1a5a14bc617052d378e1c88de2916b166c45a440b8802102a0f1c05303c5393e300860f0c0e37e2725c12f0252051a724cdd51c83493c87e4e3f8b3e349a714c4b70bb5389e2cc90b09c4b0e7c7104dcd82823732711c393060e071c1f74e218632117265bc621074a499465b864a9ab7045c6ad4e1b86f6179a576c4491c3521d611e887495b32bb456c413b827e04ec8b14e1f8a66210270ec1b92146493c6ea4e1b8a6615b244ac59b07220bf444a4dbb8722193c6dd4e178c32003420a910b194b1df441b877a993f40747628281207d32666528c990b62327a652c5a30b4e325264ecc9d194a168465146838d06391a67acfcf1ede055472740cb80f6016c0658cf4864f14e42d8856e821b04341934e11838a0a8a0a6c599042e351c0a688b48f6f168c3db88768d83194436046d18da2175a707c07f23a5383616982409bdf0e746f745e186321dd223fc1fb0e921b8c23f854e85f70bec3278caa85af0b5c2f09113072648940cf4dd1860e0fba2f0c03b077d177e2f085df0c8501a60348dd09c131f3c7ba4121824210fa700c0b9039d038607080a29bfb168c6ab4dfb873e0ec45c2419b833601340cc4afd8b222bf41c342218a5a08842af4abb872a088455d4df98242110a166c4bf05991f762cc82150fb937de1cf81b90fbd37ce26d81149be3193c2cc83030be535661c78d3f00a635626f7c263070d37860dc84d89baf0e640cc4dcd8c6a056433587849897413c1c1d01b07063eca581c6170c36312a508c395042606f2015c02b003604d2033c08900ce0b5450845e38bc63adc753827f1d65286e50d811d160536fe31e864107cd0dbe301861106dd179e32883930bcd36ee18183e6819b03346f04981857226026d6c5a10bad157e2cd855e894b0e5c2524d6f8b461f426b2c0d92251060e0bd924904e2060c0b2466d87620c640a0866c9aa309ac0bd40e581ca0272677c60f0c020db2671c59b042e159266ac49103661c6a655c39307d5178e2f1901705063fba2f1c28505023fb2165c2cb0bc60c3a642c38f1ab10bae15882ea80e31134038457f81e232122bbc5770afe184a249c5751be50b0e24982c323f53216165923a815711240554b3d81ae34ba519c10d1b991e2603f82bb23f51016202878880e3035c03842eb84fe0baa4c0c07f19a9198e33188bc91b30c2c2f980eb04c122de2828c189167166418084c28dcf442c66787fa812b0254373485f874a2eda42acb5f073e2ee2427c3a507622c3a413c82714660ec45294827874a0e7c52248219b76375a3fdc5330ae1102e20584e48063036401847f581d61cca203c1b9080d1f563108d508f772c6c28389a28e9b11342248e5c8e9708f412f47238e461fea358c21b0ac91a5600a8025044a1ac434a4725a14243ac84d47238faa217c42a884f0daf09ac0418087010a023c0af8e928d77086c6a346b5904e140c41046b1802a0094358469587321a5233ac39702621e9207ac0f50ce91ac618082248d5f092415146ad8c0a183c2c046958106021c59e46839f8205547b045fb82a63c8a2b0c5970ac1159e26f8612877702f43de83ba87ab18141ea455b817a02fc2e8453b804e00542114433872210ca046c37b0119146e30086051b7d140611e83010b32096c02282ad054618fc2f985eb01d638ac00c90c2898f186c42c44c3872a084c1524317874a35946ea411b862e046c19741758c4205041d583c902ea1c1225cc0e7113d076e0e981db065911fe2fc832c85f30be411c825e81df171c077446d862a09ac1c6445b86fa32ca1b0c39f21360f2413188b686bf14d4318877d0ef60cc642c82d1882a20da157c0190d7509d606a92aa84cf33bc1984265842e166c2ad42058a06276a0bdc3b106320e1a066c4b3012502560bd8095019906f61bc81bc82f705ec06642018c0636b20e8c0cb00e10716168827a8383128c222418ba1360e7c642417f86f6368a0bac6ef0e460d5c07bc5fb09e103d665b87f4819b3a7c0b78e9680171274005409582ea3e52010c4e30041024e16b85cc8123140c4c0408b8a06255201dc3930335008623f8095019a35bc0bf803b078a03dc102807b0042148424a808b225a053c04881a103821abc8b6921f0e9a338a048ce231c3e389c030848f06ba0d7c7108e1b034a0afc8ac408b819a022c0da83c51c22383465f848f012206940d08e091c020f4404280f3031632ac707847904021a0c36b84c3098e00142ea80971c2d024601d80cd03821abc90f809308f232ac707402188fe03346b7817f011635c41e280f7040a06d4328852f0122384c0d381c10d5e45b401091571c01)) (q (ReplayFast.packedGroup 6 0x1d8c376811719751ace1aa80fd165619641ce87ae8cdf0e7432cc30917cd10de33a8e9486ab2ebc6fd8355086e24843368b76886f05b40ecc31921421acc6cd81d913061df4759849f0cda04e437b8e031796140c28b4355927a0c644c1814117c9076618c90a10d66366c72489830efa1e1c24f86f70e0e05ec7019265056210da0c1c26b0eed03f607e817798122fbc594893b17c60ec46b386f11c4103f60c189cd03b20d5418c865907623bac3be86f71ce627541d88eeb0efa1bdc73986e3063203f42828177065e2b1a32cc61d13b22b3c883811d12790d565958a9d13461e5408e891083b32fdc5908ac907622244337418382da273432c87df14ae2b3476480fd87620c6430e8eeb194e1e3c3be877b0b5e1bdc85286eb02f649241ab8355035a03f40ec8182959b295c5678eeb1ad61dec52f86eb05fa2f9c49e839d1cd5295e5958b2714ae0e7454e8cdd146a0bf45f34a579656429c2d18b248fbf0e4c5fb8b2115920ec4337879502ba045c767465982da27346fd8a571dd61df43bd86e30dee42943758b1f0c3a0c64739838706ae0d540ae82b9035203f40ec8b79194e1e3c24f8183159a2e043ef86670cb210de06c843683071e3c739861d0e8a13e45638cdd03052de630e8acf170a441c6b587df022e297c0da8dd6963f3bac3be86f716562a747208cdd0f2a22f40da8a35022e05746eb49cd96f22c7c4e683b11d4b27642838bd6939b3a9430e862f0f1e1df437b8e7309f23af44e64ea5927a3bac3bd86eb1cd527564ea815f17d92de63dd8b1f963e2de430e8131072e18bc3be877b0dee1bac752924902ba3b3e0e581989d4b24f47528e6b9c422f925bccb1f02620e5c6fd861d0c5e1df437b8e7302ba06640da8873170a1e3c27c8b78963f2c9c7358b1f1d4b0e747674e6b9bf62cac87e87870e0e1df437b8b0702620e5c7209265036a0b8c0cc8a3502ba39ac7524cab85fa376c3cb4be78ca2072c655498187620c6430b8d9b214221cc3be877b0f0e1acc0d386f70dd61c1c24f817b06aa499406c8980912322445f34eeb8c6243f430e8b2a9dd30b8c6b44e4196562ca47208b06963f2cac59487af963e1ebc58e4dfb9dd237ec583429f806e0a7a5d7cb2b16522c1c58f8b1d0a1e2eba774c39f074a2caa0f5c1eb04f13b9e2838bca9dcb12542c249c99d7a272270bc5331c2d3b8e712909b14aa09ac5ef4ee18c3a2b1c57f89349dbf053c7b6473792221cdc54e4edb83720ff24e4c9cd0a062722702c3c9013e0b6c1318e049d83134c27c84ee9d7709ac214421f872a139475a84dd09b6087c106802e9d070b8c70442ff85e60bfc0634b758a0e2dd2054d0611d8641a48338f6d0152416223ec0bb039d11e67418f5505063d6223ac47d1d8211e423a8eba9d83414c2418ebe88fb3b04831847d20a9067688a819c9db3445401d4ed797aa140c5f74ec997da140c5e94bf5882a2fce68c856a979f3b245e747c98f922b6252bcbf517e62dec5908a5715913b4e12e8ed304b13b5612e825900963b4e07490c28ee304c43b84df38c1a37ca3c0c6a7008a067a14ec045053a096a058c30701610016002878083c700140f14e95800a3a5210ac0050429392e0028e4a9abb00146ae40ad800a02b255dc0051575088600282208a1b00142864147800a051a17dc00505f5101600284048aff00142bf4811800a20426e9c0051ba514b6002852c8163001405840ef800a03ba093c005024d077600281dc9b9300146e44dbd800a36f26e3c0051b8d35860028d60896b001425a4097800a025a063c005018d00be002802e8357001484f407786323a241cf898303560f2c07e817302ca01dc2844cbb8dee32ec0cc4a57873e187418a91070cde199c3ef811702ba0b8c0da8dd714ad2c0629a8b009d8b0df41c782fd04263b12767c37d0bcd3b262818be69d8b0fb4130922907dd3af6283850517990136052876b009a1392054c4e901512d365a6862e946728cc942479f8a721e7a75cc64f0e753ade328839323d53ad6433834890db04c44364eb3827a06cc4c14eb1878636fa754c5a11a9d21b625288678c221392002c00510ce140c4364ea78b3642c2752c21309493a8e0dc8dcc9d430e641524e9f8c3216844164e9d83323a6e0ae8e889cdb04c41cb88bb89ca18441a245438b32150a0cac1951cda22ec847474d993242020cac1950e9a398a3fec1bb0ffa03540ad4e998b4a12f42eb458f8b1e175a743d08120f6163481140d1a4e20a92067c0cf1d82037475a40cf819e034481d4e6f8c9e43a42f54e47936e057c5bc4d2b80fa34aa704cfbf1d6e05c47d54b498c362d223c0d09f09c90f1e7a98f73078e3d7a207c40f0f011f3e3e78e091d0e120c7c040cd819a003a6e1c6310efa1d64416827f0b2117be26685ee9a6b076415c82708faf370c73745fb8bf6391a1f6c3950fad032e0a980ca815703fc89a836c815302ac1f680a88b1f11d42c74c9d94f618ba21ad10b086a34d21b2c3651c19326664c8c9c8ee30de43b84e9786fa030274ac61109b613746b084a488df12ac2374e938c0a183c2c14e918a062802107c63f0c820c042f583990c7e190410b820f0e551bd61cf86f51d11383e06c8e0e9d1f085c1808d450bd6083e107873b07fe3842746c0830545390672083ca937b3a344de850313713a3628285071711) (ReplayFast.packedGroup 6 0xd7429883971a0619b64b18bb91bc228322b9c3790d021ccc12b41798ac605e21c5d16309ae13c20bcc177169218bc3be86f702f2209c1c7837d0ca215cc3d0838b076249243c784f912a619b462247a18f221e846904827969218bc3c38707104e33dc5a488638c5e1dec372877d0dee26049248b9d1b2a3b045d441799692218c0bc8b6d16be216420c8b3a82f30df4317877b0dd605e44b88c61063211741ce85e71a2905e61be838f0c5e1df437b86d302f222740f890dd0513182c6b641798ca2314c4b18a8902820c641358983071a0e742f383e7141a0b6c0bc828890c72d2431787870e0e0b544318b6d123e291458c8859113a0b8c20a81f107920ff443681b91d01218e317877b0dd61df43ac8a531d36216444e853508ca106c6b4893110c63bdc5d14e9b978a1e1c383877b0dd63bcc5294827a1fa1df43ac87910b46213c6db882699ef3bd451f466fa1fa1dec8528617130219ba2a3c5310a8a151c2a687df19ed249674d8d5290a718745cb892510a63bde18c85e109ae074a77acb1305c64992529ca5311f2389453b4ef385c60e7c1e44ef1874a1e4207bc14101ee1172337c84f0cdd3ba67788507135e26144e18ee914313bc65c78c3b14ce3ba459a4eef8ec621dc77689fd0a06278a776c5050a0e3072744c3fd147d0f1e0a083c69a5335a4744839f10e605cc4bf8e21119d041605c83c31a5100ee0e58d71020a00ea75cc11903a514f675c89ec83a71bac0a0845d06b2074c15f822f0d7e195c29e84d50d9d2d465a88503166d088e4258ca9022e07c4272860d0ab90846098886d09ca088c1084eeb923632a44854ecf8cda311a75ec37d071e084c17e87011cca0a9245bc9b1142a261c67f89c48ec71d8c28388b69d73141c6064c299852141c5044eb38c0618346994207894e17320e2c2070389202655386e90f0e18cc30e861916ad1f761cc809b0fb90346068825a840f006410388089d1f2b645598a2919fe2a824ecc39b0f450b566e88b5e80c70c24130825f00c60b5416989d89a97252c7128c1685f7352c55641c7817202ec0e383c305f539ae6a88b8e9a9729140fd8b5e9a772e2c28389be99730e542cc88b304260c043528c259cd60ab2395cc2f166629946b48b8c81c71664180820f0e56085c07182ac91bf309446f4c1f935a141c5994a858b323a3a4e7c9cf0549290626f8d4b1951084610881aa82df21cc0b78cb891133b546a4408b8116251a3f4c7e913ca140c4ff47e98a0e141460f47e78a0e251c4448c3e8cc32e4428389c488bf290458a8aa916422dc211bc23703de10e469d8276876f32245ad8a851ad22ed20f9cea51b0e3a5c2b18313109632a47598633008207c43f48a15130e1f9c4f288e3143a1dec3c28d4903e6046437589f3082a11740a083b706b208bc35f86570a7a109c26a845f0cc13ace30e850715fe251a752cb370a0e26c274bcadb0a0e2672739c41f063e1f7a2a1c54311664c140074e119c820dfc708823704b139ae022825a9c8f30b42838a0c9c830dfc714c04504c138664c98503132d37d62838505165d345e59d850713692c3e51d8b5916be185c319877d0f0e1bdc3838cef02620e5c5874b4b9662140c5a54b0f961e2d7c42783cb1a2e37d2703c507171537ee30e8aff0a0e25026ebc9ab0a0e2cc269dc0c51a75366e2f582430bd205142c248258756366c412878e9ba32ee46468a891ad309ac3924cef99de2d7a412c5b921421e1c3838d9b093e20946b481a71ac936ee1e18d41817208ec6b94cef961e2a8c5908a3a81df03bc0b54cbb828e160a2b3c5550acd22d610788b49963013c029819e994f14fc65884011a3d27be607850713dd3096283894297ef086c0de4bef85fa3ada3ccc59b1141082e10e820b005d1c6638c87990c952f4623e852e975f0e5c3654b858966073c29741678b2e04440b34ac38a0a141c60d43f19586141c4c840e387fe0fc40718e06847f18ac2e3823f0b05273e4e782a896f3205c6f88d5d1b752cae1848eb8964343f43c387070efa1bdc1d28da51c32499258fca050a0e3092566c50318ed295e00b91a08337066c8d0803a93bf481400749d98c9e36fc2f549d586ba0dc20cbc641032d273602384e486bb0c741ae928502060d123efc1330fbd25562f6835b04b524de02b8d40926b128c09049338a1e3392488c50512a923568bf8dde91870ddc39f489190ea33bc51947df825600ba3d7c1cd06f60c1c0b5476393f2140c4ef46f18a0630b2359c129005d19be5d98745177119661928ddc8ae7185c75b85e705b60e74317878f0f06142c3348e2904d913fe0e68dd089cf2f4428389d286ab0e745f341d98b32230c858417782ee03f61aa84e701fa43f43be86f703b20ec4739815f126a19b45ec41d991aa19b44e540fd89ce03f40ec835509fe0e744ec861d127a15cc37187b108b62b3a27fc9d9063224f45f2845d0dda1bdc739815f17e1116e1c7845a89cf0d543dd41d986aa3a943dd8dfb21fa1df437b8e731c8e43f43be86f71ce620940ec81b902be24d21aac35501fa1acc32c866f21fa1dec375877d0c3a05b43c790a7093e0c641ab86f11d2e13fc49c893311fe14d4273856a89ff06c418c86f70c3a19b409c8bdf158a14d445e84ff0a2d1bc649b866d17b5196632c839d072624f40e58e97159e2f9418c814108ba))) (q (q (ReplayFast.packedGroup 6 0x1f140ff81f706560cbc06182c5057f23cc51f8e2514e1030e31a877b0dd634c46ca892b1626217442d898306b2046400882bf01850b1600082c515b10cbe20b85370a990b161cc81170c6a1e1c383877b0dca1e0c385877d0dee1d2414f891916862da44238845166a439408c861b16da106425f8b4d1082115c2d685af0bee14dc0ab815322c613640d984ee853f3a740da8872846f140c63e423395b218d43be86e30e92212c1978b590bf2210459a41b19766313c5ac895d02821b1c64640cf822e000456c86350ef61bac6b587c503fe0cac0678a4d11e628fc538839f08b9033e0f8800106fe05f411b83990f4a0a4c7e685290a4612d40a7906909163db40d8805d1b2a0dfc83386350f0e1c1c1e684d905b60ad472080cf1d861214119429382da06d40cf8199008a1de4726829f1ed905f6000829306fe0b146d8817d03e719344ec417d80020a4c0f982c502fa14fc1bf86350f0619a41db8ea50f760fec336856b134119b6283811d122515ae4bc89a507fb12fc84e43fb911a3cac0f884e30ab90ede31a877b0dd61df4371861d06262fe44258a4103e2045c272876b1daa3b0c11380ff03020d6466188cf028225fa0bec6bd0c5e1e1c383856b06fe0fec795817d131e141c558417d8f0e1c1c1db850702fa2b6c1fe8a2687f70dfc2718d4920b208740528ec3090e0f1a162c1f30526158c16286350efa1d241fd87bb1bae35ac6c98a3687f715f4654884b0c3a18d43bd8dfb07f50fc65518d93153d0b16000829303e61af4317877d0e920fc41628ac887e319e41f843fb80821bac1898e0b11ba27b41fd8eb88afb18d43be86e30e9214d45fa88768ad72a6c5548a2111f63b6c4c645458e2a2b021dbc98f133a36744cf41f380020a4c1bf8ad903e618d42a2877d1a8e04dc37181f1014a0edc5fc8ec3135e023c59a45458c6a1df4371854483e70a4c273800115b218d43be86e30a8a1e1c3838ee903e515161db8d6b1a1a281a1dbcd0f13090a4e13e800106fe0edc2e98599060219342f985eb1b6240f414d85290a42133470882931f9a41a444f8d73203603640d38e4d0afa01fc158805b246a41821dbc7010a8a1c0467181770ad6213c3368791076d151600085450e451d4e08e89f11c4a270a2a2c6350ef61b942a247018002338c0bb870115b11c8e1868ad88ad714d431a877d0e921b8c6c98877082a34642b58df513491c0635e862f0efa1d244cc86799b2619cc4c945458a8a047428289528ce71414569466fa0b241842249066878f2b6c5588a9f1b3a2b7a02ac37d07da04cc17e83c724e201522b9c6751b79151650c88e1135e27c46b389fc8a3741dc72c844b20e5130e4a2850711c10f1e380821304ae011486187d901721d4a1ddceed13c50c3e31e84c2846f08ec17982588003000411b8ebd0c7a3b1211bc00114222d2431887870e0e1df43ac87490ef6338c109823710da03f42b183711dde1d8c20d8419077622e42328535061e14144dc898113d10c3e37b807710a508de000821319c60abc11b88b3060249c47158954846f000411b800119c614ec20a8a1101fa084c2b1830f094a399428d859f078d146e30786050b061604124806901361f621e3c6350efa1d241e3851b10ee213c8538c8e8a3715145b443c796922d341dd8877185a19bc59843bb969230ec4318b34861f10545a486310efa1d24777423789c60fb202ac2131c521f62000c0010436159431c853f1aaa0c3c1be86730f7a146c0838055083e08da187c001043615943208bf71a8e14fc6aa8023905e107c2108237004a021c05a80bd061e008a11bcdc9046e00ba011c82f083e10840a5802f010602d41dd86750bc6073c39187f90f520f1c3ff40018ae6008c00045738002151e18e862b06f208f41b683bf24ce350216ac61109ba136c6b083468003000416a838f06fa131e65983091b750b565a480fd0c5e1df43a486f7058a0e5c33a81311d2a139420a8d5302ba0b5458788590a9a2db458985f91c050b5620a8b490c5e1df437b9249169218bc3bd86eb05aa21644b88c611c4a2f12162c563058a0dc66eb8d17098e141c1b88b08898f269c4d789a50832131a1b8c5071226387459642c5969218bc3be86f7058a34ec1ae83710a0e106442c89c286e339ac523435d938e141c5ca42c593022d24317877b0dd60b546a585070832216450c41eb858a0962000c1eb0002008e18e862b06f208f41b6857306e100060f5831d0c560de411e836d06e20e74000917f06ba4a1432c83970046043c6c4862f0efa1d242a383b7976a257c6f08a08851325d45e38e2518c907ae0f580011b0e18bc3be86f70512045c09883051d4a24442828ecf152e31946508dcd063209ac0b9c17307190a261be82890cf10c1650a89b1130e354450e41eb8002361c318877d0e92158c1db81eb0cea04c474a84e5082a21dc1828b6883d7361c318877d0dee22dc0f58b1512362dc43d0c3a51bc115166c3830590c632820f5c7e70cc105e61cb8db4800305e418e862b06f208f41b683710ae60c1418e862b06f208f41b68371073a45fc519912d250a18342988545020607ac1df8681018a07c487e87910f1e1df43a4936d0a9e000427b8c68860b0c743158379047a0db41b883050ae70e3c1ae4305863a18ac1bc823d06da0dc48bf839d24ce0c142b981f11466) (ReplayFast.packedGroup 6 0x95c02282a304c61c9455844218ae210bc568441f8b320ab436580450b750fee55c8df712110b16162857d076f23744f68e25137d0b164ca898f1c4a234215fc62f0ef61bac3be86e30e922b6415f884b08821d4c1494233827605f62cc821306020e54156864d0d960ef400785430a2104ee0be837f0276085c0048d390c5e1e0c3868233058a307c17d8aa91362104448d42c58c5e1dec375877d0dc60b141db83fb0f6224421fdc9f3138a389447143b7957a26746fb890a858b085c317877b0f061c3417d865d058a32a442589ef03a6237a17dc539086a168474f82630ade0b6c15182271bb50b1655c89091bee266a119cd390c5e1e0c3868ad904662c944d78b6116d224645a1842f075e2db42fc868e8467212c08b83b7088200e420a8233058a25b40d88a14858b1e0c3858dab09cd08ce4a281b113c505f609d821702fa075e20f842109c6075a0bec395105e05f40998eb48277002469c862f0f061c343be86e301fa08cc09d83c705f60afe503895d0f622b6209dc00904660dfc07e8d390c5e1e0c386877d0eb21b8c3a483fb058a0cbc45c887708ca106c09d8b15155226c45a28b631236046c2178de104061fea09dcd390c5e1df43a4887708361d6423288b9065e1e1c38387850cd61e0c334870d1d320afc5528917135a2c445a081f7037243946f0811d079a056415a813a87f718bc3c1870d0efa1b8c3a48457117221dc0f88481090a0fec21787fb20c2089c221801b1da50fee1fd8ae4890b0fec57c44818c5e1df43a48d9310ee1e0c334870d057e15f456b445795b2212c1db83fb20b235dc220842f20c11106507811d12c90fee65484150a962fca1dbc9f1023a2532119c0fd001234e431787830e1a08cc1db83c796b62d5c5ac8125167d0ede07e8d390c5e1e0c334870d0efa1d2416283a790ee364c59b82bf16650b165b08b69168614cc6898b6c846703f4004823305f60b12195cbb1176a04945cc42fb9a7218bc3c1870d0a7a30a40928b1e858b281c4ae8df7176508ce109839501fa002469c862f0f061c343be8749046621dc6c984151d6a045c1628b87172204945c642c58c5e1df43a48d93058a304c4f28ea3128d0b16317877d0e9221dc6c987830cd21c3415f8c0f128637340dc89e0857f16845768dac846703f469c862f0efa1d241198bbb053f387c5c742338efa1d2411989650527387c4a242338ef61bac712877d0e92315470f8c10845f19342f742238c362d1a110c62109d908462b98675042104ee02e813a8407017c220414d841e05320d6c1ad0a2d075e2e48aba8363187457f417d8b920882092c6250f3d033e3a48d6b0a6a21dc51c84150c3620da061c6350ef61bac6b582bf1499004e67f88e8801305f4000837f001200740098db100e6007431a877d0e92000406180cf024a00740008cee824b05dc0eb830c819f2d646b58a3e818736c40398ad915462a6c45c83bd05f60e9482740138ac618d43bd861d0026212c65480c30afa080c0928503019d049643c8c0d03a62502067c00102fa15f4654884b0c3a0dfc0048db100e618d43be86f70ef6158c6218cff100a074c47740c38c6a1dec37580cf0361004e004817d00020dfc6d886350efa1bdc3a48ad901fa004c558807319fe289a009cd93120e08cc570400982fa0024000822f0446004c58485031619004e000817d001208bc1118ce3018618d43c1866900262cdc51b8d4f0b462cea009c17d001200041bf853f045e0fec08b86350f0e1c1c3be86e300260494553422386fe338c1118ca909c610840f885651da6190411d87810526098485f8fcc845f002467180010c6a1e0c334822f15362aa454e8a9f07fa2882117c001018600241bf83c719c618d43bd86eb0efa1bdc2818013045e23fc7718aae845f00041bf817d156a00042718ce30c6a1e1c38387830cd20494117823311d20ff4775423382823b7a117cae507fa28a2092c1f10aca19043c08293100e0982009cce31a924164240848720ce4304761400982ee030c117812503ae00245ad8b3f0c362cc45a685a316bd002600080c302ee08bc09281d70c6a1dec2b1861d1952004c004820390ae249c0e98b988013158c004877d0dee33fa0e9c0410dd60c4c7058eb8801323bc0048a6c802732a430e817703ae18d413e8013124e00245cc4013995207c430e86350f0e1c1c3bd86eb0efa1bdc1bf8835073e089c702400980821dec37583131c161df43ac81190282074c1ac80090a4a1c44009820283af18d43be86e30e921dec29a88771172364c2be841506563464367861b16590496186822e81f7045c3bd86e50efa1d643a4816d0a6a21dc45c8465065e105402184e509a21b3c0eb80fb024a1a44329805d00c213c4411422f8002030c1178abd0a8a2a6a117c177045e000431a877b0dd62a8c4838e2515c108be31a877d0e92030c6c98001078e030e00086350efa1b8c0be837f15b2030c29f8ce307f6045c55381f1045e15942ae8d950c82354c3bc8f6c845f1e1c383877d0dee07c42b28641053e0a4c7448b68818705dc0008ad90c6a1e1c383877b0dd61e0c334877d0dc6158c11980c31766313c4578b5912ba322430d831319520504872811f08ba0d641d383a903b608bc3a086bf097a1ae484e8202818700040be817704662b6431a877b0dd61df43a485631ad6)) (q (ReplayFast.packedGroup 6 0x389462741618f0619a40b0842f035e0504479894507fa25b20b0ca7118ba0ff46084159886e04c41cb892509c9048e10d8210801701dc0048d390c5e1dec37587830e1a0e64091815916fe2df45bb8d97124214e40b0837f155e0c4c313835909aa08ac11985990602007413a8b7b00161bfa119c0fd1702085c17d41618426084407e4159824601dc0048d390c5e0e643c387070efa1bdc07e82170b360d82091c077001234e4317877d0e921dec091813b02b2058400e82330a7209bc2178ccd04ea16c4498426f9732364c5c342339a7218bc3bd820f8cba083c55c4161801234e43178077024604ec0ac837f0f061c341db831304661f340b0812509a62eaa0b0c161173d08ce0048d390c5e1e0c3868077024604ec0ac83b70ef61974107c92902de2e6a0acc7830e1a1df43a486750262084c0be821f0422105443b832a827734e4317877b0dca1bac4958d95173a0dc45dd412380ee0e640048d390c5e1dec37286eb0f0619a4386877d0e92048c0ac837f02760c0400e820f0a7209bc119842f1cbe16c448782758dca1bac0a084f101ee134c393426f8efa1b8c5fc81f1083d08ce5708d9315a1083e00e82c5003a34e4317877b0dd638940e9cae30afa313209dc0091a7218bc3be87490f061c34334877b0dd61b9403b812302b20dfc13e86e30276074c1a7831317f2382c0f882fb0f8220944ba41d38276002469c862f0efa1d243c1870d0cd21dec37586e500ee048c0ac837f1a7218bc3bd86eb1c4a09f40b0888f1126209463241618a7218bc3c186690e1a16846d682fb0ada2d340f88217089221ec606413b8012048c09d89671b3a25aa09dc1610012197469c862f0efa1d243c1870d0cd21dec37586e500ee048c0ac837f03a62be409d8ad683a71df4371877b17f2074c876413b9a7218bc3be87491b260e643bd86eb0f0619a425f85db05b6050c10b859b02750586004812318ae367462d4159886e04c4109817d09ca084420a887702860564092842f12be0e7c07b415998a230342d087d08287256c7128c4c824701dc1cc80091a7218bc3be86e302461664180817d06fe2b645fc81f102770a9415686a51bb5048e03b816d001234e4317877b0dd61e0c334870b0efa1bdc371874902760dfc56c8bf921da010408d8159085e06bc0a08143024625144b68161097e19dc2ed827508a906be3bd86e50efa1b8c2788d191aee056e0a78f6482b309f462e8c110fa2387c2d582a7213504ee3bd86eb0f061c2c00484370262084c2728211082a046c0068c27189e36ac644411b98aa38944b24077801234e431787830e1a04ec03b837f0466083c2838b09001201dc09d82331a7218bc3c1870d06fe083c3be86e30e6e002403b813b046634e431787830e1a0dfc10782bf06fe046c48a88eb1ad623ea08dcd390c5e1df428387870e0e1e1433587830e1a1b8c0dc8de1079a0b6c15a8a9f023604741d783330ffa056c0ac85f903e201ac0d78257044e0a7c2b8842f085a20ec137429f947a35ac5ab420f9a7225e44c689a7135a26bc4d1820f1ad610bc29c89ab0ae215b42cb85690222110a119c0770466141c14f8ab10362248a1dbcab31572049455e429f80ee08cc14f85051dc10d3e485812512050b16484857d12b50a4e3be86e30ef63464313416f9952074c4254077801205bc03b8293057e141c58442bf9a7218bc3c387070f061c341a785071636244c5968b330372049429c83cd1d4a397c32682db0b2e342a149c0770012269c4d689af134614e472f85b1136901de03b816f0276002469c862f04660a4c5ba821b001234e415f859708c233c472785070e5609e45238b8704d610bc81542bf8c5e1e0c38685070cc22e340928b86846701dc09d80091a7218bc3be86f7046626dc67f897a80ef0b1415f807716fd0b1615f89d284670afc0048d39053e27044dd853904650a7e09d82bf00120a7a15fc0091a7218bc3bd86e50dd60b1415f8b9d125636541b8c42f01ee13cc27885f7199a19145e242bf801234e4317877b057e01de0048d390c5e1e1c383877d0dee141c2828076858b31544b28e2517750afe37286eb1386238450789f1085e03dc1d58a1882df05bc1b880fc841f26c44d38125135905ce70f8b3482df04ec004816f01fa0a7c1078e071a7218bc3be87491b26248c317877d0e9221dc20a8d930a6a1bdc2f084d109ca045c18c8a47170e09ac0b98dcc853f34e431782938efa1dec37586f71a51083e69c820f136e26fc4e089bb0a6a08ce66685b1138d083e69c862f0efa083c07e862f0efa1d2411988dd1b26235a119c62f0ef61b94375877d0e9208cc70f83b6846714e44ed842f0282397c07b84f309e216c42d983a909ea146439e8508841f1d244e88a051b2627820b7c0091a7218bc3be874902de2dfc5dd829f176505be69c862f02de1df43a48df712ca24e4149895c82df1df43a489d3141e281c70f89e28277002409d8599060205bc1078217055a32e4720416f8466002469c862f0efa1d240bb816f057e0b141f88421122a385c48b44219a721042162c98d135a385c4d542bf95b226bc208891882df04ec0bb823306fe002469c862f0ef61bac15f82c502de07c444e880915c22adc1fdce25120d05be317877d0dee0fec42581b10afa05bc49343fb8c5e141c18087830e1a0fec29c8421044e) (q (ReplayFast.packedGroup 6 0xd2c3de860b0d820b14739832b0b390b1601a82c504b907e60fc8a16858b00d486d860b0d820e3c3078d3f0ca2015416283e705a60f0a162c3090aba167201ac2c5061200d412f845b04120e3c2638e0c80cf1f3c4f38a69184209ac0af8f44806b321427182c5071e01543288c8506fe1d0c22d8309052600d4294839d04be17b44518067032a11d45ea8bd706c21e3a1cfc475187100d611e8034858b015410d82c4871729d454c437fa36a1a62108c4751671064e108819284673724119437181fa24ea1b6cf891ef2120c745436197ae2f342878bca86b32ff45ee850f17d10b6626782d9094e16121a7d22906950cae184826085df1ee45bc406d81aa0bbc957806c86271db426742fb9d5e3b342c68ed0858f167414d42c588e635b201ac38f063a18ac1b6831d0c562752019c035006639fa108c1bf04210afe71e82831c690aae19f84e50816180c3068443048a347a153d0671c9a113c82c429f913e430c099834a8527194427f4223929e25dc111828b8b461b42144c97318c62a545b7814108f109d6902841284df3934833844d20c108ce3ef8344845709ac54642278c4232f2108c7b3180d083e16c852e818b03141e141f98a0a31ea0ebc773082502de0eb80b68327064c60141af999e18c20b9c9c902e607e40e98205035e32f428289e8840b302c28289da83f3140c2838a0313d632f44fd41d3958627820d7cc23179a32f460d4091835e141c04841af92fa141453141738c362c0c282820482df185c2d18dc282c31424384846682b71664180823d1849056673388550519050e0f8828a827f07c43e2413b810e020c15540e399c6038a094c1291c3104b629684608253141c33941279dce272a091c12f025214b208dc26b0b62355a088c007001d03ee3fa844b1c99033e16382408187165c85c4077825a049a035cdf51c71004e2d0882b08ee175a005c4372565002603b80091a7218bc3c186690e1a002c0098b0716462c9407e812306fe01ac51a8ea9003a2c9a035c217003a0bec5934013801601dc0048d390c5e1e0c386801306fe030c03580cf01f62c2c092842f02222c5207dc0091a7218bc3c1870d00ee002c009837f018601ac06780fb0cd2046c21781110016030c03580091a7218bc3c1870d0cd201dc009837f019e03ec08d812508bd046e51c8ea9003a2d12088c5970222110c83040fb8a7234e410b801d05f62d1472f85b116e1033e1bf8d390c5e03ec08d85391a7218bc3c1870d027610bc2b8805f0e161df4371877b1cbe16cc2da81db045a45ec067883f122a050c20a8d77212e114c06b91fb027e056a0a1cca50c5d04ee59f8d6b1471046e29c87830e1a1df43a48aa1102a204c5518a21085e397c45c832f03ea07f42b885b5045a1afc32b84d706361dd207dc37f1a7218bc3c186690e1a1df43a480fb023604ec20a8d7710ee2cfc2178da900e504ee29c8ca482371d241f840fb9a720e9c1e3406b8186002c03b80091a7218bc3c186690e162c4c5a1806b01f628fc08d801d16d1046e6a785a716d903ee42480fb003a10545b48dab166901ae69c806b0c5d030e0058077001234e4317877d0e92030c5b08d390c5e1e0c334801d16c62ccc3e885a316cd03ee2cd82170abe00e469b8541025e1aca061cb6116ae364c599401380ee002469c862f0f061c34385877d0eb21d2421b81310246139420a80130f1a01ac43b8b3f078e425c0be8a3b166211dc6f6406b8efa1d240b98b5880272d5c43b8b60801701dc0048d390c5e1dec375801300d60dfc0058aaf16fe2df46cb8313195214e41ac81f10526089c76a400b8012002c0098d390c5e030c3bd86eb0efa1bdc6b48ee311d9030e69c862f0ef61bac3be86f71dc624e2035c12301f9004e0058077001234e4317877b002604ec035820f018603ec00e85390c5e1e0c386842f0ae208ac02f8ccd0b6604943bd86e50dd61c2c1db892d10c2293c313814101ee32a40fc829309ae1354279865b082a079484b84c1172103ee09d85391a723334217837f115a14e469c862f0afa0a4c4938d770282056a061cb870a062e5a035c62f0efa1d2421b81310246139420a887717622e6429c8ccd0b622ee2009c07700260074061811b0a72002c0048d390c5e1dec37587830e1a01ac0928e5f0b620a22035cd390c5e1e0c334877d0dee01ac2d08b4d1a9e2982035ccff14e5004e0ac837f0186046c29c800b00ee05b40048d390c5e1e1c383877b0dd61e0c386870b0efa1b8c0a1842f1cbe15c42d985b500be089c115801307f62fe4876829303e21054229806b04ae0b6c1e483cd0752055c1f240138c5e1dec372877d0eb21bdc3a4887708ca0cbc2be80fb0026106c6e68141036e06ec1c541438efa1bdc0a1857d1d1d0566061811b0a72002c03b80091a7218bc3be86f70e9210dc098812309ca105443b81431cbe16c46e8414399fe29b208dc0c3001601dc0048d390c5e046c0a1801d0cba18bc3c186690ef605640b0816f12ce23c484e84bf128505863c1866915f228b484e84bf15ad05663c1866914de315c84e84bf181d050e317877b0dd61df437b81d3028615f47128012828719744ad816f15e9046e3bd86eb0efa1d2421b81310246139420a88770285030e0058077001234e4317877b0dd61df437b815906fe2b64061811b02c200743bd86eb12ba) (ReplayFast.packedGroup 6 0x208433e857705fe096a067c6030c1a136c0a48eb3094e1602052c0670512021401a82d5067e0cd419e813302560ef441080a50a3619f40a3814909521f6c016857904f20502042c03500ce0a2416a808504260e5406784e3069218143078e6502ea0f543568d330492063c1878b8482eb10041558d1f0c7a092406840cf810a084c1ca8eb50266019c19a851d105e0a2401a819509c212a41de8821001e118c2bb84411976096c30a80cf02833a1c0fc40cf85b6098c06741379abe31b2067c2ef026e09d411180cf08e2050458b8345136606e41664085851200d416a8175077a2084042832b843205e41cf408582ea00d414482d509c60ef4410832b0c7e14ac417814b010a255a195c39f055712545e8840c82eb00d4033828905aa065415581751d6a102c31f843f095e2f420bac03500ce0a2416a819509520ef4007882105560cd4270857704b633ec0ba42d586e230144eb8b8318122ca460085a3080d05d60ca842505aa10840ba42d588422522162c8e512e624bc74188f6855f096c1658584851300d4004427584ea25ca140c9b30a0e2ce2111c137019e09d43c58b6b0282317a067c96f019e1ddc4b0413798ce25dc0a08b72819f25bc4b985a312ed02763018cc681130dfc1958dfe810b39641be8fd280cf021403386410c7e022404e81370a760a2415780cf0c76396c19b862d080904de10d81370445079e00488208187227c12880c2810b079c01a8067077a0e5c16a8009010a020c05a88210fde073c0f642419936408a111ccf111b2430c06741e780ce0d04044809d0c7618fc32081330c5a236476990c3019e13840f340c3899a17ca04ec03500ce18fc044800910420ef4320809d09c60a241ca863f0c761904061821b066e366c0bb85c5006a137c2068493083609ba061c035068e0c840a583af0481027601a80670112002441083bd018605dc04e82d50446009c05a84411a3a227c28d409d806a18fc0618177072a00241cb863b0c820ce41a081330a3a236476990c3013a03fc162842309c20a042f242c591ee25844a4841907150a26025835b1982430a119c009153200246518bc919fe2dca108c77303822f4422240b7803e00241de82328113022405b40bd8c5a184a044c0670c82022435881768113022410c820900ce0d0401a8395014a18fc00280bd0972227c123835b02d314bc0c78ee4817b00d40338395014a02241a08209043608640028e5b00ce0d0410c8209000a105410d81f1072e00d40b440a5801202f405f84368113019c31f80350112029402590c506b6395486140a5801220841de84e3068e0c840a582108113019c31f80350112088c09980a5218648a4226422390ce0d1a052c00910420e541de83970266147405284b70846088a052c009014a0fea044c067006a00244108395077a0e5c04484a9058a0a2416ac2d509c90a260a7922b001220841de81330fea430c0c784eb01d239dc14442c5858a12dc111814f084714a43414223844625ba1a2c9a51672244c6f08b088503124c769423390421d320bcc4010845019e03381790436084c1408219006a08cc1de8009104204c4736834511361e04188815d075e25bc4bb88f71bd625a2119c1790436084c03382810432082401a83bd001220840988e6d0cea08cc205834511361e04356831102ba0ebc2cf896f12c22c0447b444f8f4e358c88a85fc869f068c8a740b7803e00d400483bd016d0a7e14f834f089b1fd472a417982f2019a1c5d01f1fea0a0c763427784ee0e2c83f418392de25844bb818311ed0f8672c8fd31ee60f8479744378b9a10da220c089010e0ef446088211d0d10de04383bd1182202c46688c910421d92216c6030c02104a210cecb20fa120c839441f817202ec2e7441b8b0a0b2c12f43ed897e421a1cfce5920fa113483b40cf84c2033c12e434b9882023c50f434391e223d4477875d11f10a0634b814a84ef408c82082811d9509d65b7814118c505d661e8c15167229a46208b9305c605d2033c067053e00d41e080091042413a05bc82119324142033c06707da00d405b84e302ee09d423e852906e6002490683fa84eb00d40be83ed0a3a02dc1de800910421a0c4b7896112ee25cc29a85a30e422522120c00912ad019e01a806706960d1445d81f104360c8420a816982960ef40b4882104230ebc4ab4169969221ec3b14067806a0ef409584e30a3a09d423e8e010a5205a4923852b1b42002413b882100ce1e8c10d8d49217e0d0c120825680cf00240bb82c5095208444ab8067073d09d601a8009077a1474410868307c9075e13a852f23be075a13ac1c104e905c61de867d1cf61a2c34381711d010fee23a83f193ce141461043e591ca141c4a4406780ce11d40a08c1487930c641e3c26b0b622bf2111c22312e50ede7268fcd02aa3db21d7c5fb1ec10ea600f83a8863f138c0ca4241863e09021d4c19320d50e9e5f3868d1bca485a1c7c1a103461a148968688857f0afc6f4406d856a01b21bfce7d06fb055c74242c586fa0b14225844f20e90df68388e51089a41b2177c2ef1c29042e04b810a86c33f5c72e81551ef10d3e25c834e806b00d41be8eb70bce1cfc94841ef84ee07ba01ac37d00690cae4328e1485df3e242278f78858b394c2248e56806b0e3c01a8293053d0156177867e806b0e3c02a803521b6))))) (q (q (q (ReplayFast.packedGroup 6 0x3d4317877d0dc643b408b8d71033202843bc812b0112252a095c50301122562091c2371875044605b80090726072c04580f500120e4c0e5865108761874317877b0dca1df437190ed022e35c40cc80a10ef2044460e89451ace3042088c5030112254a07ac65100022b6421d8d7e8117000407a861d0c5e1df405b80091b02072c1c986e321da022c08b8d71033202843bc808881eb02dc07a8393001100e62af8123007103ee21d8ace81eb165c0c840e981d20ab2067cacf097e2b7a05bc009016e166c3cb844705fa338c44a86a504b502f617e8ce30b362284201801f022102de00485610002027405b8adb166e27940d88946816f02746c3862f0efa1bdc2838304813b0004445877b214a02dc1dd8205013a27a46c189dc813b141404e40b791161e0c33485031392141c4fe8d6f140502964e480a50776074c69e8204814b141c2818b4d13f616844fe409d965e2b4c0d8893e811f137c05e406794d62e5461a8ea9187500d65c48d25170d002e36291f71a69000600580350a8e0002011d06120b203ec3374001804600043b8806680ef02d48614001806a000403b821b016e008c0338a1112ae04cc0a08209035604ac6b08de7068207c4401831d02e2023c326829f0122272427189bd0d260844321809d1bba17c418f813d0bba051428d836506c10276108860102d210b2047c0a5019e1d243b48c99011d01de01a80010046019c5088141016e04ac0998147025a05c40a58957037a190440180e7218601dc11a823901ea481404e8529029105c605289c908320fc20a4c0ff012226f40a2838b06ca33cc15f414582920e941a582fa81eb1904073863f028a179203bc0b709c204cc0118067037a190407390c30c7e04ac18e8a11006a377430080f50fbe01dc0b4c1d708fa48320a5c4e3016d052665183a51785051e0118067016e04cc0008a111006326400f8ed320063b7407f9035050635e205bc02300ce1a04880863f028e02dc0008a110282086c10c8209000a105432080e703e202443b180cf0e9e1b546b982db050e07e20a2cb850ba102960a280a4828f0004011806714221a040a08bfb043208240028d111932007c4e48d77212a3d0c76e909308e210bc0c08a12828b217c648414191821fbc40588870dae229a09ec529218a0c7a09cc3f10a0e3a42067c551108614cc64a40018002002c5fb86412172000410d800b06f2138c34040018002033a07acd0903dd039e1858068819f00d4011800b052e18bc3c1870d0efa1d2439f876302e6130c27380e7019e2e3a073c5071c3e283a067cc3b182238744f140b78c8208e412180b70de6065a05bc2430bd502761658260811f02443f48d4f137901de27182110825008e1bc800b80ee002c01186bb197101de01a80230016086c004882108c2183c298859719e21aec6a283bd04f201dc3b5809d016e2a6450f8dcb1882023c75640b787ca02dc4d98b6b16ca06e430f40b7816e0c640738a17078e284a05bca4301ce262204ec009104229445df8bc3162e0f245e44077843601dc04182411015002e01a81e7006a008c0be8289006a002c4bb8b7304661be43778e2118cd002e144800b1672140c5a9400b8046019c01a83bd016e04f40b680cf013a03d40da8023072e04c4005819f1cb635f422740f58632188c1e586f501ea0c5c38284f9093e1bbc7108357027206b209ec64d175e003c33e920501e309542f940b785120a04067809d0512039c50b87eb0fda262405b8a0a81cf06e41e586f50e0a057c3778e211891033e04e828911ee1f1c48e87c30632188c067816d12de060c6a8826b0b7216dc37c86f703161bbc38182e106ae0d3c1e540cf85120f9204ec023006a05f401a8289162e2f24497809d0df21bbc7108ba0816f0c643118d5104d61be437d86fd03161ddc37787130f360b8416e85b708ba0d5c21490f9027a13dc11840a5991630ac6438c9119d231b2034ccad045d008e01a83bd00122084011801f0e99008e034821b006a159429f8d4919c61904011409d80122f0c58b8d5114a101a601a8069016d02162518e7880d3019c034804504a6093404283970262067c1a481c90c0a183c861801b1a3d0216033806904a609540228085013a0e540a287d8813b00d4033806904aa094c1268009010a20841de8045013a0d241908e93031e03240e7814b014a0b1204ec06700d2093431f809d00960d6c86180e702d102760338069010a093404e84e4814b3cbc7b981511fa5021601a806700d2095400482d5008a011c3fa90c30782063c28e84e3014a051c0428b3917260eac620408588320212052c42120fa410484085d5187902161b683ed04e901a60338035010a0e5c05280cf042603c43d28349077a05dc302860f00122084732814100d21ab469984a7073d050600d809b0d5e347a067c0a5010a0e5c0b6803501e200241de8177104219f4067832b0cfa20bc0a5859d0c8614ac1f040f182620212067cd7d0b3a42f40cf40a5801602160338085014a0ffc0a08213072a03c406781459cca0d22078c7d9049203c4179853b05b1050604280a507fe00d40338289028a14a4290859d077a20840b8829b06760abc12480ff04ed033e27180a5810a00d414482d5019e13940528141077a208428d4147976e2d741d58c908283019c19a833f006a05242518027077a) (ReplayFast.packedGroup 6 0x34c80d807f0d8a0ae48bd91fb034606847b6912d1f6500de1bd86510eaa0ee41e28caf01fe00dc022824b048e06f402e88d9021501767618fcd2036060481e8f6d1fe60ac402e81a305e900de1bd8caf013a0f141218fcd1c9a3db41db8ff301a600dc0d181c2813b0dec328875501fe32bc11a83b9073a06f475b809d0216133403380f2813b09841db81f10b161f4c1a1404b80e207341bd83d71ae601c40e6809d008a12e4861804b0036110c65783d706f6148c294903d1fe63b0c14280a8813b01c4657836706c60f5c1bd85230a5237e4130906904de3db483081f109d22b145ed87c517c500a60148017044901c61bd80d7013a0dec0b582f7061219441f484330f5e3f340c08071113e092c100812a80e30dec82782f700e20dac12e912d0d6e0e0a0c0c48b088a173c830849d20d501c607f901b057601fc72682431fe600dc06981a500e234bc95081c102ae060479540d78f5e0dec291852903ce035c315823d1121079e91490c30d4e005c0f340d78ca20dec21981f901620f74245904f20d206cc038836b04ba1a5c94240719c9a016c83380d701fe090c80d8ff300fe0aec3c48037177a01c459e90611aee0a9a0fcc65106f610cc2f387af078a413c81e8d7304c241a48338e4d056a035407f804f0366124402d901b0fa601fc89541f3895e14ba0f7c59b042e22549388caa8217031c265810b0f4d04b6266812c83cf4a141b784e483b3132c17c80c680eb08f4315830901461d2c6b9818b00ea0892027c04f19a1075e29f8d27047a391425881d705ee17320ebc23d0a7e18ac6938dcf064a39142588da3041610042ac80931b7d074e015840a839300ac22141bd8c7a19041f741b9839a04b20d8c3b3076a20c20d6c6511c4605120cec60d0c2219620cdcd990e89065630b8896810f021c04182a882573b5412e89cd1da5026e04d812a813b08f4315809c8323021c746418b80520c8c11a8ddc83071b8c37b817282470fd4091418189c6008a0bfc64f1c4d05f62468d7482eb45541f44173851a356c45e41718c2e0d7a0a5c17105fa052c07e8be7018a147c0b440dfa4fe037c0cc4171829615242ce80fd0ca242bc0b891df001e1db40a2417184da277c0b4c0c5062609b20a5c0fd0612193c5f381d901fa0eb40e38144827b14cc72f40fd800204ec07e80d103e204f43be8749029322e456c413da1422a7a07ec50701fa04ee09f80d081fb267c30b80d103e243f4855877d0a6a1d242a9841913a5034607e80d0812303f401a8e47012200d407e850713da186c318877b214a27b449989f88123024401a8d3b01fb000407e813b15be27a418a813d028f186c60b413da20e04744a5413b81fa024487e87870e0e1df437b86e30ef6185c0a3813d02b204ea0a3c9e30662264a09ecab10f2a0474491413b8f42240207ec001025204ec6b587c50a0e07dc07e813d10b2186c30b89f6827b28643f086170f6a0e9472489f10f1e429c33381a70a260af4707413b8122141c1ae89c30c2e216407ec419139103de25f884101c718ac11e859f22221142048c09101a300d43b1409d90ea369c9424091813a034407180911ad629ac283898a8123027469f809081c7027469f812881a30dec328839105fa10cc149826105fa111c86182a300320b3a051c30902fd027601a8763014600d404e80d081c3000409440d181c2361c317877d0e921b8c071887701a2251c59b87b113c9038e4b68a150f622da2070c0011d2d034620c80fc812343f43be809108fe04a2051c309014616641c88de3008a0342051c0a30612019c04884390bc502f631480f6814f0a8414e40a5835234aa051c3090146019c04891350bc5028e18480a30a5217b2051c3091cdd022e2d1858e80cf0b24070812d014500e62d387d0806b022c009862b047a329c6a44013814a052405e80130b360e6409d8039082a0a5c318877d0f061dec3ac870b0e1a19a48528067006a029c0a380e2814f31846018c971b5630ea01ac0bd052e18c43c1870d0ef6429403382970c621dec85287830cd202941cc859b017a029c6758d210b460b6c1528263086a0d643e880350296303a053c6310ef61b943c18669014d019e14b81691b16019c2818bed18e632f4623406798ba31e44998bc0802702940a480bd02da000414b86310efa1e0c3ac870d0cd205c403382970c621dec37287830cd21c343be8759014e1e742d185d70922004c09e8d6f06b1004e009853907b215b41fc812389ee0582033c12300ce051e0098acc814f2fac0a387d10a06029a0b8cd8f02d2140c5f68c4718e632f463c4169982630fc61b8bd3197a30c20a4c01d0149038e60b8c35024a2f5a052c297014a038c0a4414b9266306a0a4c001017a118430381f2828f30bc60e8db3182104f65328ad716422e32095c017025e067205ec13d003a04ac05e8307028b050488a8a57022105060e58393033504f6045813d06f608f4444412d8ca23952095c08b025604b46d1412b827a04ac045413d852e1584052c0a50fd104ce201800e825b0dec045412b86f63ada088c1cb007700ec76c40b7803a02f2045c08b016e007400481cb0ca20e4c5a8812b0a060442095cb3508762cea088cb4f08762d5207acadf07fa2b3a045c08b0b36002420188a1001e3794050c2fd000d022e088861d016e00241c981cb0116)) (q (ReplayFast.packedGroup 6 0x14d442c8121121216c419388ab19a615b45d3818d09360fe427b847b19f1048656c812111d243f43be874911fa00243ac877b214a049c48388b90a6a05bc48581f10c5600b40684127824e2424693859f1b3d049e56c8cd3174e13dc482412184fa43f43c387070ef6429430b8ad911fa1eb43d583a51c92367c67292650e8a069c2db85b91ac9043e306855509c904360c1877c821718640d7856e81e70004002814e81e3041c0f140e586f6075a06bc26b0b460e1c57e86fd0bea1e6c3a240d5871e1a2a069ccd50e59032e098821e815b0dec3aa40a998ea140c619409d8c42168c68d409780022b62041c09701060b5a03bc57f096614ba00dc01b00ed01c604a8ca8803701c45bb809d17b62f9400d80a9139615840f880ad163a2fe43708c932492057c5ec40ad803601c45bb8309013a2f6c327873b015202b42b0821d01ca38cc52a837b08721f4a056c0a900e22ddc00d864f013a2a145ed40a98036027400e8bda8037049c5f08be517c6006c5ee85a7214e0e743ea807116ee20b416d8be680e301c45f240a5842e00d2038c01b0faa02745ed8315074a02943e5864903e21e4c3cd86f70e0e01c408492651396098c16d827f14aa166c75040a580362f742d88bde813b21a4435801b17ba2f943ea809d17c60e9472487b51ad6429c3c7866701b2069c15e85a7118d027618a801b0a922f943ea8bdd10d621a45bb8be302ee18c46d28cdd0efa1e0c0f88a5506f61bdc334839101162f846598def0989022e3af85a70bae429c0d8883c80ef0004562401b97ca006c5f0809d04fa01dc2cf886b10d22f8c30b883d214e016431882b503661e0c33485d7074a20c200dc09d00362f945ed80770b3e2f7c5f186170116429c31881f10efa1d646ab8263098a0e945bb409d94aa0004562801b17b62f9466e8be28037000400d8ce314a9006e5f28ac5013a18ac29f807704fa059c11e811517963914653801b081210f46a48bdf031e07c426791a103d211d41bd8b76813b14fc1328b1d00ee2f943118bdf0b3e29546a883b10d9902560f8803480ef00045628be300ee022c5ed8d2719522c72045cbdf0a6a1ca45f2407797c62f7c0008ac503e200d45ed81fb17ca295430b90fd0efa1e0c42c8bdf17c600d45ed8669009a1d645f1803517ca2f6c29a8bcb01a2022c1cc815b17c101d600a807680e31c1c37486fd02b101b631890fd0c322ff2033c1e1021900ce0f68cdb1c1200cc036405d8566340202bc04d0c5600b2027c7c50f9100b60268549047a017411f8e450b0612c4033805700e21394097804f005a390c25a807507260dec2e0407589621934272812f022e12a411e800100ea01cc1128ed3012a190404e80ad04b502763fa80f0812b01cc326859f00021b2c2ef85dd04b61434022850b0bc601641868a3080eb0efc007404f847e374c31c8ddf009e0efa038cdf30099015e033804d047a01742c184df009a08f402e8e45096215240bc80570146013402e823d1c8a100405688d5126e374a033c04d047a01742c18e45096208fc0008549004e02d434a80a3077e2354038853b00cd01c63088af706e9019e23184e50622045c31a877d196a1ad202ec0010c1a017403384e5022e0c3435a40678a9214ea02ec60d1c96139420a853119d9016e72584e4809f0dec3278db1215d01360a5800880970a442d485e8808f077c0008224804707ec18a87308043048449a81f2803324f44b5842f12a1004e6f381ea800b0dec0028017002619442cb85610612030c12f401386f6005c00c81d70026008c022889f09723b0c05d80eb083e3f34222906b004219bc0c9402386f6001400c801703de075c009900f043a0d3412f8e4d051e406c362916f0ce206b40338ec303a2011c0ee81c90045011e2ab802107c63f32002c017000a091c125823d06f6004c75b8138800b005c1bd81ef035a0dec00b823d003207bc07f80050472004c12180470916060406385970d9613340cb40479c9a016c80d83c5069a40f4944875101aa0ac47b68fb3035202940239247076d006600b837b03de06b409c4005847a08d400b837b1c5e110c0f7804b0026087412181ab000a371c2b3836906ce05ac2918eb7009a0062025c37b002e07bc0d6837b002e08f411a804f00960d8c1b38261043a159c002404f8612007c64c906a80970dec00b81ef01fe08f471784430ca205ac0258261009e14a439d826f1436007c52e81bf193d012e1bd8f2a808f40f471d87d305ca3b0a01bc60303390066827903d1c9a41848348ec31eda3cac15a849b0366032a00bc37b003208f401b8047060e430c00b801b250a214408a4047806e006411e837b1ae603ac0dc403780e20dec00c862b0ca200dc3aa8075047a011c1e780b10096214402e82c70a5d0176259826880974a1408792891cd1011e1bd86510eaa18ac0c5823d07de3adc12b81f1044a162c00b8053250a21c465f809511ca239c6d288d0806f006411e807106f607341eb8d72803301c4328837b069a012c3aa805d008a00dc183825121863f347618019002e011c13992851e56330c1c28f6c806f017401b837b0ca21d541dc81bd07de027408580eb032d02760228d73201e096481e80bb083e03ac2e5844520d6419c80d87d30ad21754115872e80bb00dc1bd834d04be02c4245900f04ba39347e6805f051e) (q (ReplayFast.packedGroup 6 0x1f600a865a80f700548944079802a0bb2036c0152255018e65f895680bf013c7648d6b0ca20dec1d4823d201e017c036813f00c501b600a8a5b14be168c6dc8059072625ea031cbef01a1013e031815900da1dec8528001009e2b3c56c8acb19a6006c2878ac6809f013c031864d03f6034403c8e1714b101e62cc8e2707320c043ee80e9094216ec007837b2489018e0f8804f8002013a024c77d0c69011e2cd8132807b2bbc53f8d6b18d500be4fc8507183100b65f8800115e6320c4ac8b03005a1044501402d9906000458186330efa1b8c579802d018631ba016c01500022bcc4ac802d0232047c6418b030c661df43a488a918461f1470f84191b260cbc0fb8c770cb6015c3b08c81097e2d341a88101056e12742e1402d9906000458186330efa1d245798589220e07c42fc803518de210461140178002005a015caa700650056048877d0e3a1d24017803d10fe005401583c50012020403d886f1c3e106432e8507091218ac3f184bf005a22fa01ec02f002a011c232402f802a00ac017807d00fe00f4462402f802a00bc023c77f0eb500be00a802b078a0024017865d008e028c2928e3f1161011e00a802b005e197403e807f008e0124458803da1fa00f43be4049802a00ac1e280090a7e351c11f808100fe459c66c9030808f005401583c5119643f43be86f7009100be040807f0a721652015c0150c6a00ac017877d000201e444c850310f100be000877d0dee149c00c8d808057018c017877d008e00ac00a814b115e0054052804680570e4400a814b0eb2020403f8593116219440158cc8808f011c3fb877d0dee01fc0bd880e808f03ac000801502961df4369807b00fe20a40a18035002900be00a877d0eb202ec232802f1ad6025a017c77d00c602ec37b80470efa1d2405d802f00f31d6423286f70a4e2b62017c02b00f201f4040807b1ab20ddc69f8c85041a07c43ab854f0cba14c40178fb103123afa017c62b020e103c01740478a9201f403d807f0a4e1fcc6ac83771a7e32140238eab03123e9205dc0010efa02ec0738ad901d71df437b852681cf1d6400a807f086a149471f865c81771bdc00085271051028e00a808100fe1c5c87e406381221df437b800100c5024631a801480c7149c40c404980fa01fc3618860807b1bdc361402b810201ec03f84c9007a335c0158ce0807b13249179173007a0b3c13d8ce7001d00f6264808100fe363439c846f1b2100ae40e9114802b2294281888480271ef4009801500920154015803d01450126595835b1a0d00f6024862b01cd00ae00983090c9e00ac2f58d411d6100ae0098309002a193c2e285c71d6217cc07580c6802b004c184864f04c2097c3a5823b0f7a3ac436d85f30af615d407785bb195e35742e08cbf072600ac27080f080270154184801304c2018c12f8235007a00542ad8e33044900f600980630b760012009c3090026227c05c80bb01d63712009c04500aa004c184864f078a05ac81e8ec320361f4c17486d9243e3fcc0488a87007a02cc5178a5d023a106479584e320b102467f9803d016605b4048401381fe004a074c04501d2430a087ce2103061bb2081c1d3087d03b60008d8081cf08941bd818a81973d3c71681531e19022e33a80ca80b343f42d18d210f06429c02c82b50a0e19a404585d681370e6404d40d3816a071a064ced70c6a1df437180c3812a2a9a047c03503e23692045c0dd0922034a034cdf1102e129c0a640678762035a029c5a71079012e0f880d08067243402580331215012e00c8907121a019c026805312122b6429a804b1216243c39481f10145012e0268ad900ce1944487804b0b460e441bd8db880cf243c090890c80a72b64486805311fa243c2d88d9e80a7243c486910b0f0619a43be875915b214d430c90ab03e20f143d687ab009616c413e859104c61314045890a80972434474804b11fa052c87e877d0e921d6456c8535117207c40b7890b0146046c484404b824e2432019c8ff0c6a1e0c334890115b235bc4874019803a04e401a8217018600d40f8800102be01a42cb864d003a05dc073812d1a7200cc08b802b00a604d402581030f4e0c2436d84cb09c603b46e08dd90c5e04bc3be80190dc60d844e4833308961f5c574403381ce04b40618473006a000403480330112165c087855900ce023a019c0e7025a05dc00e80010c5a34e41e2803517f6030c23981f102be01a42cb85d3021e1e9c2ac84cb0ace18bc064877d06121b6c3718dd9006504b60bb859702be01a409687a709961ef436d85c7018d00ce01988d117f2234a073c16702ee165c06186db16560dec073855b03b105de000801d0c9a030c23989d88187057c03485970c9a030c6a2835b0a5d057e32685210b2e4d042f440eda1fa1df43718333025101a632685970a5217cc034824f04a216ec3d1828f116a0c24000839b00d219342cb85290be6093c12885bb0f460c241478bff030e0efc625406980d2057c076801d039d057e18480698c9a01a40af816b9a8a1cec1ad826082bf165c32683d307b604cc3d140699a8e165c00e8069039d056e53385b114c9056602b80d082632a641d28a50825f410c8098f7f1fba41dc39a8e628257216456c403f8b4600fa093c3c5024300241a68ad911fa185c87e877d0f061dec3a487590e1a429409389071172) (ReplayFast.packedGroup 6 0x1954041869f008e174c2508079092e1a6a023c499078a024c245806c804f072c01380690f3204440238099008a01bc14c868d074e485c1dc8083040e09b2037c0b7004f072c32880ad05fa2f9c06281cb0ca202b417e8be70eda00540e58651015a009c09b839300020bf45f3839d12ae0eb40388419022a0e9c45080c705a601bc0538d7080e3305459c810f15b901be2718bef03961944056802712ae0e4c17e8be701be0d82035c60b0156361202fc503003900e65828c91153200e4651404f9b62001201ecae7023a27d201cc3150fc900d629c86350f0619a41a684350b4236b474f801b021500b65458a911506014c5494009806a002400081f100d5002601380a5000200d4004802d00722b6401986350f0619a401e80cf1b5a176c2eb8afb05b6167c55686350ef61b943758eb717ce09141ce8585084a02f4574403d9a421e4416d8354807300d400481f1111a045c1c981cb196219446b891a105e20412016c02d000200d40f88d811b0e327201ac035004d00b600c80278012052c00e86f1029643f4013801d0ef61b942818c0d1ace2502013c14b16950076016803900be00f400e86350efa1d2443b8759004e05b46db8ebb0b6e11ec1fa8160807b00f400c805f003a09ac01c804f174a00043da8aea80bf01bc013805f073200e431a877d0dee1b8c0278071154e07c401a8107174901c60378001007a0064575406f8002007401c86350efa1d240378ad31b260052037c01d02e200e202fc04f149200e472486350f0e1c1c93280d910021dec8528ce5034e00f42e98d9f056e00742db807a803b007402f803900de025a00ec03d003a009a02fc05f18d200e401e802700ae18d43be8749183a31c470f801480bf029401c403d807200f4052805f00e200045754071807200b430b805f0c6a1e0c334877d0eb201c40008aef1b5e2b4a038c09700bf009c01e83990072013c31a877d0dee1b8c016805f020e2eaa033c2df05ce175403f80810cf64d44059846b0911017e01c802d0c2e013c013803d073218d43c186690efa1d6437b86e3020e2e945d48daf171100f601c804f007a019c038805f149229f4778802c80bf00e40278d6b174a017c634407180e200e431a877d0dc62a9c0334071812a00e2033c03d0072013c0008ab515b228ac02fc2e31a4200b201ec03d00022bba01ec039065200f404a803914f618d2027c05f05fa013c033800115d600e401680270726072c5f3839d021a43f202fc04f00ce00045758039005a009c1c98a790396017c63440678072009c1c9814b06f62fbc1498144809f013c01c8027014a000401683930032072c5778a7f18f2017e87e877d0dee1e546ad846c809f00e4016802700020e4c32881cb0876023c56c404b8832005201cc95700722d4c01683b1004e017c624839900022bc418a804f0dda1bbc0c18705036a072c6ea8bac807300b402f801500ce1b7404e80a9184200e4636841900022bc418a807103e2012a04ecc49044e31ea038c05f184200e463680150832140463f84bf0f6e31ea033c01500022bc4610803918da1d1c37087671c3e2a9c05481f10a0231fc6b78c7a80bf0054610803918da10640008af1150207ec18a804b8e6231ea01ccc7b004e00e400e8c7e8073012c67180a9184200b46248015024a353401c404b804e2a0400c8c7f005a31ec0008af1062a035c033839d074a2d4c70d8bac806312fc00a402f8f0e1c1c3be86f71baa49940188108804f009c46d8507127e009e00a8139004e038408e8b0300961622013c05f140200044cb802f004e04ec4fc405f93d628044fd802f069a10bc58186330f061c343be86e30e9200044cb805f13f214cc420813d0dce0b040ed822d0d921afa02fc01913fe04944fe402f8002265c02f802e80df29f466e8c6880bf01c44d4402f81fa00ba027c62107621a8a021c0010009006e06e806e802b3b5c0008015179e013431a877d0e92017c0a48acf15b221dc02186350efa1d243bd90a50f0619a43ac801b013a013c764405f9dae00545e7804d0c6a1dec85287830cd21df43ac86f70dc61d243e281ff019204ec08d83990036013c02f8ec9013a041c5bf409d90ee168c6a1809d02f9046e76b8015179e032430b8d6b0c6a1df43a4877b14b603ee43b853505a103265e786350efa1d246018877082a14d4371877b1a32006c30d884c802b3b5c06480191d92000440d8ad901f6264400a8ace81f7000456c80191d92046c3288393039603ea08dc001014a289456c80191d922abc1718d21159d041e72481b5020d04560228733033d041e1d28172808f19447538be705e2011a080c0d901d101ae0948ca900d503fe31a877d0dc6039e0258aa681cb39847be81551fb501760e289ce80a7169c299834d0c6a042c3af80531996429c3c1805d0e1a19a48bd868f1a46123c06e80e6804f18d43be86e3004e00d40f884310a7e38bc08a40598c220c441334027800200646c080270c6a1e0c33480e501e203d45578059156103d61718d2115b103c607a8ac081cb338c00080191b0218d43c18669144e289402cce3f0fa1009e000802702ce3602013c5d30a7e03940138114802b005402c40ef802a0b0a075c015040503a600a916281cf00540f240bb802a197a051c0150cad024600a86528103005493c407f802a1c6a008c0150021)))) (q (q (ReplayFast.packedGroup 6 0x3f5c0318fdc80a3045c02880451ae200d2028c117008e00d46b880510d160544344405180a2009c32890af0ede46845f380b9219d01a60e58034801735fc08e800a802b114400a4067884e0052032c42b0029018e224801480bb12f400a405b8896005202cc4170029015e013814080ab02fc03b405380e600d2027c28b001100ce0cd8008800f001c1bd8054800f00cc1c883030c9e16640328e370eda0174003404d99c600da002c005026d00e60028038807b001401e4049800a018a023c00512ad00fe0028d04807700140984037800a02a201ac005027100be0028a1a805b001464c402b800a29a2012c0051829006e0028b92802f001461e4013800a220a008c005157d003e0028aaa801b0014620400b800a287a004cd7b000b001400c8008800b007400480a50c6a1df43718503018600140008d811562289c07a8ade8013007400286350ef642943be86f7001600042818b8b15aa00bc6164005801200040078005075a0032007c37b1b61003600486350efa1b8c1bd800101a207c40158013009e005400080b5017e01d4267810304dd002e02f800b0a9200340a586350efa1d2437180471186003c008801703e2154c45c822902921054440862b00b2006a00bc2fd001e064400b40118022011c00686350efa1d2400584db09ba0bf40128191013606aa012c1f1042a22e44404011804a00340058047001e052c2a48016801b011c026800b0732004431a877d0e921b8c0168611063a003443b841509ca045c1468ab11de22b7a016c02d002218d4000877d0eb21d24005839902da003443b85a3007e1e746ba8491024500b6016800b07320004006402d8c6a1df43a488b903e2129456f86350efa1d2443b84150a6a18d43be877b028e20da00dc05b0c250046008800b003600b402b8033172a2e1c5c690fd0ef642945c7801d0a1e191a019c00f02fd00b6005801b0022009c5c8401b800203fc09440118022006c07f8c3f00ae385c61a401b8022000456f4011a1fa1e1c383877b214a002c13e801110fa30446728dd524ca367c28a851301b200ea008d0fd0ef642943be86f70dc61d240058877117210540f880d1011600440398057003a182427287bf022e0a3456b4011805e3602006c6350efa1bdc3718ad9171e041c61d400b801600340a5801100020dec31a877d0dc603040738ad88023002c006830902960dec31a877d0e9222e40f88eb701a1002e00886350efa1d243bd80010016360454b861701f60044548800b80160034008814b078a15242b180350059002e00d800d02960dec00886350efa1b8c3a4828d022e002c5478a93047a21dc20a84e50c1200da005c01b001a052c31a877d0dc62a9c0ff8011051a0dec37b87490ef60d342a4861700660124005802c809318d43be87590b461e746ba84f70039002e11e900f001611a404f80f901d5006e006814b06f600040088a3100a628b411e900f15b2052c31a87830cd21df43ac834d078a350c6fe801b1a410046006814b0c6a1df43ac86f70e9211fc008804900020dec56c814910ee168c2d285a103fa07d44198afb047a403c3888ebb04d61afc23d83f526a2028c233831b02c60e32024c6350efa11fc0764011800218d43be847f0eb236dc56c400d802200346b58066805f399c67284f9003900460088a47001a00440008a23009a18d43be87830e161d245278e170096292c0ca854d002a01a45a64011801a019c31a87870e0e1e0c334800d005e2a5c00882e7079a036c2ed4011801a18d43be86f70f0e1c1c017831500e2011c371828d00921d2403687c503fe07dc4068a9700de01f43c1866902da03a403c807b0022175c25d8a6a8023003402386350efa1b8c1468049101a1f140ff81f70e9201b4008928f0176462c54b86f702da127c2d2849d03aa11a40b284fb06a629da03dc5d901de176a03cc06f101a0c5403880e900224a3c05d918b01221c3c1c4838702ca09c428188771d321072038c3a3079606841c4406f85be0e82036c32f0029012608c88f8806714dc1fb884c805f1f1431a87870e0e1dec852877d0dee011c0b683a51c921e543da88bd19ca499406c80f907e61aac94786df03aa3bc4175400d808e015c006802f00390036024847f001900be281802f14d6056c6cf402f801a35ac02b8e17149500360008057006601b40178ab1001a2ae2036cadf15f60036025800c805f00bc30b8015083204aa017c5d3144e207c56b83a52216332c0068e490f1e429c0fe81f5036e06ec24f85b10b7a00540178081082e0c6c0514067808e000431a87830cd2360403380f11461019e02686350efa36043c1870b0e9205b430b8053002a019c5588ab9169a012c07b4069897e038a033c6350efa1d2419787870e0e1dec852871d074a33949328d9f1c923bc4696849f034e1fc451385030096019c2a94047800203440f886350efa1b8c3a4854f0bf20cb4094403b856e01ea007c03b0c720e4c17e82a524e20ab4023825906e618241e9800f1a221392023c39305fa18dc3aa838107d500ee31b8639072600ec1288247010e094c1f38e23014202bc408403b8b760f1401d867d001e0bf422c86a900c209f434682b50b7e481490691df0d3a122c256866500f21754350403b8c6e18e413e8393078a0f4c01d83d1048a037c06a8099052a1a3424c9239242e) (ReplayFast.packedGroup 4 0x10408c82b103420402008c001007d003e00180011afe0e94008400b8a06005a003ccdf0099000e01a800b0006001c75b837b02d22f9a005c0071d6e0dec5f3800304da0e4c0e5800b00020064266811500ae0f0c169825b00524452005c0270069000e00080070a16002c1bd803500062f9c1ce876d00ae05743318d7f1cea003a005c0071d6e00d2003c00b003e0c2417b8307006a015c2f3815d000e0f0a005c069003e002c18382fd0612000402386510a5e133c04280bf00aa33f42dd804301e603140ba8cbf0d0633d462c864109c6191441c8038803f002c12483df011a0bdc32880b100aa1614257820e80170c2400f802d008e000c83583df04aa3d0c7388fe902aa4a247c64007804e0eb41bd8eb7016212ac02185ff030a03348de806a8007002c08b8035039600841c981991ae2001c08984e506f6034c001400b822e002c01a80219ae2072c1c98045033244b4024400b80d20dec0a78651004214bc25b8117008e000402884e50c0618243068611003a24d4036802f001600f402d824d0b0e331401b406d808e35c4022808880c7140c006403d807a143c005405b81ca016c70981511c61016e08b805b02ae032a010c02106f6053a010c651022e014427286090c22180c01080470a4201b40a88f791f12018c7bf406d9fce)) (q (ReplayFast.packedGroup 3 0x16009864d00220e740028599060238dc02940058022000c01d802900120e94008800f000a0034025802280230084008801780be0092008c0110c42007428787190441004e0008012802b005c17180268027011c00a803f005200141d2805f004a004c00b8621004e00b402c804f074a01742ea801f0c9100b60028029074a00ca00ac011000a00346c7804b0062005438f874910ee0022014c00300350046008802180c60072008c0470006004400dc05f0035004600e8011000a140c01283a5004e1884030806500ce007c010864a804f32dc010c50f0039007e3c9879b0dc61bdc3838aa7051a027c45e8dd503ee) (q (ReplayFast.packedGroup 1 0x16002801900160072003c0210c420e94004800d000a1d143c986f70712007428784fd000d0036001801b003a018c281802b0a06001401280190029) (ReplayFast.packedGroup 0 0x4001801b007e0c540028007002d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33711 : (runProg 6 (evenMask 217) (s33711,get4 s33711 0) p33711).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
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
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h46 h52 h64 h79 h84 h93 h102 h106 h108 h109 h112 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u106 Z2269 106) 108) 112)
  have u100 := (R u112 (R u108 (R u106 Z2279 106) 108) 112)
  have u124 := (R u112 (R u108 (R u106 Z2280 106) 108) 112)
  have u76 := (R u112 (R u108 (R u106 Z2281 106) 108) 112)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s33711 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4221 u109 109),(R (R Z7555 u52 52) u116 116),(R u1 Z5 1)⟩,⟨(R Z885 u20 20),(R (R Z5034 u109 109) u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1689 65),(R (R (R Z5703 u100 100) u117 117) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2955 121),Z6748,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4540 u102 102) u117 117),(R (R Z7796 u52 52) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,(R (R Z5290 u109 109) u124 124),Z1079,Z1079⟩,⟨(R u46 Z1935 46),(R (R Z5836 u109 109) u127 127),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z3378,Z6901,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4788 u76 76) u102 102),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1221 84),(R (R Z5414 u117 117) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2310,Z6152,Z2310,Z2310⟩,⟨Z3614,Z7063,Z3614,Z3614⟩⟩,⟨⟨(R u46 Z670 46),(R Z4929 u109 109),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u29 Z1458 29),(R Z5595 u100 100),(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨(R Z2660 u116 116),Z6448,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3861,Z7278,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4272 u102 102),Z7654,(R u65 Z27 65)⟩,⟨Z908,Z5193,Z908,Z908⟩,⟨(R u106 Z1758 106),(R (R (R Z5730 u102 102) u109 109) u124 124),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u57 Z3030 57),Z6770,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4636 u109 109) u117 117),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1121,(R Z5318 u107 107),Z1121,Z1121⟩,⟨(R u71 Z2007 71),(R (R Z5870 u117 117) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3430,Z6937,Z3430,Z3430⟩⟩,⟨⟨Z461,(R (R Z4826 u76 76) u100 100),Z461,Z461⟩,⟨(R u121 Z1271 121),(R Z5448 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 (R u108 Z2485 108) 112),(R (R Z6228 u52 52) u116 116),(R u112 (R u108 Z2485 108) 112),(R u112 (R u108 Z2485 108) 112)⟩,⟨Z3656,Z7119,Z3656,Z3656⟩⟩,⟨⟨(R u7 Z707 7),Z4953,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u29 Z1555 29),(R (R Z5623 u107 107) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2826,Z6524,Z2826,Z2826⟩,⟨(R Z3939 u107 107),Z7320,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4348,(R (R Z7703 u52 52) u116 116),(R u1 Z43 1)⟩,⟨Z969,Z5219,Z969,Z969⟩,⟨(R Z1814 u100 100),(R (R (R Z5752 u102 102) u124 124) u127 127),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 Z3208 126),Z6826,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4716 u117 117) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),(R Z5351 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2043,Z6008,Z2043,Z2043⟩,⟨Z3501,(R Z6996 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z503,(R (R Z4853 u76 76) u102 102),Z503,Z503⟩,⟨Z1331,(R Z5476 u107 107),Z1331,Z1331⟩,⟨(R u121 Z2541 121),Z6296,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3754,(R (R Z7170 u52 52) u116 116),Z3754,Z3754⟩⟩,⟨⟨(R Z782 u48 48),Z4986,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5647 u117 117),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2849,Z6600,Z2849,Z2849⟩,⟨(R Z4039 u76 76),(R Z7444 u28 28),(R Z4039 u76 76),(R Z4039 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4459,(R (R (R Z7752 u28 28) u52 52) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5259 u102 102) u107 107),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1879,(R (R (R Z5813 u107 107) u117 117) u127 127),Z1879,Z1879⟩,⟨Z3325,Z6866,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4747 u76 76) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1196,(R Z5384 u107 107),Z1196,Z1196⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6080,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3563,Z7038,Z3563,Z3563⟩⟩,⟨⟨(R u29 Z615 29),(R (R Z4892 u76 76) u124 124),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1377,(R Z5499 u117 117),Z1377,Z1377⟩,⟨(R (R Z2612 u116 116) u122 122),Z6368,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3821,(R Z7248 u28 28),Z3821,Z3821⟩⟩,⟨⟨(R u65 Z845 65),(R Z5007 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1650,(R (R Z5677 u100 100) u107 107),Z1650,Z1650⟩,⟨Z2913,(R (R Z6712 u52 52) u116 116),Z2913,Z2913⟩,⟨(R Z4105 u117 117),Z7476,(R Z4105 u117 117),(R Z4105 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4240 u117 117),(R Z7591 u28 28),(R u1 Z13 1)⟩,⟨(R u84 Z892 84),Z5044,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1698 65),(R (R (R Z5707 u100 100) u124 124) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2959 121),Z6755,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4590 u107 107) u109 109),(R (R Z7815 u52 52) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5302 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1947 u54 54),(R Z5857 u117 117),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z3385,Z6912,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z422 65),(R Z4794 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1226 84),(R Z5432 u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R u46 (R Z2370 u42 42) 46) u48 48),Z6176,(R (R u46 (R Z2370 u42 42) 46) u48 48),(R (R u46 (R Z2370 u42 42) 46) u48 48)⟩,⟨Z3620,(R Z7072 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z683,(R Z4935 u124 124),Z683,Z683⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R Z5600 u102 102) u109 109),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨(R Z2664 u116 116),Z6464,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3866,(R (R Z7285 u52 52) u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4291,Z7667,(R u65 Z31 65)⟩,⟨Z928,(R Z5199 u107 107),Z928,Z928⟩,⟨Z1768,(R Z5740 u102 102),Z1768,Z1768⟩,⟨(R u57 Z3034 57),Z6776,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4645 u109 109) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1126,Z5324,Z1126,Z1126⟩,⟨(R u71 Z2016 71),Z5960,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3446,Z6971,Z3446,Z3446⟩⟩,⟨⟨(R u106 Z473 106),(R Z4833 u76 76),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1288,(R (R Z5452 u100 100) u124 124),Z1288,Z1288⟩,⟨(R u112 (R u108 Z2498 108) 112),Z6244,(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,⟨Z3665,(R Z7132 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u7 Z716 7),(R Z4958 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1559,(R (R Z5628 u109 109) u117 117),Z1559,Z1559⟩,⟨Z2831,(R Z6544 u28 28),Z2831,Z2831⟩,⟨(R Z3984 u76 76),Z7337,(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4356 u117 117),(R Z7734 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z1001 84),(R Z5239 u109 109),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1819,(R (R (R Z5794 u107 107) u109 109) u124 124),Z1819,Z1819⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6842 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z334,(R Z4724 u124 124),Z334,Z334⟩,⟨(R u71 Z1163 71),(R Z5357 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2055 u48 48),Z6028,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3519,Z7003,Z3519,Z3519⟩⟩,⟨⟨Z519,(R (R (R Z4857 u76 76) u102 102) u124 124),Z519,Z519⟩,⟨(R Z1339 u122 122),(R (R Z5480 u107 107) u127 127),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2560,(R Z6312 u28 28),Z2560,Z2560⟩,⟨Z3776,Z7182,Z3776,Z3776⟩⟩,⟨⟨(R u112 Z799 112),(R (R Z4991 u100 100) u102 102),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5652 u124 124) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6644,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R (R Z4044 u76 76) u124 124),(R Z7448 u28 28),(R (R Z4044 u76 76) u124 124),(R (R Z4044 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4477 u100 100) u107 107),(R (R (R Z7766 u28 28) u52 52) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1027,(R (R Z5266 u102 102) u124 124),Z1027,Z1027⟩,⟨Z1895,(R (R Z5824 u109 109) u117 117),Z1895,Z1895⟩,⟨Z3335,(R (R Z6872 u52 52) u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z366 71),(R Z4768 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1203 u20 20),(R (R Z5389 u107 107) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2207,Z6100,Z2207,Z2207⟩,⟨Z3570,Z7046,Z3570,Z3570⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z4896 u76 76) u124 124),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1387,(R Z5503 u117 117),Z1387,Z1387⟩,⟨Z2632,(R (R Z6396 u52 52) u116 116),Z2632,Z2632⟩,⟨Z3827,(R Z7252 u28 28),Z3827,Z3827⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5011 u102 102) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1655,(R (R Z5682 u100 100) u109 109),Z1655,Z1655⟩,⟨(R Z2925 u116 116),Z6723,(R Z2925 u116 116),(R Z2925 u116 116)⟩,⟨Z4111,(R (R Z7488 u52 52) u116 116),Z4111,Z4111⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4252 u127 127),Z7613,(R u1 Z18 1)⟩,⟨Z899,Z5048,Z899,Z899⟩,⟨(R u65 Z1704 65),(R (R (R Z5721 u102 102) u107 107) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2963 121),Z6759,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z268,(R Z4610 u107 107),(R (R Z7830 u52 52) u116 116),Z268⟩,⟨Z1105,(R Z5307 u117 117),Z1105,Z1105⟩,⟨(R u7 Z1986 7),(R (R Z5862 u124 124) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3412,Z6919,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4801 u76 76) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,Z5438,Z1235,Z1235⟩,⟨Z2417,Z6192,Z2417,Z2417⟩,⟨Z3635,(R (R Z7080 u52 52) u116 116),Z3635,Z3635⟩⟩,⟨⟨Z690,(R Z4940 u100 100),Z690,Z690⟩,⟨(R u126 Z1541 126),(R Z5605 u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6484,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3881,Z7295,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z35,(R Z4308 u124 124),(R (R Z7676 u52 52) u116 116),Z35⟩,⟨(R Z942 u20 20),(R Z5207 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1779,(R Z5744 u102 102),Z1779,Z1779⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6790,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4691 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),(R Z5341 u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),Z5976,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3471,Z6976,Z3471,Z3471⟩⟩,⟨⟨(R u106 Z485 106),(R (R Z4837 u76 76) u127 127),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5458 u102 102),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2507,Z6260,Z2507,Z2507⟩,⟨Z3696,Z7146,Z3696,Z3696⟩⟩,⟨⟨(R u7 Z723 7),Z4963,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u29 Z1566 29),Z5638,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2836,(R (R (R Z6564 u28 28) u52 52) u116 116),Z2836,Z2836⟩,⟨(R Z3992 u76 76),(R Z7356 u28 28),(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4434 u107 107),(R Z7740 u28 28),(R u65 Z68 65)⟩,⟨(R u84 Z1008 84),(R Z5245 u124 124),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5804 u107 107),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u126 (R u112 Z3306 112) 126),Z6848,(R u126 (R u112 Z3306 112) 126),(R u126 (R u112 Z3306 112) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4735 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),(R (R Z5364 u102 102) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,Z6044,Z2083,Z2083⟩,⟨Z3527,Z7015,Z3527,Z3527⟩⟩,⟨⟨Z547,(R (R (R Z4875 u76 76) u107 107) u127 127),Z547,Z547⟩,⟨Z1358,(R Z5485 u109 109),Z1358,Z1358⟩,⟨(R (R Z2585 u54 54) u58 58),Z6332,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3784,Z7196,Z3784,Z3784⟩⟩,⟨⟨Z811,(R Z4997 u100 100),Z811,Z811⟩,⟨Z1637,(R (R (R Z5659 u100 100) u102 102) u117 117),Z1637,Z1637⟩,⟨(R (R Z2877 u117 117) u127 127),Z6664,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z4060,Z7455,Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4506 u100 100) u124 124),Z7771,(R Z164 u20 20)⟩,⟨Z1046,(R (R Z5281 u107 107) u117 117),Z1046,Z1046⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R Z5828 u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨Z3351,(R (R Z6883 u52 52) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z370 71),(R Z4779 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1208 u20 20),(R (R Z5395 u109 109) u124 124),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R Z2213 u44 44),Z6116,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3578,(R (R Z7051 u52 52) u116 116),Z3578,Z3578⟩⟩,⟨⟨Z654,(R (R (R Z4900 u76 76) u117 117) u127 127),Z654,Z654⟩,⟨Z1391,(R Z5507 u127 127),Z1391,Z1391⟩,⟨(R Z2637 u52 52),(R Z6412 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3832,Z7259,Z3832,Z3832⟩⟩,⟨⟨Z864,(R (R Z5025 u107 107) u117 117),Z864,Z864⟩,⟨Z1659,(R (R (R Z5686 u100 100) u109 109) u127 127),Z1659,Z1659⟩,⟨(R Z2929 u116 116),Z6732,(R Z2929 u116 116),(R Z2929 u116 116)⟩,⟨Z4189,(R Z7525 u28 28),Z4189,Z4189⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4263,(R Z7645 u28 28),(R u65 Z22 65)⟩,⟨(R u84 Z904 84),(R (R Z5053 u117 117) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1724,(R (R Z5726 u102 102) u109 109),Z1724,Z1724⟩,⟨(R u57 Z3020 57),Z6764,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z287,(R Z4627 u109 109),Z287,Z287⟩,⟨Z1114,(R (R Z5312 u124 124) u127 127),Z1114,Z1114⟩,⟨(R u7 Z1993 7),(R Z5866 u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3422,Z6923,Z3422,Z3422⟩⟩,⟨⟨Z443,(R (R Z4809 u76 76) u117 117),Z443,Z443⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z5442 u127 127),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R Z2425 u48 48),Z6208,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3647,Z7107,Z3647,Z3647⟩⟩,⟨⟨(R Z701 u110 110),Z4946,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u126 Z1546 126),(R Z5619 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2813 126),Z6500,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3885,Z7301,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4328 u102 102),(R Z7690 u28 28),(R u1 Z39 1)⟩,⟨(R u84 Z948 84),(R Z5213 u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1790,(R (R (R Z5748 u102 102) u117 117) u124 124),Z1790,Z1790⟩,⟨(R u126 Z3197 126),(R (R Z6804 u52 52) u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4706 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),Z5347,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2031,(R Z5992 u28 28),Z2031,Z2031⟩,⟨Z3489,(R Z6992 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z496,(R (R (R Z4845 u76 76) u100 100) u117 117),Z496,Z496⟩,⟨Z1320,(R (R Z5462 u102 102) u124 124),Z1320,Z1320⟩,⟨(R u57 Z2518 57),Z6276,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3742,Z7160,Z3742,Z3742⟩⟩,⟨⟨Z770,(R Z4980 u102 102),Z770,Z770⟩,⟨Z1584,(R Z5642 u127 127),Z1584,Z1584⟩,⟨Z2840,Z6580,Z2840,Z2840⟩,⟨(R (R Z4020 u76 76) u109 109),(R (R Z7386 u52 52) u116 116),(R (R Z4020 u76 76) u109 109),(R (R Z4020 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨Z88,Z4451,(R (R (R Z7746 u28 28) u52 52) u116 116),Z88⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5253 u100 100),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1871,(R (R Z5809 u107 107) u124 124),Z1871,Z1871⟩,⟨Z3320,(R (R Z6854 u52 52) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4742 u76 76) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1177,(R (R Z5369 u102 102) u117 117),Z1177,Z1177⟩,⟨(R u57 Z2100 57),Z6060,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3546,Z7024,Z3546,Z3546⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R (R Z4882 u76 76) u109 109) u127 127),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1365 u28 28),(R Z5495 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2607 u116 116) u122 122),Z6352,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3803,(R Z7228 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5001 u100 100) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1643,(R (R (R Z5672 u100 100) u107 107) u109 109),Z1643,Z1643⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z6684 u52 52) u116 116),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨(R Z4088 u107 107),Z7469,(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨Z194,(R Z4531 u102 102),Z7782,Z194⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5286 u109 109),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1928,(R (R Z5832 u109 109) u117 117),Z1928,Z1928⟩,⟨Z3357,(R Z6891 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4783 u76 76) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1215 84),Z5409,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u46 Z2299 46),(R Z6132 u28 28),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3593,(R Z7058 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u46 Z661 46),Z4922,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u84 Z1422 84),(R (R Z5590 u100 100) u109 109),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2656,Z6428,Z2656,Z2656⟩,⟨Z3854,(R (R Z7270 u52 52) u116 116),Z3854,Z3854⟩⟩,⟨⟨Z881,(R Z5030 u109 109),Z881,Z881⟩,⟨(R u1 Z1672 1),(R (R Z5698 u100 100) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2946 57),Z6742,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4196,(R (R Z7537 u52 52) u116 116),Z4196,Z4196⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4224 u109 109),(R (R Z7566 u52 52) u116 116),(R u1 Z6 1)⟩,⟨(R Z887 u20 20),(R (R Z5035 u109 109) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1692 65),(R (R (R Z5704 u100 100) u117 117) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2956 121),Z6752,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4545 u102 102) u124 124),(R (R Z7801 u52 52) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,(R Z5299 u117 117),Z1082,Z1082⟩,⟨Z1937,(R (R (R Z5837 u109 109) u124 124) u127 127),Z1937,Z1937⟩,⟨Z3380,(R Z6907 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4790 u76 76) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1223,(R Z5415 u124 124),Z1223,Z1223⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6160,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3615,Z7065,Z3615,Z3615⟩⟩,⟨⟨Z679,Z4932,Z679,Z679⟩,⟨(R u29 Z1461 29),(R (R Z5596 u100 100) u124 124),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R Z2661 u116 116),Z6452,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3862,Z7280,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4277 u107 107),(R (R Z7658 u52 52) u116 116),(R u65 Z28 65)⟩,⟨Z910,Z5195,Z910,Z910⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R (R Z5731 u102 102) u109 109) u127 127),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u57 Z3031 57),Z6772,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4640 u109 109),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1123,Z5321,Z1123,Z1123⟩,⟨(R u71 Z2010 71),(R (R (R Z5871 u117 117) u124 124) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3437,Z6940,Z3437,Z3437⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4827 u76 76) u102 102),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u121 Z1276 121),(R Z5449 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u112 (R u108 Z2487 108) 112),Z6232,(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,⟨Z3658,(R Z7128 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R u7 Z710 7),(R Z4954 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u29 Z1556 29),(R (R Z5624 u107 107) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2827,(R (R Z6528 u52 52) u116 116),Z2827,Z2827⟩,⟨(R Z3966 u124 124),Z7332,(R Z3966 u124 124),(R Z3966 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4351,(R (R Z7716 u52 52) u116 116),(R u1 Z45 1)⟩,⟨(R u84 Z997 84),(R Z5220 u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5790 u107 107) u109 109),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R (R Z6827 u52 52) u116 116),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4718 u117 117) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),(R (R Z5352 u100 100) u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2052 u48 48),Z6012,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3503,(R (R (R Z6999 u28 28) u52 52) u116 116),Z3503,Z3503⟩⟩,⟨⟨Z509,(R (R Z4854 u76 76) u102 102),Z509,Z509⟩,⟨(R Z1336 u122 122),(R (R Z5477 u107 107) u117 117),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u121 Z2542 121),Z6300,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3756,(R (R Z7172 u52 52) u116 116),Z3756,Z3756⟩⟩,⟨⟨(R Z783 u48 48),(R Z4987 u117 117),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R Z5648 u117 117) u124 124),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2851,Z6628,Z2851,Z2851⟩,⟨(R (R Z4041 u76 76) u124 124),(R Z7445 u28 28),(R (R Z4041 u76 76) u124 124),(R (R Z4041 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4465 u127 127),(R Z7754 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,(R (R Z5260 u102 102) u109 109),Z1023,Z1023⟩,⟨Z1885,(R (R Z5814 u107 107) u124 124),Z1885,Z1885⟩,⟨Z3326,(R (R Z6867 u52 52) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z363 71),(R Z4748 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1197,(R Z5385 u107 107),Z1197,Z1197⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6084,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3564,Z7041,Z3564,Z3564⟩⟩,⟨⟨(R u29 Z618 29),(R (R Z4893 u76 76) u127 127),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1378,Z5500,Z1378,Z1378⟩,⟨Z2613,Z6380,Z2613,Z2613⟩,⟨Z3823,(R Z7249 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5008 u102 102) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1652,(R (R (R Z5678 u100 100) u107 107) u124 124),Z1652,Z1652⟩,⟨Z2914,Z6713,Z2914,Z2914⟩,⟨(R Z4107 u117 117),(R (R Z7477 u52 52) u116 116),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4248 u124 124),(R Z7592 u28 28),(R u1 Z15 1)⟩,⟨(R u84 Z894 84),(R Z5045 u124 124),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1700 65),(R (R (R Z5717 u102 102) u107 107) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2960 121),Z6756,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z247,(R Z4598 u107 107),Z7818,Z247⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5303 u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1977,(R (R Z5858 u117 117) u124 124),Z1977,Z1977⟩,⟨Z3386,(R (R Z6915 u52 52) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z424 65),(R Z4796 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1227 84),(R Z5434 u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2401,Z6180,Z2401,Z2401⟩,⟨Z3623,Z7073,Z3623,Z3623⟩⟩,⟨⟨Z684,(R Z4936 u127 127),Z684,Z684⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z5602 u102 102),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2665,Z6468,Z2665,Z2665⟩,⟨Z3868,(R (R Z7290 u52 52) u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4292,(R (R Z7671 u52 52) u116 116),(R u65 Z32 65)⟩,⟨Z932,(R Z5200 u109 109),Z932,Z932⟩,⟨Z1770,(R (R Z5741 u102 102) u124 124),Z1770,Z1770⟩,⟨(R u121 Z3059 121),(R Z6783 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4646 u109 109) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1127,(R Z5325 u124 124),Z1127,Z1127⟩,⟨(R u71 Z2018 71),Z5964,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3447,(R Z6972 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4834 u76 76) u117 117),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1296,(R (R Z5453 u100 100) u127 127),Z1296,Z1296⟩,⟨(R u112 (R u108 Z2499 108) 112),Z6248,(R u112 (R u108 Z2499 108) 112),(R u112 (R u108 Z2499 108) 112)⟩,⟨Z3672,(R (R (R Z7135 u28 28) u52 52) u116 116),Z3672,Z3672⟩⟩,⟨⟨(R u7 Z719 7),Z4960,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1560,(R Z5629 u109 109),Z1560,Z1560⟩,⟨Z2832,(R Z6548 u28 28),Z2832,Z2832⟩,⟨(R Z3985 u76 76),(R (R Z7351 u52 52) u116 116),(R Z3985 u76 76),(R Z3985 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4364 u124 124),(R Z7735 u28 28),(R u65 Z65 65)⟩,⟨(R u84 Z1002 84),Z5242,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1822,(R (R (R Z5795 u107 107) u109 109) u127 127),Z1822,Z1822⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6845 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4727 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),(R Z5358 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u112 Z2064 112),Z6032,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3521,(R (R Z7007 u52 52) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R (R Z4858 u76 76) u102 102) u127 127),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R Z1340 u122 122),(R Z5482 u109 109),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2570,Z6316,Z2570,Z2570⟩,⟨Z3778,Z7190,Z3778,Z3778⟩⟩,⟨⟨(R u112 Z800 112),(R (R Z4993 u100 100) u107 107),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5654 u100 100) u102 102) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z6648 u52 52) u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨(R (R Z4046 u76 76) u127 127),(R Z7450 u28 28),(R (R Z4046 u76 76) u127 127),(R (R Z4046 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4479 u100 100) u107 107),(R (R (R Z7768 u28 28) u52 52) u116 116),Z141⟩,⟨(R u29 Z1032 29),(R (R Z5267 u102 102) u127 127),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z1897,(R Z5825 u109 109),Z1897,Z1897⟩,⟨Z3337,Z6873,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z367 71),(R Z4769 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1205 u20 20),(R Z5391 u109 109),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2209,Z6104,Z2209,Z2209⟩,⟨Z3572,Z7047,Z3572,Z3572⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R (R Z4897 u76 76) u127 127),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z1388,(R (R Z5504 u117 117) u124 124),Z1388,Z1388⟩,⟨Z2633,Z6400,Z2633,Z2633⟩,⟨Z3828,(R Z7254 u28 28),Z3828,Z3828⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5021 u107 107) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1656,(R (R (R Z5683 u100 100) u109 109) u117 117),Z1656,Z1656⟩,⟨(R Z2926 u116 116),Z6725,(R Z2926 u116 116),(R Z2926 u116 116)⟩,⟨(R Z4113 u124 124),Z7506,(R Z4113 u124 124),(R Z4113 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4253,(R (R Z7616 u52 52) u116 116),(R u65 Z19 65)⟩,⟨(R u84 Z901 84),(R Z5049 u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1706,(R (R Z5722 u102 102) u107 107),Z1706,Z1706⟩,⟨(R (R u121 Z2964 121) u122 122),Z6761,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z269,(R Z4611 u107 107),(R (R Z7832 u52 52) u116 116),Z269⟩,⟨Z1107,(R (R Z5309 u117 117) u127 127),Z1107,Z1107⟩,⟨(R u7 Z1987 7),(R Z5863 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3413,Z6920,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4802 u76 76) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),(R Z5439 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2418,(R Z6196 u28 28),Z2418,Z2418⟩,⟨Z3642,Z7083,Z3642,Z3642⟩⟩,⟨⟨Z692,(R Z4941 u102 102),Z692,Z692⟩,⟨(R u126 Z1542 126),(R (R Z5606 u102 102) u124 124),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6488 u52 52) u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3882,Z7296,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4309 u127 127),Z7677,(R u1 Z36 1)⟩,⟨Z943,Z5209,Z943,Z943⟩,⟨Z1782,(R (R Z5745 u102 102) u124 124),Z1782,Z1782⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z6791 u52 52) u116 116),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4695 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),(R Z5343 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),Z5980,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3472,(R (R Z6980 u52 52) u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u106 Z486 106),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5459 u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2509 57),Z6264,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3716,Z7152,Z3716,Z3716⟩⟩,⟨⟨(R u7 Z725 7),(R Z4964 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u29 Z1568 29),(R Z5639 u117 117),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2837,(R Z6568 u28 28),Z2837,Z2837⟩,⟨(R (R Z4002 u76 76) u100 100),(R (R (R Z7360 u28 28) u52 52) u116 116),(R (R Z4002 u76 76) u100 100),(R (R Z4002 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4437 u109 109),(R Z7742 u28 28),(R u65 Z69 65)⟩,⟨(R u84 Z1010 84),(R Z5246 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z5806 u107 107) u127 127),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z3317,Z6849,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z339 7),(R Z4736 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1172 71),(R (R Z5365 u102 102) u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2095 57),Z6048,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3528,Z7016,Z3528,Z3528⟩⟩,⟨⟨Z548,(R (R (R Z4879 u76 76) u109 109) u117 117),Z548,Z548⟩,⟨Z1361,(R (R Z5486 u109 109) u124 124),Z1361,Z1361⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6340,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3786,(R (R Z7200 u52 52) u116 116),Z3786,Z3786⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4998 u100 100) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1638,(R (R Z5660 u100 100) u102 102),Z1638,Z1638⟩,⟨Z2878,(R (R Z6668 u52 52) u116 116),Z2878,Z2878⟩,⟨Z4064,(R (R Z7459 u52 52) u116 116),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4510 u100 100) u127 127),(R (R Z7774 u52 52) u116 116),(R Z166 u20 20)⟩,⟨(R Z1070 u93 93),(R Z5282 u107 107),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5829 u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z3352,Z6884,Z3352,Z3352⟩⟩,⟨⟨Z386,(R (R Z4780 u76 76) u117 117),Z386,Z386⟩,⟨(R u84 Z1209 84),(R (R Z5396 u109 109) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2214 u44 44),Z6120,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3579,Z7054,Z3579,Z3579⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4901 u76 76) u124 124),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1392,(R (R Z5508 u124 124) u127 127),Z1392,Z1392⟩,⟨Z2651,Z6416,Z2651,Z2651⟩,⟨Z3833,(R (R Z7263 u52 52) u116 116),Z3833,Z3833⟩⟩,⟨⟨Z869,(R Z5026 u107 107),Z869,Z869⟩,⟨(R u1 Z1663 1),(R Z5695 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2930 u116 116),Z6733,(R Z2930 u116 116),(R Z2930 u116 116)⟩,⟨Z4191,(R (R (R Z7529 u28 28) u52 52) u116 116),Z4191,Z4191⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4265 u100 100),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u65 Z23 65)⟩,⟨(R u84 Z905 84),(R Z5054 u124 124),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1728,(R (R Z5727 u102 102) u109 109),Z1728,Z1728⟩,⟨(R u57 Z3021 57),Z6766,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z290,(R Z4630 u109 109),Z290,Z290⟩,⟨Z1116,Z5314,Z1116,Z1116⟩,⟨(R u7 Z1995 7),(R Z5867 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3425,Z6926,Z3425,Z3425⟩⟩,⟨⟨Z446,(R Z4810 u76 76),Z446,Z446⟩,⟨(R u57 (R u29 Z1254 29) 57),(R (R Z5443 u100 100) u102 102),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨(R Z2426 u48 48),Z6212,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3649,Z7109,Z3649,Z3649⟩⟩,⟨⟨(R Z702 u110 110),Z4947,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1547 u93 93),(R Z5620 u107 107),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u126 Z2816 126),Z6508,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3886,Z7308,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4335 u107 107),(R Z7692 u28 28),(R u1 Z40 1)⟩,⟨(R u84 Z950 84),Z5216,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1791,(R (R (R Z5749 u102 102) u117 117) u127 127),Z1791,Z1791⟩,⟨(R u126 Z3199 126),(R (R Z6816 u52 52) u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4707 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R Z5348 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2033,Z5996,Z2033,Z2033⟩,⟨Z3491,(R Z6993 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z497,(R (R (R Z4847 u76 76) u100 100) u124 124),Z497,Z497⟩,⟨Z1325,(R (R Z5463 u102 102) u127 127),Z1325,Z1325⟩,⟨(R u57 Z2521 57),Z6284,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3743,(R (R Z7161 u52 52) u116 116),Z3743,Z3743⟩⟩,⟨⟨Z775,(R Z4982 u107 107),Z775,Z775⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5643 u117 117),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2842,Z6584,Z2842,Z2842⟩,⟨(R Z4030 u76 76),Z7405,(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4453 u117 117),(R Z7747 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5254 u100 100) u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1873,(R (R Z5810 u107 107) u127 127),Z1873,Z1873⟩,⟨Z3321,Z6857,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4743 u76 76) u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1182,(R Z5370 u102 102),Z1182,Z1182⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6064 u28 28),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3547,(R (R Z7025 u52 52) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4889 u76 76),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1372,Z5496,Z1372,Z1372⟩,⟨(R (R Z2608 u116 116) u122 122),Z6356,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3805,Z7232,Z3805,Z3805⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5003 u102 102) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1644,(R (R Z5674 u100 100) u107 107),Z1644,Z1644⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6688,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨(R Z4092 u109 109),Z7471,(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4535 u102 102),(R (R Z7785 u52 52) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5287 u109 109),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u46 Z1929 46),(R (R (R Z5833 u109 109) u117 117) u124 124),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z3372,Z6892,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z395 1),(R Z4784 u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1217,(R Z5411 u127 127),Z1217,Z1217⟩,⟨(R u46 Z2302 46),Z6136,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3594,Z7059,Z3594,Z3594⟩⟩,⟨⟨Z663,(R Z4925 u100 100),Z663,Z663⟩,⟨(R u84 Z1425 84),(R Z5592 u100 100),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2657,Z6432,Z2657,Z2657⟩,⟨Z3858,Z7273,Z3858,Z3858⟩⟩,⟨⟨Z882,(R Z5031 u109 109),Z882,Z882⟩,⟨(R u1 Z1674 1),(R Z5699 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2947 57),Z6743,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4204,Z7546,Z4204,Z4204⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4231,Z7572,(R u1 Z7 1)⟩,⟨(R Z888 u20 20),Z5042,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1694 65),(R (R Z5705 u100 100) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2957 121),Z6753,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4547 u102 102) u124 124),(R (R Z7806 u52 52) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1088,Z5300,Z1088,Z1088⟩,⟨(R u46 Z1939 46),(R Z5853 u117 117),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z3382,Z6909,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4791 u76 76) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1224,(R (R Z5417 u124 124) u127 127),Z1224,Z1224⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6168,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3616,(R (R Z7066 u52 52) u116 116),Z3616,Z3616⟩⟩,⟨⟨Z680,(R Z4933 u117 117),Z680,Z680⟩,⟨(R u29 Z1464 29),(R (R Z5597 u100 100) u127 127),(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨(R Z2662 u116 116),(R Z6456 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3863,(R (R Z7281 u52 52) u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4278 u107 107),Z7659,(R u65 Z29 65)⟩,⟨Z915,(R Z5196 u100 100),Z915,Z915⟩,⟨Z1765,(R Z5738 u102 102),Z1765,Z1765⟩,⟨(R u57 Z3032 57),Z6773,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4643 u109 109) u124 124),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1124,Z5322,Z1124,Z1124⟩,⟨(R u71 Z2012 71),(R (R Z5872 u124 124) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3441,Z6953,Z3441,Z3441⟩⟩,⟨⟨(R Z465 u42 42),(R (R Z4830 u76 76) u109 109),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R u121 Z1277 121),(R (R Z5450 u100 100) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u112 Z2489 112),Z6236,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3661,(R Z7130 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u7 Z713 7),(R Z4955 u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u29 Z1557 29),(R Z5626 u109 109),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2828,Z6532,Z2828,Z2828⟩,⟨(R Z3976 u76 76),(R Z7333 u28 28),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4353 u117 117),(R (R Z7721 u52 52) u116 116),(R u65 Z62 65)⟩,⟨(R u84 Z998 84),(R Z5221 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R (R Z5792 u107 107) u109 109) u117 117),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z3231,(R (R Z6837 u52 52) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4719 u117 117) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),(R (R Z5354 u100 100) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2053,Z6020,Z2053,Z2053⟩,⟨Z3505,(R Z7000 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z514,(R (R (R Z4855 u76 76) u102 102) u117 117),Z514,Z514⟩,⟨(R Z1337 u122 122),(R Z5478 u107 107),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u121 Z2547 121),Z6304,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3763,Z7176,Z3763,Z3763⟩⟩,⟨⟨(R Z784 u48 48),Z4988,(R Z784 u48 48),(R Z784 u48 48)⟩,⟨Z1606,(R (R Z5649 u117 117) u127 127),Z1606,Z1606⟩,⟨Z2857,Z6632,Z2857,Z2857⟩,⟨(R (R Z4042 u76 76) u124 124),(R Z7446 u28 28),(R (R Z4042 u76 76) u124 124),(R (R Z4042 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4468 u127 127),(R (R (R Z7757 u28 28) u52 52) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1024,(R Z5263 u102 102),Z1024,Z1024⟩,⟨Z1888,(R (R Z5815 u107 107) u127 127),Z1888,Z1888⟩,⟨Z3328,Z6869,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4749 u76 76) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1198,(R Z5387 u107 107),Z1198,Z1198⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6092,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3566,(R Z7043 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z621,(R (R Z4894 u76 76) u117 117),Z621,Z621⟩,⟨Z1384,(R Z5501 u124 124),Z1384,Z1384⟩,⟨Z2629,Z6384,Z2629,Z2629⟩,⟨Z3824,(R Z7250 u28 28),Z3824,Z3824⟩⟩,⟨⟨(R u65 Z849 65),(R Z5009 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1653,(R (R (R Z5679 u100 100) u107 107) u127 127),Z1653,Z1653⟩,⟨Z2920,Z6715,Z2920,Z2920⟩,⟨(R Z4108 u117 117),Z7478,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4249 u127 127),(R Z7594 u28 28),(R u1 Z16 1)⟩,⟨Z895,(R Z5046 u127 127),Z895,Z895⟩,⟨(R u65 Z1701 65),(R (R Z5719 u102 102) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2961 121),Z6757,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z262,(R Z4603 u107 107),Z7824,Z262⟩,⟨(R (R Z1102 u30 30) u54 54),Z5304,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),(R (R Z5859 u117 117) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3388,Z6917,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4797 u76 76) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1228,(R Z5435 u109 109),Z1228,Z1228⟩,⟨Z2412,Z6184,Z2412,Z2412⟩,⟨Z3629,Z7074,Z3629,Z3629⟩⟩,⟨⟨Z686,Z4937,Z686,Z686⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),(R Z5603 u102 102),(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨Z2735,Z6472,Z2735,Z2735⟩,⟨Z3875,(R (R Z7292 u52 52) u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4295,Z7673,(R u65 Z33 65)⟩,⟨(R Z938 u20 20),Z5203,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1771,(R (R Z5742 u102 102) u127 127),Z1771,Z1771⟩,⟨(R (R (R Z3069 u107 107) u124 124) u127 127),Z6785,(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R (R Z3069 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4648 u109 109) u127 127),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1128,(R Z5326 u127 127),Z1128,Z1128⟩,⟨(R u71 Z2019 71),Z5968,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3469,Z6973,Z3469,Z3469⟩⟩,⟨⟨Z483,(R Z4835 u76 76),Z483,Z483⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5455 u102 102) u107 107),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u112 Z2500 112),Z6252,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3689,Z7139,Z3689,Z3689⟩⟩,⟨⟨(R u7 Z720 7),Z4961,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u29 Z1564 29),(R (R Z5630 u109 109) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2833,(R Z6552 u28 28),Z2833,Z2833⟩,⟨(R Z3987 u76 76),(R Z7353 u28 28),(R Z3987 u76 76),(R Z3987 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4422 u100 100),(R Z7736 u28 28),(R u65 Z66 65)⟩,⟨(R u84 Z1004 84),(R Z5243 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1825,(R Z5802 u107 107),Z1825,Z1825⟩,⟨(R u126 (R u112 Z3304 112) 126),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u126 (R u112 Z3304 112) 126),(R u126 (R u112 Z3304 112) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4732 u124 124) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),(R Z5360 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u112 Z2076 112),Z6036,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3522,Z7010,Z3522,Z3522⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z4872 u76 76) u107 107) u117 117),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1341,(R Z5483 u109 109),Z1341,Z1341⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6324,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3780,(R Z7192 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u112 Z804 112),(R (R Z4994 u100 100) u109 109),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5655 u100 100) u102 102) u109 109),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6652,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨Z4055,(R (R (R Z7451 u28 28) u52 52) u116 116),Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4482 u100 100) u109 109),Z7769,(R Z162 u20 20)⟩,⟨(R u29 Z1038 29),(R Z5279 u107 107),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R Z5826 u109 109) u124 124),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨Z3339,(R (R Z6876 u52 52) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4772 u76 76) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1206,(R (R Z5393 u109 109) u117 117),Z1206,Z1206⟩,⟨(R Z2210 u44 44),Z6108,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3574,Z7048,Z3574,Z3574⟩⟩,⟨⟨Z652,(R (R Z4898 u76 76) u117 117),Z652,Z652⟩,⟨Z1389,(R (R Z5505 u117 117) u127 127),Z1389,Z1389⟩,⟨(R Z2634 u52 52),Z6404,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3829,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3829,Z3829⟩⟩,⟨⟨(R u65 Z856 65),(R Z5023 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1657,(R (R Z5684 u100 100) u109 109),Z1657,Z1657⟩,⟨(R Z2927 u116 116),(R (R Z6729 u52 52) u116 116),(R Z2927 u116 116),(R Z2927 u116 116)⟩,⟨(R Z4115 u124 124),(R (R Z7510 u52 52) u116 116),(R Z4115 u124 124),(R Z4115 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4255,(R (R Z7621 u52 52) u116 116),(R u65 Z20 65)⟩,⟨(R u84 Z902 84),(R Z5051 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1712,(R (R (R Z5723 u102 102) u107 107) u124 124),Z1712,Z1712⟩,⟨Z3018,(R (R Z6762 u52 52) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z270,(R (R Z4614 u107 107) u124 124),(R (R Z7842 u52 52) u116 116),Z270⟩,⟨Z1108,(R Z5310 u124 124),Z1108,Z1108⟩,⟨(R u7 Z1990 7),(R (R Z5864 u117 117) u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3415,Z6921,Z3415,Z3415⟩⟩,⟨⟨Z436,(R Z4807 u76 76),Z436,Z436⟩,⟨(R u57 (R u29 Z1242 29) 57),Z5440,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z2420,Z6200,Z2420,Z2420⟩,⟨Z3644,Z7089,Z3644,Z3644⟩⟩,⟨⟨Z695,(R Z4943 u107 107),Z695,Z695⟩,⟨(R u126 Z1544 126),(R (R Z5607 u102 102) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6492,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3883,(R Z7297 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4320,(R (R Z7687 u52 52) u116 116),(R u1 Z37 1)⟩,⟨(R u84 Z945 84),(R Z5210 u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1787,(R (R Z5746 u102 102) u127 127),Z1787,Z1787⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6798,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4699,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),(R Z5344 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2024,Z5984,Z2024,Z2024⟩,⟨Z3475,(R Z6982 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R Z487 u76 76),(R (R (R Z4841 u76 76) u100 100) u109 109),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1317,(R (R Z5460 u102 102) u117 117),Z1317,Z1317⟩,⟨(R u57 Z2512 57),Z6268,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3719,(R (R Z7156 u52 52) u116 116),Z3719,Z3719⟩⟩,⟨⟨Z758,(R Z4965 u127 127),Z758,Z758⟩,⟨(R u29 Z1569 29),Z5640,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2838,Z6572,Z2838,Z2838⟩,⟨(R (R Z4006 u76 76) u102 102),Z7364,(R (R Z4006 u76 76) u102 102),(R (R Z4006 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4440 u109 109),(R Z7743 u28 28),(R u65 Z70 65)⟩,⟨(R u84 Z1013 84),(R (R Z5249 u100 100) u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z5807 u107 107) u117 117),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z3318,Z6850,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4739 u76 76) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),(R Z5367 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2097 57),Z6052,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3534,(R (R Z7020 u52 52) u116 116),Z3534,Z3534⟩⟩,⟨⟨Z551,(R (R Z4880 u76 76) u109 109),Z551,Z551⟩,⟨(R Z1363 u28 28),(R (R Z5487 u109 109) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2596,(R (R Z6344 u52 52) u116 116),Z2596,Z2596⟩,⟨Z3789,(R Z7205 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R u1 Z817 1),(R Z4999 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1639,(R (R (R Z5661 u100 100) u102 102) u124 124),Z1639,Z1639⟩,⟨Z2888,Z6672,Z2888,Z2888⟩,⟨Z4072,Z7462,Z4072,Z4072⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4518 u102 102) u107 107),Z7777,(R u84 Z179 84)⟩,⟨(R Z1072 u117 117),(R (R Z5283 u107 107) u124 124),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1925,(R (R Z5830 u109 109) u124 124),Z1925,Z1925⟩,⟨Z3353,Z6885,Z3353,Z3353⟩⟩,⟨⟨Z387,(R Z4781 u76 76),Z387,Z387⟩,⟨Z1212,Z5403,Z1212,Z1212⟩,⟨(R u46 Z2296 46),Z6124,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3589,Z7056,Z3589,Z3589⟩⟩,⟨⟨Z657,(R (R Z4902 u76 76) u127 127),Z657,Z657⟩,⟨Z1393,(R (R Z5587 u100 100) u102 102),Z1393,Z1393⟩,⟨Z2652,Z6420,Z2652,Z2652⟩,⟨Z3835,Z7266,Z3835,Z3835⟩⟩,⟨⟨Z871,(R (R Z5027 u107 107) u124 124),Z871,Z871⟩,⟨(R u1 Z1666 1),(R (R Z5696 u100 100) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2939 57),(R Z6738 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4192,Z7531,Z4192,Z4192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4266 u100 100),(R Z7651 u28 28),(R u65 Z25 65)⟩,⟨(R u84 Z906 84),(R Z5055 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1734 u42 42),(R (R (R Z5728 u102 102) u109 109) u117 117),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u57 Z3022 57),Z6767,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z294,(R Z4632 u109 109),Z294,Z294⟩,⟨Z1118,(R Z5315 u100 100),Z1118,Z1118⟩,⟨(R u7 Z1996 7),(R (R Z5868 u124 124) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3427,Z6934,Z3427,Z3427⟩⟩,⟨⟨Z452,(R (R Z4811 u76 76) u124 124),Z452,Z452⟩,⟨(R u121 Z1265 121),(R (R Z5445 u100 100) u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2427,Z6216,Z2427,Z2427⟩,⟨Z3651,Z7112,Z3651,Z3651⟩⟩,⟨⟨(R Z703 u110 110),Z4949,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1553,(R (R Z5621 u107 107) u117 117),Z1553,Z1553⟩,⟨(R (R Z2821 u102 102) u117 117),Z6512,(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,⟨(R Z3895 u76 76),Z7309,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4340 u109 109),(R (R (R Z7695 u28 28) u52 52) u116 116),(R u1 Z41 1)⟩,⟨(R u84 Z952 84),Z5217,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1803,(R (R Z5750 u102 102) u124 124),Z1803,Z1803⟩,⟨(R u126 Z3201 126),Z6821,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4709 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),Z5349,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2036,Z6000,Z2036,Z2036⟩,⟨Z3498,(R Z6994 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z499,(R (R (R Z4848 u76 76) u100 100) u127 127),Z499,Z499⟩,⟨Z1326,(R (R Z5473 u107 107) u109 109),Z1326,Z1326⟩,⟨(R u57 Z2524 57),(R (R Z6288 u52 52) u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3750,Z7162,Z3750,Z3750⟩⟩,⟨⟨Z779,(R Z4983 u109 109),Z779,Z779⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5644,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2843,Z6592,Z2843,Z2843⟩,⟨(R (R Z4036 u76 76) u117 117),Z7428,(R (R Z4036 u76 76) u117 117),(R (R Z4036 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4455 u117 117),(R Z7749 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5256 u100 100) u124 124),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1874,(R (R Z5811 u107 107) u117 117),Z1874,Z1874⟩,⟨Z3322,(R (R Z6861 u52 52) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z344 7),(R Z4745 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1184,(R (R Z5371 u102 102) u124 124),Z1184,Z1184⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6068,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3548,(R (R Z7036 u52 52) u116 116),Z3548,Z3548⟩⟩,⟨⟨Z599,(R (R Z4890 u76 76) u117 117),Z599,Z599⟩,⟨Z1373,(R Z5497 u124 124),Z1373,Z1373⟩,⟨(R (R Z2610 u116 116) u122 122),Z6360,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3806,Z7235,Z3806,Z3806⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5004 u102 102) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1646,(R (R Z5675 u100 100) u107 107),Z1646,Z1646⟩,⟨Z2907,(R (R Z6704 u52 52) u116 116),Z2907,Z2907⟩,⟨Z4099,(R (R Z7472 u52 52) u116 116),Z4099,Z4099⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4537 u102 102) u117 117),(R (R Z7789 u52 52) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,(R (R Z5288 u109 109) u117 117),Z1076,Z1076⟩,⟨Z1931,(R (R (R Z5834 u109 109) u117 117) u127 127),Z1931,Z1931⟩,⟨Z3373,Z6895,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z398 1),(R Z4786 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1219 84),(R Z5412 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u46 Z2304 46),Z6144,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3596,Z7061,Z3596,Z3596⟩⟩,⟨⟨(R u46 Z665 46),(R Z4926 u102 102),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u84 Z1431 84),(R Z5593 u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2658,Z6440,Z2658,Z2658⟩,⟨Z3859,Z7275,Z3859,Z3859⟩⟩,⟨⟨Z883,(R (R Z5032 u109 109) u117 117),Z883,Z883⟩,⟨(R u1 Z1675 1),(R (R Z5701 u100 100) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6745,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4218 u107 107),(R (R Z7550 u52 52) u116 116),(R Z4218 u107 107),(R Z4218 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4236,(R Z7590 u28 28),(R u1 Z10 1)⟩,⟨(R u84 Z891 84),(R Z5043 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1695 65),(R (R Z5706 u100 100) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2958 121),(R Z6754 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4548 u102 102) u124 124),(R (R Z7810 u52 52) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5301 u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u46 Z1942 46),(R Z5855 u124 124),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z3384,Z6911,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z421 65),(R Z4793 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1225 84),(R Z5431 u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6172,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3619,Z7070,Z3619,Z3619⟩⟩,⟨⟨Z681,Z4934,Z681,Z681⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R Z5599 u102 102) u107 107),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨(R Z2663 u116 116),Z6460,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3864,Z7282,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4284 u109 109),Z7661,(R u65 Z30 65)⟩,⟨Z917,(R Z5197 u102 102),Z917,Z917⟩,⟨Z1767,(R (R Z5739 u102 102) u117 117),Z1767,Z1767⟩,⟨(R u57 Z3033 57),Z6774,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4644 u109 109) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1125,(R Z5323 u117 117),Z1125,Z1125⟩,⟨(R u71 Z2013 71),Z5956,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3443,(R (R Z6957 u52 52) u116 116),Z3443,Z3443⟩⟩,⟨⟨Z472,(R Z4832 u76 76),Z472,Z472⟩,⟨(R Z1282 u93 93),(R Z5451 u100 100),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u112 (R u108 Z2497 108) 112),Z6240,(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,⟨Z3663,(R Z7131 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z714 7),(R Z4957 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1558,(R Z5627 u109 109),Z1558,Z1558⟩,⟨Z2830,(R Z6536 u28 28),Z2830,Z2830⟩,⟨(R Z3982 u76 76),Z7334,(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4355 u117 117),(R Z7733 u28 28),(R u65 Z63 65)⟩,⟨(R u84 Z999 84),(R Z5236 u102 102),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1817 u107 107),(R (R Z5793 u107 107) u109 109),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6839 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4720 u117 117) u127 127),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1161 71),(R (R Z5355 u100 100) u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2054 u48 48),(R (R Z6024 u52 52) u116 116),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z3517,Z7001,Z3517,Z3517⟩⟩,⟨⟨Z515,(R (R Z4856 u76 76) u102 102),Z515,Z515⟩,⟨(R Z1338 u122 122),(R (R Z5479 u107 107) u124 124),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 Z2548 121),Z6308,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3775,(R Z7178 u28 28),Z3775,Z3775⟩⟩,⟨⟨Z798,(R Z4990 u127 127),Z798,Z798⟩,⟨Z1614,(R Z5651 u127 127),Z1614,Z1614⟩,⟨Z2858,Z6636,Z2858,Z2858⟩,⟨(R (R Z4043 u76 76) u124 124),(R Z7447 u28 28),(R (R Z4043 u76 76) u124 124),(R (R Z4043 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4470 u100 100) u102 102),(R (R (R Z7761 u28 28) u52 52) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u29 Z1025 29),(R (R Z5264 u102 102) u117 117),(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨Z1893,(R (R (R Z5816 u107 107) u124 124) u127 127),Z1893,Z1893⟩,⟨Z3333,Z6871,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4750 u76 76) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1202,(R (R Z5388 u107 107) u124 124),Z1202,Z1202⟩,⟨Z2202,(R (R Z6096 u52 52) u116 116),Z2202,Z2202⟩,⟨Z3568,Z7044,Z3568,Z3568⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R Z4895 u76 76),(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨Z1385,(R Z5502 u127 127),Z1385,Z1385⟩,⟨Z2631,Z6392,Z2631,Z2631⟩,⟨Z3826,(R Z7251 u28 28),Z3826,Z3826⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5010 u102 102) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1654,(R (R Z5681 u100 100) u109 109),Z1654,Z1654⟩,⟨Z2924,Z6716,Z2924,Z2924⟩,⟨Z4109,(R (R Z7481 u52 52) u116 116),Z4109,Z4109⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4251 u127 127),(R (R (R Z7595 u28 28) u52 52) u116 116),(R u1 Z17 1)⟩,⟨Z897,(R Z5047 u117 117),Z897,Z897⟩,⟨(R u65 Z1703 65),(R (R Z5720 u102 102) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2962 121),Z6758,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z267,(R Z4609 u107 107),(R (R Z7825 u52 52) u116 116),Z267⟩,⟨Z1103,(R Z5306 u127 127),Z1103,Z1103⟩,⟨(R u7 Z1984 7),(R Z5861 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3390,Z6918,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4798 u76 76) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1232,Z5437,Z1232,Z1232⟩,⟨Z2413,Z6188,Z2413,Z2413⟩,⟨Z3632,Z7076,Z3632,Z3632⟩⟩,⟨⟨Z689,Z4939,Z689,Z689⟩,⟨(R u126 Z1539 126),(R (R Z5604 u102 102) u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6476,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3880,Z7293,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4300 u117 117),Z7675,(R u65 Z34 65)⟩,⟨(R Z940 u20 20),(R Z5206 u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1773,(R (R Z5743 u102 102) u117 117),Z1773,Z1773⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6787,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4679 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1129,(R Z5340 u100 100),Z1129,Z1129⟩,⟨(R u71 Z2021 71),Z5972,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3470,Z6974,Z3470,Z3470⟩⟩,⟨⟨(R u106 Z484 106),(R (R Z4836 u76 76) u124 124),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5456 u102 102) u109 109),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u112 (R Z2504 u110 110) 112),(R Z6256 u28 28),(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨Z3690,(R (R Z7143 u52 52) u116 116),Z3690,Z3690⟩⟩,⟨⟨(R u7 Z722 7),(R Z4962 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u29 Z1565 29),(R (R Z5631 u109 109) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2834,(R Z6560 u28 28),Z2834,Z2834⟩,⟨(R Z3990 u76 76),(R Z7355 u28 28),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4428 u102 102),(R (R (R Z7739 u28 28) u52 52) u116 116),(R u65 Z67 65)⟩,⟨(R u84 Z1007 84),Z5244,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1831,(R (R Z5803 u107 107) u117 117),Z1831,Z1831⟩,⟨(R u126 Z3305 126),(R Z6847 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4734 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),(R (R Z5362 u100 100) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6040,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z3524,(R (R Z7014 u52 52) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z4874 u76 76) u107 107) u124 124),(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨Z1355,(R (R Z5484 u109 109) u117 117),Z1355,Z1355⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6328,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3783,Z7194,Z3783,Z3783⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R Z4996 u100 100),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1634,(R (R Z5657 u100 100) u102 102),Z1634,Z1634⟩,⟨(R Z2876 u127 127),Z6656,(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨Z4056,(R Z7452 u28 28),Z4056,Z4056⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4499 u100 100) u117 117),Z7770,Z163⟩,⟨(R u29 Z1041 29),(R Z5280 u107 107),(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R Z5827 u109 109) u127 127),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨Z3341,(R (R Z6881 u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z369 71),(R Z4778 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1207 u20 20),(R Z5394 u109 109),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2212 u44 44),Z6112,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3575,Z7050,Z3575,Z3575⟩⟩,⟨⟨Z653,(R (R (R Z4899 u76 76) u117 117) u124 124),Z653,Z653⟩,⟨Z1390,(R Z5506 u124 124),Z1390,Z1390⟩,⟨(R Z2635 u52 52),Z6408,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3830,(R Z7256 u28 28),Z3830,Z3830⟩⟩,⟨⟨Z859,(R Z5024 u107 107),Z859,Z859⟩,⟨Z1658,(R (R (R Z5685 u100 100) u109 109) u124 124),Z1658,Z1658⟩,⟨Z2928,Z6731,Z2928,Z2928⟩,⟨(R Z4116 u124 124),(R (R Z7520 u52 52) u116 116),(R Z4116 u124 124),(R Z4116 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4256,(R (R Z7641 u52 52) u116 116),(R u65 Z21 65)⟩,⟨(R u84 Z903 84),(R (R Z5052 u117 117) u124 124),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1715,(R (R (R Z5724 u102 102) u107 107) u127 127),Z1715,Z1715⟩,⟨(R u57 Z3019 57),Z6763,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z271,(R (R Z4618 u107 107) u127 127),Z271,Z271⟩,⟨Z1109,(R Z5311 u127 127),Z1109,Z1109⟩,⟨(R u7 Z1992 7),(R (R Z5865 u117 117) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3417,(R Z6922 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z440,(R Z4808 u76 76),Z440,Z440⟩,⟨(R u57 Z1245 57),(R Z5441 u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2423 u48 48),Z6204,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3645,Z7095,Z3645,Z3645⟩⟩,⟨⟨(R Z700 u110 110),(R Z4944 u109 109),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 Z1545 126),(R (R Z5617 u107 107) u109 109),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2809 126),(R Z6496 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3884,Z7298,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4322 u100 100),(R Z7688 u28 28),(R u1 Z38 1)⟩,⟨(R u84 Z947 84),(R Z5211 u102 102),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1788,(R (R Z5747 u102 102) u117 117),Z1788,Z1788⟩,⟨(R u126 Z3195 126),Z6800,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4703 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),Z5346,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,Z5988,Z2030,Z2030⟩,⟨Z3488,(R (R Z6990 u52 52) u116 116),Z3488,Z3488⟩⟩,⟨⟨Z493,(R (R Z4843 u76 76) u100 100),Z493,Z493⟩,⟨Z1319,(R Z5461 u102 102),Z1319,Z1319⟩,⟨(R u57 Z2515 57),Z6272,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3722,Z7158,Z3722,Z3722⟩⟩,⟨⟨Z764,(R Z4979 u100 100),Z764,Z764⟩,⟨Z1571,(R Z5641 u124 124),Z1571,Z1571⟩,⟨Z2839,Z6576,Z2839,Z2839⟩,⟨(R (R Z4014 u76 76) u107 107),Z7383,(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4447,(R Z7745 u28 28),(R u65 Z71 65)⟩,⟨(R u84 Z1017 84),(R Z5252 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5808 u107 107),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z3319,Z6851,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4740 u76 76) u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),(R Z5368 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2099 57),Z6056,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3545,Z7022,Z3545,Z3545⟩⟩,⟨⟨Z557,(R (R (R Z4881 u76 76) u109 109) u124 124),Z557,Z557⟩,⟨(R Z1364 u28 28),Z5494,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2605,Z6348,Z2605,Z2605⟩,⟨Z3792,Z7209,Z3792,Z3792⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z5000 u100 100) u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1640,(R (R (R Z5662 u100 100) u102 102) u127 127),Z1640,Z1640⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6680,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨(R Z4080 u102 102),(R (R Z7466 u52 52) u116 116),(R Z4080 u102 102),(R Z4080 u102 102)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4524 u102 102) u109 109),(R (R Z7780 u52 52) u116 116),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5284 u107 107) u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u46 Z1926 46),(R (R Z5831 u109 109) u127 127),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z3355,Z6889,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4782 u76 76) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1213 84),(R Z5408 u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u46 Z2297 46),Z6128,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3591,Z7057,Z3591,Z3591⟩⟩,⟨⟨(R u46 Z659 46),(R (R (R Z4903 u76 76) u124 124) u127 127),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1421,(R (R Z5589 u100 100) u107 107),Z1421,Z1421⟩,⟨Z2655,Z6424,Z2655,Z2655⟩,⟨Z3841,Z7267,Z3841,Z3841⟩⟩,⟨⟨Z873,(R (R Z5028 u107 107) u127 127),Z873,Z873⟩,⟨(R u1 Z1668 1),(R (R Z5697 u100 100) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2945 57),Z6741,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4195,Z7533,Z4195,Z4195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4269 u102 102),Z7652,(R u65 Z26 65)⟩,⟨Z907,(R (R Z5056 u124 124) u127 127),Z907,Z907⟩,⟨(R u106 Z1746 106),(R (R Z5729 u102 102) u109 109),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u57 Z3029 57),(R Z6769 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4633 u109 109) u117 117),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1119,(R Z5316 u102 102),Z1119,Z1119⟩,⟨(R u7 Z1997 7),(R (R Z5869 u117 117) u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3428,(R Z6936 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z454,(R (R Z4812 u76 76) u127 127),Z454,Z454⟩,⟨(R u121 Z1270 121),(R (R Z5446 u100 100) u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R (R Z2453 u79 79) u107 107) u109 109) u127 127),Z6224,(R (R (R (R Z2453 u79 79) u107 107) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u107 107) u109 109) u127 127)⟩,⟨Z3653,Z7113,Z3653,Z3653⟩⟩,⟨⟨(R Z704 u110 110),(R Z4951 u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u29 Z1554 29),(R Z5622 u107 107),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2825,Z6516,Z2825,Z2825⟩,⟨Z3915,Z7314,Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4347,(R Z7696 u28 28),(R u1 Z42 1)⟩,⟨Z961,(R Z5218 u117 117),Z961,Z961⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5751 u102 102) u127 127),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u126 Z3203 126),Z6823,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4711 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),(R Z5350 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2042,Z6004,Z2042,Z2042⟩,⟨Z3500,(R Z6995 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z500,(R (R (R Z4851 u76 76) u102 102) u109 109),Z500,Z500⟩,⟨Z1328,(R Z5475 u107 107),Z1328,Z1328⟩,⟨(R u121 Z2535 121),Z6292,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3752,(R (R Z7165 u52 52) u116 116),Z3752,Z3752⟩⟩,⟨⟨(R Z780 u48 48),Z4985,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5645 u124 124),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2848,(R (R Z6596 u52 52) u116 116),Z2848,Z2848⟩,⟨(R Z4038 u76 76),(R (R Z7442 u52 52) u116 116),(R Z4038 u76 76),(R Z4038 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4456 u117 117),(R Z7751 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5257 u100 100) u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1877,(R (R (R Z5812 u107 107) u117 117) u124 124),Z1877,Z1877⟩,⟨Z3323,Z6863,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z361 71),(R Z4746 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1191,(R (R Z5372 u102 102) u127 127),Z1191,Z1191⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6076,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3550,Z7037,Z3550,Z3550⟩⟩,⟨⟨(R u29 Z609 29),(R Z4891 u76 76),(R u29 Z609 29),(R u29 Z609 29)⟩,⟨Z1375,(R Z5498 u127 127),Z1375,Z1375⟩,⟨(R Z2611 u122 122),(R Z6364 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3809,(R (R Z7246 u52 52) u116 116),Z3809,Z3809⟩⟩,⟨⟨(R u65 Z843 65),(R Z5006 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1649,(R (R (R Z5676 u100 100) u107 107) u117 117),Z1649,Z1649⟩,⟨Z2908,Z6708,Z2908,Z2908⟩,⟨Z4103,Z7474,Z4103,Z4103⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4539 u102 102) u117 117),(R (R Z7794 u52 52) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R Z5289 u109 109),Z1077,Z1077⟩,⟨(R u46 Z1933 46),(R (R Z5835 u109 109) u124 124),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z3375,(R (R Z6899 u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4787 u76 76) u100 100),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u84 Z1220 84),(R (R Z5413 u117 117) u124 124),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2308,Z6148,Z2308,Z2308⟩,⟨Z3613,Z7062,Z3613,Z3613⟩⟩,⟨⟨(R u46 Z667 46),(R Z4928 u107 107),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R Z1443 u76 76) u124 124),(R (R Z5594 u100 100) u117 117),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨Z2659,(R (R Z6444 u52 52) u116 116),Z2659,Z2659⟩,⟨Z3860,(R (R Z7276 u52 52) u116 116),Z3860,Z3860⟩⟩,⟨⟨Z884,(R Z5033 u109 109),Z884,Z884⟩,⟨Z1680,(R (R Z5702 u100 100) u117 117),Z1680,Z1680⟩,⟨(R u121 Z2954 121),(R (R Z6746 u52 52) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4220 u107 107),Z7552,(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33711 ok33711)
